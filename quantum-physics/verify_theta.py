"""Certify periodic zero permutations for the Hamiltonian in Tabuni, Eq. (15).

Run with Python 3.11+ and python-flint==0.8.0. Floating point proposes disks.
Every accepted bound, torus disjointness test and endpoint match uses Arb balls.
"""
import argparse
import cmath
import itertools
import math
from functools import lru_cache

from flint import acb, arb, ctx

ctx.prec = 144
PI = arb.pi()
L = (6 * PI).sqrt()
SCALE = (2 * PI / 3).sqrt()
I = acb(0, 1)
TAU = I / 3
POINT_RADIUS = arb(1) / 2**32
MODES = (0, 1, 2)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def theta_row(z, differential=0):
    # FLINT's theta convention includes pi in its first argument.
    return [(-1 / L)**differential *
            (acb(m) / 3 - z / L).modular_theta(TAU, differential)[2]
            for m in MODES]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    return [a[(i+1) % 3]*b[(i+2) % 3] - a[(i+2) % 3]*b[(i+1) % 3]
            for i in MODES]


def reduced(z):
    period = float(L)
    return complex(z.real - period*round(z.real/period),
                   z.imag - period*round(z.imag/period))


def torus_distance(a, b):
    # Centers are in the centered square, up to rounding. The assertion
    # certifies that the closest lattice shift is among these nine.
    d = acb(a) - acb(b)
    require(abs(d.real) < 3*L/2 and abs(d.imag) < 3*L/2, "chart range")
    distances = [abs(d - L*acb(j, k)) for j, k in itertools.product((-1, 0, 1), repeat=2)]
    lower = min(x.lower() for x in distances)
    upper = min(x.upper() for x in distances)
    return lower, upper


@lru_cache(maxsize=None)
def curvature_majorant(bucket):
    # Bound the second spatial derivative of one theta basis section.
    y = arb(bucket)/16
    require(y <= 3, "strip bound")
    # For k >= 17, -pi*k^2/3 + SCALE*k*y <= -k^2/2.
    # Including both signs, the tail is < sum(8*2^(-7k)) < 2^(-100).
    return sum(2*(SCALE*k)**2 * (-PI*k*k/3 + SCALE*k*y).exp()
               for k in range(1, 17)) + arb(1)/2**100


class Pencil:
    def __init__(self, z0, z1):
        # The two prescribed zeros are exact rational complex coordinates.
        c = cross(theta_row(z0), theta_row(z1))
        require(any(abs(x) > 0 for x in c), "dependent evaluation rows")
        a = [(c[0]+I*c[1])/2, (-I*c[0]+c[1])/2, acb(0)]
        self.a = a
        self.b = [v-u for u, v in zip(a, c)]
        self.weight = sum(abs(x) for x in (*self.a, *self.b))
        # Finite Fourier sums here only generate Newton starting points.
        self.modes = []
        for k in range(-12, 13):
            row = [cmath.exp(-math.pi*k*k/3 + 2j*math.pi*k*m/3) for m in MODES]
            self.modes.append((-1j*float(SCALE)*k,
                               dot(row, [complex(v) for v in self.a]),
                               dot(row, [complex(v) for v in self.b])))

    def propose(self, guess, turns):
        z = reduced(guess)
        w = cmath.exp(2j*math.pi*turns)
        for _ in range(15):
            f = fp = 0j
            for k, a, b in self.modes:
                term = (a+w*b)*cmath.exp(k*z)
                f += term
                fp += k*term
            step = f/fp
            z = reduced(z-step)
            if abs(step) < 1e-13:
                return z
        raise ArithmeticError("Newton proposal did not settle")

    def disk_test(self, center, w, phase_error, radius):
        row, deriv = theta_row(acb(center)), theta_row(acb(center), 1)
        b0, b1 = dot(row, self.b), dot(deriv, self.b)
        f = dot(row, self.a) + w*b0
        fp = dot(deriv, self.a) + w*b1
        y = abs(acb(center).imag) + radius
        bucket = math.ceil(16*float(y)) + 1
        require(y <= arb(bucket)/16, "strip rounding")
        curvature = self.weight * curvature_majorant(bucket)
        error = (abs(f) + phase_error*(abs(b0)+radius*abs(b1))
                 + curvature*radius**2/2)
        return error < abs(fp)*radius


def distinct(centers, radii):
    require(all(r < L/2 for r in radii), "disk wraps around torus")
    for i, j in itertools.combinations(MODES, 2):
        require(torus_distance(centers[i], centers[j])[0] > radii[i]+radii[j],
                "overlapping disks on the torus")


def unit_phase(j, n):
    return (I*(2*PI*j/n)).exp()


def certify(first, second, n):
    pencil = Pencil(first, second)
    # The third zero is forced by the sum rule modulo the period lattice.
    third = (3*L/2)*(1+I) - first - second
    initial = [reduced(complex(z)) for z in (first, second, third)]
    vertices = [pencil.propose(z, 0) for z in initial]
    start = vertices.copy()
    for j in range(n):
        w0 = unit_phase(j, n)
        for z in vertices:
            require(pencil.disk_test(z, w0, 0, POINT_RADIUS), "vertex disk")
        middle = [pencil.propose(z, (j+0.5)/n) for z in vertices]
        following = [pencil.propose(z, (j+1)/n) for z in middle]
        radii = []
        for left, center, right in zip(vertices, middle, following):
            need = max(torus_distance(center, endpoint)[1] for endpoint in (left, right))
            # Allow a wider tube than the Newton step, then certify it.
            radius = 2*(need + POINT_RADIUS) + arb(1)/n**2
            require(need+POINT_RADIUS < radius, "endpoint containment")
            ok = pencil.disk_test(center, unit_phase(2*j+1, 2*n), PI/n, radius)
            if not ok:
                # Phase variation can exceed displacement, particularly near a
                # turning point. Try widening while keeping the curvature check.
                for _ in range(8):
                    radius *= arb(3)/2
                    if pencil.disk_test(center, unit_phase(2*j+1, 2*n), PI/n, radius):
                        ok = True
                        break
            require(ok, f"slab {j}/{n} needs finer subdivision")
            radii.append(radius)
        distinct(middle, radii)
        vertices = following
    distinct(start, [POINT_RADIUS]*3)
    # A small final disk inside a twice-as-large initial isolating disk
    # identifies the returning zero without presuming equal floating centers.
    perm = []
    for z in vertices:
        require(pencil.disk_test(z, acb(1), 0, POINT_RADIUS), "final disk")
        hits = [i for i, p in enumerate(start)
                if torus_distance(z, p)[1] + POINT_RADIUS < 2*POINT_RADIUS]
        require(len(hits) == 1, "ambiguous return")
        require(pencil.disk_test(start[hits[0]], acb(1), 0, 2*POINT_RADIUS),
                "initial return disk")
        perm.append(hits[0])
    require(sorted(perm) == list(MODES), "not a permutation")
    # Confirm that endpoint labels agree with the prescribed zeros at t=0,
    # including the Abel-forced third, up to integer lattice shifts.
    for exact, p in zip((first, second, third), start):
        delta = exact - acb(p)
        d = complex(delta)
        shift = acb(round(d.real/float(L)), round(d.imag/float(L)))
        require(abs(delta-L*shift) < POINT_RADIUS, "initial label")
    return tuple(perm)


def point(x, y):
    return acb(arb(x), arb(y))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--slabs", type=int, default=2048)
    args = parser.parse_args()
    if args.slabs < 1:
        parser.error("--slabs must be positive")
    for name, a, b in [
        ("Eq. 16, first two zeros exact", point("1.5", "1.5"), point("2", "3")),
        ("Eq. 17, first two zeros exact", point("2.1", "2.1"), point("1.4", "3.4")),
    ]:
        p = certify(a, b, args.slabs)
        print(f"{name}: pi -> {p}, 2*pi -> {tuple(p[i] for i in p)}", flush=True)
