"""Independent checks of periodic zero paths. Requires python-flint==0.8.0."""
from fractions import Fraction
from itertools import product
from math import gcd
from flint import acb, arb, ctx, fmpz


def parts(n, least=1):
    if not n:
        yield ()
    for k in range(least, n+1):
        for tail in parts(n-k, k):
            yield (k, *tail)


def orbit_count(permutation, power):
    seen = set()
    cycles = 0
    for i in range(len(permutation)):
        if i not in seen:
            cycles += 1
            while i not in seen:
                seen.add(i)
                for _ in range(power):
                    i = permutation[i]
    return cycles


def audit_inversion(limit=15):
    total = 0
    for n in range(1, limit+1):
        for partition in parts(n):
            perm = []
            for k in partition:
                start = len(perm)
                perm.extend([start+(j+1) % k for j in range(k)])
            counts = [0]+[orbit_count(perm, m) for m in range(1,n+1)]
            multiples = [0]
            for d in range(1,n+1):
                phi = sum(gcd(i,d)==1 for i in range(1,d+1))
                value = sum(int(fmpz(d//j).moebius_mu())*counts[j]
                            for j in range(1,d+1) if d%j==0)
                multiples.append(Fraction(value, phi))
            for k in range(1,n+1):
                value = sum(int(fmpz(j).moebius_mu())*multiples[k*j]
                            for j in range(1,n//k+1))
                if value != partition.count(k):
                    raise ArithmeticError(f"Cycle inversion failed for {partition}")
            total += 1
    print(f"Recovered every cycle count for {total} partitions through dimension {limit}.")


def audit_qubit():
    ctx.prec = 160
    # Evaluate the original theta basis directly at the four half periods.
    # Coordinates are already divided by the torus period.
    tau = acb(0, arb(1)/2)
    half_rows = []
    for j,k in product(range(2), repeat=2):
        pos = acb(j,k)/2
        half_rows.append([(arb(m)/2-pos).modular_theta(tau)[2] for m in range(2)])
    spinors = [(1,0),(0,1),(1,1),(1,1j),(1,1+1j),(1+1j,2-1j),(2+1j,-1+2j)]
    counts = [0,0]
    boundary = stationary = 0
    for hx,hy,hz in product(range(-2,3), repeat=3):
        h2 = hx**2+hy**2+hz**2
        if not h2:
            continue
        norm = arb(h2).sqrt()
        for a,b in spinors:
            aa = int((complex(a).conjugate()*a).real)
            bb = int((complex(b).conjugate()*b).real)
            ab = complex(a).conjugate()*b
            v = Fraction(2*hx*int(ab.real)+2*hy*int(ab.imag)+hz*(aa-bb), aa+bb)
            if v*v == h2:
                stationary += 1
                continue
            low, high = (abs(hx)-abs(hz))**2, (abs(hx)+abs(hz))**2
            if 2*v*v in (low, high):
                boundary += 1
                continue
            s = [acb(a), acb(b)]
            hs = [hz*s[0]+acb(hx,-hy)*s[1], acb(hx,hy)*s[0]-hz*s[1]]
            minus = [(z-m/norm)/2 for z,m in zip(s,hs)]
            plus = [(z+m/norm)/2 for z,m in zip(s,hs)]
            # The discriminant on the spectral pencil is the product of four
            # linear half-period evaluations. Each root in the disk contributes
            # one transposition. Count them by the argument principle.
            inside = 0
            for row in half_rows:
                const = abs(sum(u*z for u,z in zip(row,minus)))
                slope = abs(sum(u*z for u,z in zip(row,plus)))
                if const < slope:
                    inside += 1
                elif not const > slope:
                    raise ArithmeticError("Unresolved branch on unit circle")
            parity = inside % 2
            if parity != (low < 2*v*v < high):
                raise ArithmeticError(f"Exchange mismatch for {hx,hy,hz,a,b}")
            counts[parity] += 1
    print(f"Theta discriminant: {counts[0]} returns, {counts[1]} exchanges.")
    print(f"Excluded exact collisions: {boundary}; stationary rays: {stationary}.")


if __name__ == "__main__":
    audit_inversion()
    audit_qubit()
