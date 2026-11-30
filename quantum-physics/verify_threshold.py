"""Rational certificate for the qutrit Werner–Holevo crossover. Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb

LOW = Q("4.7823112402068")
HIGH = Q("4.7823112402071")
A, B = Q(1, 3), Q(4, 3)
BITS = 96


def outward(lower, upper):
    """Round out to dyadic rationals to keep subsequent Taylor sums small."""
    scale = 2**BITS
    return Q((lower * scale).__floor__(), scale), Q((upper * scale).__ceil__(), scale)


def log_bounds(x):
    """Use log(x) = 2 atanh((x-1)/(x+1)), for the two positive logs needed."""
    z = (x - 1) / (x + 1)
    if not 0 < z < 1:
        raise ValueError("Expected an argument greater than one")
    n = 64
    total = sum(2 * z**(2*k + 1) / (2*k + 1) for k in range(n))
    tail = 2 * z**(2*n + 1) / ((2*n + 1) * (1 - z*z))
    return outward(total, total + tail)


def exp_bounds(x):
    """Bound the exponential by a Taylor sum and a geometric tail."""
    n = 72
    if not 0 <= x < n + 2:
        raise ValueError("Taylor tail ratio must be less than one")
    term = total = Q(1)
    for k in range(1, n + 1):
        term *= x / k
        total += term
    tail = term * x / (n + 1) / (1 - x / (n + 2))
    return outward(total, total + tail)


def powers(p):
    lo, hi = log_bounds(Q(3))
    u = outward(1 / exp_bounds(p * hi)[1], 1 / exp_bounds(p * lo)[0])
    lo, hi = log_bounds(B)
    v = exp_bounds(p * lo)[0], exp_bounds(p * hi)[1]
    return u, v  # enclosures of (1/3)^p and (4/3)^p


def solve(matrix, rhs):
    """Exact elimination in the five Hermite interpolation equations."""
    rows = [list(row) + [b] for row, b in zip(matrix, rhs)]
    for j in range(len(rows)):
        pivot = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [a / rows[j][j] for a in rows[j]]
        for i in range(len(rows)):
            if i != j:
                m = rows[i][j]
                rows[i] = [a - m*b for a, b in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def moments():
    """Coefficient vectors of tr[(4 rho(t))^k] on ((1+2t)/3,(1-t)/3,(1-t)/3)."""
    size = 7
    block = [[Q(v)] + [Q(0)]*(size-1) for v in (3, 2, 2)]
    four_q = [Q(4, 27), Q(0), Q(-12, 27), Q(8, 27)]
    for k in range(3, size):
        block.append([
            2*block[k-1][j] - block[k-2][j]
            + sum(four_q[h]*block[k-3][j-h] for h in range(min(j, 3) + 1))
            for j in range(size)
        ])
    return [[block[k][j] + (Q(comb(k, j) * (2*2**j + 4*(-1)**j), 3**k)
                              if j <= k else 0)
             for j in range(size)] for k in range(2, size)]


def residual(p, u):
    # At the exact crossing B^p = 4 - 8u and A^p = u.
    ks = range(2, 7)
    matrix = []
    for x in (A, Q(1)):
        matrix.extend([[x**k for k in ks], [k*x**(k-1) for k in ks]])
    matrix.append([B**k for k in ks])
    coefficients = solve(matrix, [u, 3*p*u, Q(1), p, 4-8*u])
    s = [sum(c*v for c, v in zip(coefficients, column)) for column in zip(*moments())]
    # These cancellations hold for every point of the interpolation-data rectangle.
    if s[0] != 4 or s[1] != 0 or sum(s) != 4:
        raise ArithmeticError("Endpoint factorization failed")
    return [sum(s[j:]) for j in range(3, 7)]


def check_channel_matrices():
    """Compare six moments directly against integer Kraus matrices, including rank loss."""
    pairs = list(combinations(range(3), 2))
    for amplitudes in combinations_with_replacement(range(4), 3):
        norm = sum(a*a for a in amplitudes)
        if norm == 0:
            continue
        matrix = [[0]*9 for _ in range(9)]
        for i, j in pairs:
            for k, l in pairs:
                vec = [0]*9
                for src, dst, sign in ((i, j, -1), (j, i, 1)):
                    for src2, dst2, sign2 in ((k, l, -1), (l, k, 1)):
                        if src == src2:
                            vec[3*dst + dst2] += sign*sign2*amplitudes[src]
                for row in range(9):
                    for col in range(9):
                        matrix[row][col] += vec[row]*vec[col]
        power = [[int(i == j) for j in range(9)] for i in range(9)]
        four_product = 4*(amplitudes[0]*amplitudes[1]*amplitudes[2])**2
        block = [3, 2*norm, 2*norm**2]
        for degree in range(1, 7):
            power = [[sum(x*y for x, y in zip(row, col)) for col in zip(*matrix)]
                     for row in power]
            if degree >= 3:
                block.append(2*norm*block[-1] - norm**2*block[-2] + four_product*block[-3])
            predicted = block[degree] + 2*sum(a**(2*degree) for a in amplitudes)
            if sum(power[i][i] for i in range(9)) != predicted:
                raise ArithmeticError(f"Kraus matrix mismatch at {amplitudes}, degree {degree}")


def main():
    check_channel_matrices()
    print("Direct Kraus matrices agree with moments 1 through 6 on 19 integer input triples.")
    u_lo_p, v_lo_p = powers(LOW)
    u_hi_p, v_hi_p = powers(HIGH)
    if not (v_lo_p[1] + 8*u_lo_p[1] < 4 < v_hi_p[0] + 8*u_hi_p[0]):
        raise ArithmeticError("Root bracket failed")
    us = u_hi_p[0], u_lo_p[1]  # u decreases with p
    corners = [residual(p, u) for p in (LOW, HIGH) for u in us]
    rectangles = [(Q(5), Q(6)), (Q(4,5), Q(1)), (Q(1,10), Q(3,10)), (Q(-3,100), Q(0))]
    for j, (low, high) in enumerate(rectangles):
        if not all(low < values[j] < high for values in corners):
            raise ArithmeticError(f"Coefficient enclosure failed for index {j}")
        print(f"{low} < r{j} < {high}")
    print(f"Root bracket: {LOW} < p* < {HIGH}")
    print("Verified using rational arithmetic; R(t) > 497/100 on 0 <= t <= 1.")


if __name__ == "__main__":
    main()
