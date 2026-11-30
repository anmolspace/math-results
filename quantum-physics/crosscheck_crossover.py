"""Independent interval check of the crossover majorant (python-flint 0.8.0).

This calculation uses explicit eigenvalues and Bernstein interpolation. It does
not import the rational certificate or use its moment recurrence.
"""
from math import comb
from flint import arb, arb_mat, ctx


def run():
    ctx.prec = 192
    a, b = arb(1) / 3, arb(4) / 3

    def gap(p):
        return b**p + 8*a**p - 4

    # Each bisection point is exactly dyadic. Strict signs isolate the root.
    lo, hi = arb(4), arb(5)
    if not (gap(lo) < 0 < gap(hi)):
        raise ArithmeticError("Invalid initial bracket")
    for _ in range(125):
        mid = (lo + hi)/2
        val = gap(mid)
        if val < 0:
            lo = mid
        elif val > 0:
            hi = mid
        else:
            raise ArithmeticError("Undetermined bisection sign")
    p = lo.union(hi)

    # All seven interpolation conditions, including the two conditions at zero.
    rows, rhs = [], []
    for z in (arb(0), a, arb(1), b):
        rows.append([arb(1)] + [z**k for k in range(1, 7)])
        rhs.append(arb(0) if z == 0 else z**p)
        if z != b:
            rows.append([arb(0), arb(1)] + [k*z**(k-1) for k in range(2, 7)])
            rhs.append(arb(0) if z == 0 else p*z**(p-1))
    h = arb_mat(rows).solve(arb_mat([[v] for v in rhs])).entries()

    def polynomial(z):
        value = arb(0)
        for c in reversed(h):
            value = value*z + c
        return value

    # On (x,y,y) there are three eigenvalues x, four y, and the two roots
    # of z^2-(2-x)z+4y^2. This also follows from the 2x2 symmetric block.
    basis, values = [], []
    for j in range(1, 5):
        t = arb(j)/5
        x, y = (1+2*t)/3, (1-t)/3
        delta = ((2-x)**2 - 16*y**2).sqrt()
        plus, minus = (2-x+delta)/2, (2-x-delta)/2
        trace = 3*polynomial(x) + 4*polynomial(y) + polynomial(plus) + polynomial(minus)
        values.append([(4-trace)/(t*t*(1-t))])
        basis.append([comb(3, k)*t**k*(1-t)**(3-k) for k in range(4)])
    coeffs = arb_mat(basis).solve(arb_mat(values)).entries()
    for k, c in enumerate(coeffs):
        print(f"Bernstein coefficient {k}: {c.str(12)}")
        if not c > 5:
            raise ArithmeticError("Insufficient positive margin")
    print("All four coefficients exceed 5, so the cubic exceeds 5 on [0,1].")
    print(f"Critical exponent: {p.str(26)}")


if __name__ == "__main__":
    run()
