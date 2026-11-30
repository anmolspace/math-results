# Quantum-physics research drafts

These two mathematical-physics papers include their sources, verification programs, and Lean files. Both are research drafts open to independent review.

## Two copies of the qutrit Werner–Holevo channel

Werner and Holevo predicted in 2002 that product and maximally entangled inputs exchange global optimality at a Schatten exponent of about 4.7823. This draft gives a proof for every finite exponent above one, including both equality cases, and identifies a separate local transition at three. [Read the PDF](werner-holevo.pdf) · [LaTeX source](werner-holevo.tex) · [Original paper](https://arxiv.org/abs/quant-ph/0203003) · [Catalog draft](https://github.com/Okidoki9903/unsolved-science/pull/2169)

The rational certificate bounds the crossover and the polynomial used in the proof. A separate interval calculation uses explicit channel eigenvalues and verifies that all four Bernstein coefficients of the residual exceed five. The Lean file checks four algebraic identities. [Rational certificate](verify_threshold.py) · [Interval cross-check](crosscheck_crossover.py) · [Lean identities](SpectralIdentities.lean)

## Which zeros of a periodic quantum state exchange places?

For collision-free periodic orbits on the square torus, this draft gives a criterion for which zeros exchange and an explicit qubit inequality. For two three-level states reconstructed from Tabuni’s printed coordinates, it certifies the returns after half and full printed periods. [Read the PDF](zero-paths.pdf) · [LaTeX source](zero-paths.tex) · [Tabuni’s original question](https://publications.waset.org/16157.pdf) · [Catalog draft](https://github.com/Okidoki9903/unsolved-science/pull/2110)

The interval certificate isolates each moving zero. A separate implementation checks 816 qubit inputs by evaluating theta functions at the four half periods and tests cycle-count inversion on 683 partitions. The Lean files cover the finite counting and permutation-parity arguments. [Interval certificate](verify_theta.py) · [Theta and cycle cross-check](crosscheck_zero_paths.py) · [Cycle counts](CycleCounts.lean) · [Period parity](PeriodParity.lean)

## Reproduce the checks

From this directory, use Python 3.11 or later. The rational Werner–Holevo certificate uses the standard library. The three interval-based programs require python-flint 0.8.0.

```sh
python3 -m pip install python-flint==0.8.0
python3 verify_threshold.py
python3 crosscheck_crossover.py
python3 crosscheck_zero_paths.py
python3 verify_theta.py --slabs 3072
```

Each Lean file compiles with Lean and Mathlib v4.36.0. The PDFs give the analytic arguments and the scope of the formal checks.
