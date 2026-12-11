# A vector-valued paramodular eigenform in S₂,₄(K(30)) and a mod-7 Harder-type congruence for the tenth Bessel moment

Jouni Helminen · Independent Researcher · v1.0.0

We identify a rational quinary Hecke eigenline whose spin polynomial agrees with that of the twice-twisted tenth Kloosterman moment at every prime from 7 through 41. Its ramified Hecke eigenvalues recover the three cubics selected in a functional-equation test, including a dyadic linear factor invisible to the finite-field count. At all 91 good primes <i>p</i> ≠ 7 through 499 the moment polynomial is congruent modulo 7 to the product of two Tate factors and the polynomial of a weight-eight elliptic newform. Exactly two of these comparisons lift modulo 49. A separate Eisenstein witness at 233 proves irreducibility over ℚ<sub>7</sub>. At all 92 good primes through 499 the reduction modulo two is (1 + <i>T</i>)<sup>4</sup>. In the six-letter residual action, primes through 79 exclude 17,026 catalogued orbit fields. A direct search excludes every primitive <i>A</i><sub>6</sub> or <i>S</i><sub>6</sub> orbit field tame at 3 and 5 with <i>v</i><sub>2</sub>(<i>d</i><sub><i>K</i></sub>) ≤ 11 and ramification confined to {2, 3, 5}. The second elementary layer has relative rank 18 and exponent at most four over ℚ. Under a symplectic realization with multiplier <i>χ̄</i><sub><i>ℓ</i></sub><sup>7</sup>, Frobenius witnesses force full residual image at <i>ℓ</i> = 11, 13, 17, 19, 23 and index seven at 29. The global spin identification remains conjectural.

## Manuscript

Read [the paper](main.pdf). Build from [the source](main.tex) with `latexmk -pdf main.tex` using TeX Live.

## Verification

Checks ten tables, the field census and the Lean certificates. PARI/GP 2.17.3, NumPy, SymPy, python-flint and a C++17 compiler are required. The optional `--recount` also requires FLINT 3 and pkg-config. Install Python 3.10+, Lean 4.36.0 (with leanchecker), TeX Live and Poppler. From the release directory run

```sh
python3 -B verify_paper.py
```

## License

The manuscript and figures use CC BY 4.0. See [LICENSE](LICENSE) for software terms.

The two historical polynomial catalogues in `sources/` are attributed to Jones and Roberts in the manuscript.
