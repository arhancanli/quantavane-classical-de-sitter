Program for Section 14 of the paper (Theorem 37, O4-planes along a Killing field, and Theorem 38, inequality for smeared sources)
Arhan Canli, Quantavane, preprint, version 3.0 of 24 December 2026

Python 3.9 or newer, standard library only, exact fractions only.
  python3 check_varying.py          the last line must be RESULT ALL CHECKS PASSED (otherwise RESULT CHECKS FAILED and exit code 1)
  python3 check_varying.py 5        the same with other random data

 1  the coefficients of L log a in the proof of Theorem 37, from the equations of Section 14.1
 2  Bochner's formula with the weight w, and d J with all cross terms, at random second-order Taylor polynomials of a metric with a Killing
    field, of the warp factor, of the dilaton and of a four-form that is not invariant under the field
 3  the three brackets in d J are sums of squares
 4  the flat O4/D4 solution with an arbitrary smooth source density obeys the four-dimensional and the 36 internal Einstein components, the
    dilaton equation and the Bianchi identity of Section 14.1, and has J = 0; this tests signs and factors of the terms with F4 and
    with O4-planes, not those of the other fluxes and sources
 5  the constant 3/50 of Theorem 38

Each part contains a control, a wrong statement that it has to reject. Not checked by program: the zeros of the Killing field, the use of
Stokes' theorem, the behaviour at localised sources, the averages over the source planes, and the inequality of Cauchy and Schwarz for the
integrals in the proof of Theorem 38.
