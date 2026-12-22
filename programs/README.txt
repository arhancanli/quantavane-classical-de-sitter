Programs for "No-go theorems for classical de Sitter solutions on group manifolds: one set of O4-, O5- or O6-planes, and higher dimensions"
(all results: group manifolds with constant fluxes and smeared sources)
Arhan Canli, Quantavane, preprint of 22 December 2026

Needs Python 3 with numpy and python-flint (tested with python-flint 0.9.0). Each command runs in a few seconds and under 60 MB.
Lam is the cosmological constant with R_{mu nu} = Lam g_{mu nu}; g_s is absorbed in the RR fluxes; t = g_s T10/(p+1).

Files
  equations_a.py         program A: the ten-dimensional equations, written with exterior algebra (a module, no output)
  equations_b.py         program B: the same equations from the first variation of the d-dimensional potential, written with
                         explicit tensors; no code shared with program A (a module, no output)
  check_equations.py     tests the equations. Four points published in arXiv:2201.04152 satisfy them to the digits given (three dS4;
                         one AdS4 with F5 not zero), and so does the nearly Kaehler AdS4 solution of massive IIA on SU(2)xSU(2)
                         (hep-th/0403049, hep-th/0412250), where F0, F2, F4, F6 and H are all non-zero. Wrong signs are seen to fail.
                         Programs A and B agree on random data. Also prints |d vol_perp| for the source sets of the published points.
  identities_d5_d6.py    exact polynomial identities over the rationals used in the theorems for d = 6 and d = 5
  identities_d4.py       the same for the theorem for d = 4 with one set of O4/D4, including the matrix equation at the end of the proof
  check_p5.py            the same for the theorem for d = 4 with one set of O5/D5: the Jacobi system, the Einstein, H, F3 and dH
                         identities of the four lemmas, and the T-duality step (every equation for one O4 set is a rational
                         linear combination of the equations for one O5 set with a central direction)
  check_p6.py            the identities of the theorem for d = 4 with one set of O6/D6 (the algebra written with one symmetric matrix Q, the exact
                         identity for tr Q, the case det Q = 0 for rank 0, 1, 2, and F6 = 0 for det Q not 0), at random rational data
  example_d5.py          the formal zero in d = 5: Newton iteration, interval Newton (Krawczyk) existence test in ball arithmetic,
                         then its properties. This point is not a physical solution; see the paper.
  example_properties.py  used by example_d5.py: source currents, D6 planes, second variation, size (floating point)

Commands and expected last lines
  python3 check_equations.py            RESULT entries compared 2070 different 0
  python3 identities_d5_d6.py A         RESULT program A ok 163 bad 0
  python3 identities_d5_d6.py B         RESULT program B ok 314 bad 0
  python3 identities_d4.py A            RESULT program A ok 23 bad 0
  python3 identities_d4.py B            RESULT program B ok 23 bad 0
  python3 check_p5.py A                 RESULT program A ok 25 bad 0
  python3 check_p5.py B                 RESULT program B ok 25 bad 0
  python3 check_p6.py A                    RESULT program A ok 1188 bad 0
  python3 check_p6.py B                    RESULT program B ok 1376 bad 0
  python3 example_d5.py 18              RESULT properties computed
                                        (and, above it: RESULT formal zero, frequency ratio 18, interval test passed: True)

The counts for A and B differ in the second script because program B also lists components that vanish trivially.

What the programs do not do: they check identities, the solved Jacobi systems and the values in the example. The case distinctions,
the parity arguments and the inequalities of the proofs are done by hand in the paper.
