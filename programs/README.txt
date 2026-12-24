Programs for "There are no classical de Sitter solutions with parallel sources on group manifolds with constant fluxes, and no-go theorems in higher dimensions"
(all results except Theorems 31, 37 and 38: group manifolds with constant fluxes and smeared sources)
Arhan Canli, Quantavane, preprint, version 3.0 of 24 December 2026

The programs for one set of O6-planes without symmetry (Theorem 6) are in the folder one_set_o6, with their own README.txt.
The program for Section 14 (Theorems 37 and 38, varying warp factor and dilaton) is varying/check_varying.py, with a README.txt in its folder.
The programs for Theorem 31 (Section 13, spaces that are homogeneous transverse to the sources) are in the folder transverse, with their own
README.txt.
This file is about the other programs.

Needs Python 3 with numpy and python-flint (tested with python-flint 0.9.0). Each command runs in a few seconds and under 60 MB,
except verify_p6_diag_1.py (about 10 s) and verify_p6_diag_2.py (about 1 minute, 90 MB).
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
  check_p6_diag.py       the theorem for one set of O6/D6 with Z2 x Z2 symmetry, equations: all equations for diagonal data, computed as
                         polynomials with program A or B, span the same space as the 14 equations of the paper; and the formulas in the
                         proof that the brackets are then diagonal too, at random rational data
  verify_p6_diag_1.py    first verifier of the sum-of-squares certificate of that theorem (standard library only)
  verify_p6_diag_2.py    second verifier (python-flint), written separately; it takes the 14 equations from p6_diag_equations.txt and also
                         tests that altered certificates are rejected. Both verifiers accept other files: [basis file] [certificate file]
  p6_diag_basis.txt      the certificate, polynomials: a line "BLOCK s ... n" starts block b with factor s (0: factor 1, L: factor Lambda) and n
                         polynomials, one per line, as terms exponents:coefficient; the 16 exponents belong to
                         F0 f1 f2 f3 h a1 a2 a3 w0 w1 w2 w3 m1 m2 m3 L (h is a_0 in the paper)
  p6_diag_certificate.txt  the certificate, the 20 positive definite matrices G_b (lower triangles, rational numbers)
  p6_diag_equations.txt  the 14 equations in the same format, one per line (another basis of the same span; check_p6_diag.py compares them)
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
  python3 check_p6_diag.py A            RESULT program A ok 280 bad 0
  python3 check_p6_diag.py B            RESULT program B ok 280 bad 0
  python3 verify_p6_diag_1.py           RESULT certificate valid: every real zero with L >= 0 has L = 0
  python3 verify_p6_diag_2.py           RESULT certificate confirmed: every real zero with L >= 0 has L = 0
  python3 example_d5.py 18              RESULT properties computed
                                        (and, above it: RESULT formal zero, frequency ratio 18, interval test passed: True)

The programs check_p6_diag.py, verify_p6_diag_1.py and verify_p6_diag_2.py end with exit code 1 when a test fails, also under python3 -O. A rejected certificate gives the last line
"RESULT certificate REJECTED: ...".

The counts for A and B differ in the second script because program B also lists components that vanish trivially.

What the programs do not do: they check identities, the solved Jacobi systems and the values in the example. The case distinctions,
the parity arguments and the inequalities of the proofs are done by hand in the paper.
