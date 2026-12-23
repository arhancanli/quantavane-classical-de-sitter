Programs for Section 13 of the paper (Theorem 31, spaces that are homogeneous transverse to the sources)
Arhan Canli, Quantavane, preprint, version 2.1 of 24 December 2026

Python 3.9 or newer, standard library only. Run each program inside its folder (set_a or set_b), for example
  cd set_a; ../run_and_check.sh python3 p4.py
The last line is RESULT ALL CHECKS PASSED, or RESULT CHECKS FAILED and an exit code different from zero. run_and_check.sh fails unless the
first of these lines is in the output. Each program contains a control, a wrong statement that it has to reject. Section and equation numbers
are those of the paper, version 2.1. Everything is in exact fractions, except the last part of set_a/consequences.py.

set_a: comparison with the formulas of the paper at random rational points. The Ricci tensor and the flux equations are computed in two ways.
  homog.py          common part: brackets, invariant forms, Ricci tensor of G'/K', star operator
  p4.py             Section 13.4, last case: brackets, Bianchi identities, flux equations, Einstein equations
  p5.py             Section 13.5: the same
  p6.py             Section 13.6: equation (75) for 25 metrics (Gauss-Codazzi), equation (76) and the bounds (62) and (78) at 60 points
  consequences.py   equations (67), (68), (71) are linear combinations of the trace and Einstein equations; then the last inequality of
                    Section 13.5 at sample points in floating point (this is not a proof; the proof is by hand)

set_b: written separately, without the Killing form, the connection map or Gauss-Codazzi: polynomials with rational coefficients, exterior
algebra, Cartan's structure equations.
  cart.py           common part
  p4.py             Section 13.4, last case, with letters: Jacobi identities, the most general invariant fluxes, all flux equations, (67), (68)
  p5.py             Section 13.5, with letters: Jacobi identities of the general equivariant brackets, the reduced algebra, all flux
                    equations, (71)
  p6.py             Section 13.6: equation (75) for 5 metrics, (76) at 20 points, and the H equation behind (78) for 4 metrics, with Taylor
                    series along the geodesic. The slowest program, a few seconds
  k3.py             Section 13.1: the example K3 x T^2 at a point

Not checked by program: Sections 13.2 and 13.3, the case distinctions, the inequalities, and the integrations. For p = 6 the theorem also needs
Theorem 6 (computer certificate, folder ../one_set_o6).
