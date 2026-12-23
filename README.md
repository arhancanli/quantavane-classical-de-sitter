# No classical de Sitter solution from one set of O4-, O5- or O6-planes, up to three cases

**Arhan Canli** (Quantavane). Preprint, version 1.6, 23 December 2026: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

Can string theory give a universe that expands in an accelerated way, as ours does, already at the classical level? Andriot conjectured in 2019
([arXiv 1902.10093](https://arxiv.org/abs/1902.10093), Conjecture 1) that the simplest set-ups, with one family of parallel orientifold planes and D-branes, never do. The open cases were p = 4, 5, 6.

**All results here are for one class of spaces:** type IIA and IIB supergravity on group manifolds with constant fluxes and smeared sources, constant dilaton and no warping.

1. **Four dimensions.** The conjecture holds in this class for p = 4 and p = 5. For p = 6 it holds for every Lie algebra except so(4), so(3,1) and so(2,2). For these three there is no solution that is invariant (brackets, metric and fluxes) under the Z2 x Z2 orbifold group; this part is computer-assisted, by an exact sum-of-squares certificate checked with two independent programs. The general case stays open; a numerical search there found no solution.
2. **Six dimensions and more.** No de Sitter solution for any orthogonal sources, supersymmetric or not.
3. **Five dimensions.** None for the supersymmetric source configurations that Andriot and Horer ([arXiv 2208.14462](https://arxiv.org/abs/2208.14462)) had left open, and none for any orthogonal sources whose currents are closed one by one.

**What was known.** For six dimensions with one set of O6-planes a scan of gauged supergravity (Dibitetto, Fernández-Melgarejo, Nozawa, arXiv 1912.04142) had already found no de Sitter point. For p = 6 the SO(3)-symmetric vacua were classified before (Dibitetto, Guarino, Roest, arXiv 1102.0239), which contains the SO(3)-symmetric part of our Z2 x Z2 result, and one of our conditions is Andriot's. For the other cases we found no earlier proof. If you know
one, please open an issue and it will be credited.

**What stays open.** p = 6 for the three algebras named above, for metrics that are not aligned with the algebra and for aligned metrics with F4 not zero; so the conjecture is still open for p = 6. Also open: general compact manifolds, fluxes that vary, and warping. The paper also contains a formal zero of the smeared equations in five dimensions. It is **not** a de Sitter solution of string theory: its "branes" cannot lie
anywhere, it has a tachyon, and it is not in the classical regime. It only shows that one hypothesis cannot be dropped.

**Two source sets.** The related conjecture for two intersecting source sets is treated in [quantavane-two-source-de-sitter](https://github.com/arhancanli/quantavane-two-source-de-sitter). There de Sitter solutions of the smeared equations do exist, one of them on a six-torus with O4-planes and D6-branes.

## Checked by Lean
All theorems of the paper except the Z2 x Z2 theorem are proved in Lean 4 with Mathlib, with nothing assumed and only the three standard axioms (folder `lean`; [public build](https://github.com/arhancanli/quantavane-classical-de-sitter/actions/workflows/lean.yml)):

| Statement | Lean name |
|---|---|
| four dimensions, one set of O4/D4 (p = 4) | `QGdS.no_deSitter_O4` |
| four dimensions, one set of O5/D5 (p = 5) | `QGdS.no_deSitter_O5` |
| four dimensions, one set of O6/D6 (p = 6): a de Sitter solution needs a nondegenerate Killing form, with 0, 3 or 4 plus signs, and F6 = 0; so the algebra is semisimple | `QGdS.osix`, `QGdS.osix_normal_form`, `QGdS.osix_signature`, `QGdS.osix_F6`, `QGdS.osix_not_pos` |
| five dimensions | `QGdS.no_deSitter_d5` |
| six or more dimensions, any orthogonal source sets | `QGdS.no_deSitter_d_ge_six` |
| the hypotheses are not contradictory: flat solutions on tori | `QGdS.minkowski_O4`, `QGdS.minkowski_O6_d5` |

Not in Lean: the Z2 x Z2 theorem (the reduction to fourteen equations and the certificate, which two separately written programs check), the step from the Killing form to the names so(4), so(3,1), so(2,2), and the formal zero in five dimensions. What Lean cannot check is whether the definitions say what they should: see `Config`, `Core` and `IsSolution` in `lean/QGdSDef.lean`, which follow Section 2 of the paper.

## Check it
The case distinctions are done by hand in the paper. The polynomial identities behind them are checked in exact arithmetic by two programs that share no code. The Z2 x Z2 theorem for p = 6 also needs a certificate that is too long to check by hand; two more programs without shared code check it. Python 3; `pip install numpy python-flint`.
```sh
cd programs
python3 check_equations.py      # the equations, tested on published solutions
python3 check_p5.py A           # p = 5; second program: check_p5.py B
python3 identities_d4.py A      # p = 4; second program: identities_d4.py B
python3 check_p6.py A           # p = 6; second program: check_p6.py B
python3 check_p6_diag.py A      # p = 6 with Z2 x Z2 symmetry, the equations; second program: check_p6_diag.py B
python3 verify_p6_diag_1.py     # the certificate, first verifier (Python standard library only)
python3 verify_p6_diag_2.py     # the certificate, second verifier
```
`programs/README.txt` lists all commands and the last line each one must print. The workflow [Checks](https://github.com/arhancanli/quantavane-classical-de-sitter/actions/workflows/checks.yml) runs them on a GitHub machine. Each runs in a few seconds, `verify_p6_diag_1.py` in about 10 seconds and `verify_p6_diag_2.py` in about a minute.

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proofs, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
