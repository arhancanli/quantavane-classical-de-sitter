# There are no classical de Sitter solutions with parallel sources on group manifolds with constant fluxes

**Arhan Canli** (Quantavane). Preprint, version 3.1, 25 December 2026: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

Can string theory give a universe that expands in an accelerated way, as ours does, already at the classical level? Andriot conjectured in 2019
([arXiv 1902.10093](https://arxiv.org/abs/1902.10093), Conjecture 1) that the simplest set-ups, with one family of parallel orientifold planes and D-branes, never do. The open cases were p = 4, 5, 6.

**Results 1 to 3 are for one class of spaces:** type IIA and IIB supergravity on group manifolds with constant fluxes and smeared sources, constant dilaton and no warping. Result 4 goes beyond group manifolds, under a symmetry assumption. In result 5 warp factor, dilaton and fluxes vary.

1. **Four dimensions.** The conjecture holds in this class: there is no de Sitter solution with one set of O_p-planes and D_p-branes, for any p, any Lie algebra, any left-invariant metric and any constant fluxes that satisfy the orientifold projection. (This condition is part of the theorem. It cannot be dropped for p = 5: see Example 8 of [the paper on parallel planes](https://github.com/arhancanli/quantavane-de-sitter-parallel-planes).) For p = 4 and p = 5 the proof is by hand. For p = 6 a proof by hand leaves the algebras so(4), so(3,1) and so(2,2); the proof for these three was new in version 2.0. It is computer-assisted: the problem is reduced by hand to signs of polynomials in four variables, and two programs, with separately written formulas and arithmetic, certify the signs. A symmetric case needs an exact sum-of-squares certificate, also checked with two programs. The other values of p were known and take one line each.
2. **Six dimensions and more.** No de Sitter solution for any orthogonal sources, supersymmetric or not.
3. **Five dimensions.** None for the supersymmetric source configurations that Andriot and Horer ([arXiv 2208.14462](https://arxiv.org/abs/2208.14462)) had left open, and none for any orthogonal sources whose currents are closed one by one.
4. **Four dimensions, beyond group manifolds (version 2.1, Section 13).** The result for one set of O_p-planes and D_p-branes also holds on every compact six-manifold with the following symmetry: at each point of the universal cover there is an isometry that fixes the point, is +1 along the planes and -1 transverse to them, and acts on the fluxes with the signs of the orientifold projection. So the background is homogeneous transverse to the planes. **This is an extra assumption and not what "smeared" means**; a general compact manifold does not satisfy it. For p = 4 and p = 5 the proof is by hand. For p = 6 a reduction by hand leads to the group manifold theorem, so this case rests on its computer certificate. Examples that are not group manifolds: S³ x S² x S¹ with a suitable O(4)-invariant metric (p = 5), and S³ x S¹ x Σ with any metric on the closed surface Σ, in general not homogeneous (p = 6). For other examples, such as CP³ and S⁵ x S¹, one line is enough; the paper says why. For p = 3, 7, 8, 9 no symmetry is needed, and these cases were known.
5. **Varying warp factor, dilaton and fluxes, for O4-planes along an isometry (version 3.0, Section 14).** M is any compact six-manifold with a Killing field K that preserves the warp factor and the dilaton, and the O4-planes lie along K. D4-, D6- and D8-branes, O6- and O8-planes are allowed in suitable directions. If the source densities are smooth, there is no de Sitter solution. **For localised O4-planes nothing is excluded:** a de Sitter solution then needs a positive flux of one explicit five-form into the sources, which is a condition on the solution near the planes. The fluxes need not be invariant under K, and the orbits of K need not be closed.
6. **An inequality without the string coupling, for smeared sources of any dimensions (version 3.0, Section 14).** For type IIA with Romans mass n0, constant dilaton and no warping it reads |n0| sqrt(Lambda) vol(M) <= (1/4) times the sum over the sources of Q (2 pi l_s)^(8-p) vol(Z), with Q = 2^(p-4) for an O_p-plane, counted on the covering space, and Q = -1 for a D-brane. For localised O-planes it says nothing.

**What was known.** For six dimensions with one set of O6-planes a scan of gauged supergravity (Dibitetto, Fernández-Melgarejo, Nozawa, arXiv 1912.04142) had already found no de Sitter point. For p = 6 the SO(3)-symmetric vacua were classified before (Dibitetto, Guarino, Roest, arXiv 1102.0239), which contains the SO(3)-symmetric part of our Z2 x Z2 result, and one of our conditions is Andriot's. On CP³, SU(3)/T², S⁵ x S¹ and S³ x S² x S¹ de Sitter vacua were excluded before in another setting, type IIA with O6-planes and left-invariant SU(3)-structures (Caviezel, Koerber, Körs, Lüst, Wrase, Zagermann, [arXiv 0812.3551](https://arxiv.org/abs/0812.3551); see also Danielsson, Haque, Shiu, Van Riet, [arXiv 0907.2041](https://arxiv.org/abs/0907.2041)). Manifolds with a reflection at every point were studied by O. Loos (1967) under the name of reflection spaces. A general proof for classical type II supergravity was proposed by H. Skarke ([arXiv 2109.01832](https://arxiv.org/abs/2109.01832)) and withdrawn by its author. Result 5 extends known identities: Blåbäck, Danielsson, Junghans, Van Riet, Wrase, Zagermann ([arXiv 1009.1877](https://arxiv.org/abs/1009.1877), equations (3.23) and (4.22)) have it with localised planes and an independent dilaton: (3.23) for planes along a factor of the space, with H, F2 and F4, and (4.22) for planes along a twisted circle, with F4 alone. Andriot and Blåbäck ([arXiv 1609.00385](https://arxiv.org/abs/1609.00385), equations (4.29) and (4.30) with erratum) have it with all fluxes, parallel sources and the dilaton tied to the warp factor. In both papers the length of K is a constant multiple of the warp factor. If K has closed orbits and no zeros and preserves all fields, result 5 is T-dual to the theorem for O3-planes (Giddings, Kachru, Polchinski, [hep-th/0105097](https://arxiv.org/abs/hep-th/0105097)). Result 6 combines two known kinds of bounds (Andriot, [arXiv 1902.10093](https://arxiv.org/abs/1902.10093), Section 5; Banlaki, Chowdhury, Roupec, Wrase, [arXiv 1811.07880](https://arxiv.org/abs/1811.07880)). For results 5 and 6 the search is not complete: the doctoral theses of D. Junghans ([arXiv 1309.5990](https://arxiv.org/abs/1309.5990)) and J. Blåbäck (Uppsala 2014) were searched by words only, and the thesis of F. F. Gautason was not accessible to us. For results 1 to 4, in the other cases, we found no earlier proof. If you know
one, please open an issue and it will be credited.

**What stays open.** For one set of sources with p = 4, 5, 6: general compact manifolds, where the fields can vary transverse to the planes, even with constant dilaton and no warping; the exception is result 5, p = 4 with smooth source densities and planes along an isometry. For all results: localised sources. For p = 5 and p = 6, and for p = 4 without such an isometry: warping and a varying dilaton. For five and more dimensions: everything outside group manifolds with constant fluxes. With localised O8-planes, a warp factor and a varying dilaton a solution was proposed ([arXiv 1812.04147](https://arxiv.org/abs/1812.04147)) and disputed ([arXiv 1902.08209](https://arxiv.org/abs/1902.08209)); if it is right, the conjecture fails in general. The conjecture itself is worded for all classical solutions; what is proved here is the conjecture in the ansatz in which its author proposes to decide it, and for the spaces of result 4. The paper also contains a formal zero of the smeared equations in five dimensions. It is **not** a de Sitter solution of string theory: its "branes" cannot lie
anywhere, it has a tachyon, and it is not in the classical regime. It only shows that one hypothesis cannot be dropped.

**Two source sets.** The related conjecture for two intersecting source sets is treated in [quantavane-two-source-de-sitter](https://github.com/arhancanli/quantavane-two-source-de-sitter). There de Sitter solutions of the smeared equations do exist, one of them on a six-torus with O4-planes and D6-branes.

## Checked by Lean
The theorems for p = 4, p = 5, five dimensions and six or more dimensions, and for p = 6 the reduction to the three algebras, are proved in Lean 4 with Mathlib, with nothing assumed and only the three standard axioms (folder `lean`; [public build](https://github.com/arhancanli/quantavane-classical-de-sitter/actions/workflows/lean.yml)):

| Statement | Lean name |
|---|---|
| four dimensions, one set of O4/D4 (p = 4) | `QGdS.no_deSitter_O4` |
| four dimensions, one set of O5/D5 (p = 5) | `QGdS.no_deSitter_O5` |
| four dimensions, one set of O6/D6 (p = 6): a de Sitter solution needs a nondegenerate Killing form, with 0, 3 or 4 plus signs, and F6 = 0; so the algebra is semisimple | `QGdS.osix`, `QGdS.osix_normal_form`, `QGdS.osix_signature`, `QGdS.osix_F6`, `QGdS.osix_not_pos` |
| five dimensions | `QGdS.no_deSitter_d5` |
| six or more dimensions, any orthogonal source sets | `QGdS.no_deSitter_d_ge_six` |
| the hypotheses are not contradictory: flat solutions on tori | `QGdS.minkowski_O4`, `QGdS.minkowski_O6_d5` |

Not in Lean: result 4 (Section 13), for every p; results 5 and 6 (Section 14); for p = 6 and the three algebras so(4), so(3,1), so(2,2), the whole proof, that is the Z2 x Z2 theorem with its certificate, the reduction by hand to polynomial signs, and the certificate of these signs; the one-line arguments for p = 3, 7, 8, 9; the step from the Killing form to the names so(4), so(3,1), so(2,2), and the formal zero in five dimensions. What Lean cannot check is whether the definitions say what they should: see `Config`, `Core` and `IsSolution` in `lean/QGdSDef.lean`, which follow Section 2 of the paper.

## Check it
The case distinctions are done by hand in the paper. The polynomial identities behind them are checked in exact arithmetic by two separately written programs. For p = 6 two certificates are too long to check by hand: the sum of squares for the Z2 x Z2 theorem and the polynomial signs for the general case. Each is checked by two programs with separately written formulas and arithmetic. Python 3; `pip install numpy python-flint`.
```sh
cd programs
python3 check_equations.py      # the equations, tested on published solutions
python3 check_p5.py A           # p = 5; second program: check_p5.py B
python3 identities_d4.py A      # p = 4; second program: identities_d4.py B
python3 check_p6.py A           # p = 6; second program: check_p6.py B
python3 check_p6_diag.py A      # p = 6 with Z2 x Z2 symmetry, the equations; second program: check_p6_diag.py B
python3 verify_p6_diag_1.py     # the certificate, first verifier (Python standard library only)
python3 verify_p6_diag_2.py     # the certificate, second verifier
cd one_set_o6                   # p = 6 without symmetry
python3 check_identities.py     # all formulas of the reduction, exact, from the ten-dimensional equations
python3 prove1.py all prove     # the polynomial signs, first program
python3 prove2.py P prove       # second program; the same for M1, M2 and N
cd ../transverse/set_a          # Section 13, spaces homogeneous transverse to the sources, first set of programs
python3 p4.py                   # the same for p5.py, p6.py and consequences.py
cd ../set_b                     # second set, written separately
python3 p4.py                   # the same for p5.py, p6.py and k3.py
cd ../../varying                # Section 14, varying warp factor and dilaton
python3 check_varying.py
```
`programs/README.txt`, `programs/one_set_o6/README.txt` and `programs/transverse/README.txt` list all commands and the last line each one must print. The programs for Section 13 check the formulas; the case distinctions, the inequalities and the integrations there are done by hand and are not checked by program. The program for Section 14 checks its formulas in exact arithmetic; the zeros of K, Stokes' theorem and the behaviour at localised sources are done by hand. The workflow [One set of O6-planes](https://github.com/arhancanli/quantavane-classical-de-sitter/actions/workflows/one_set_o6.yml) runs the programs for the general case p = 6, with controls that must fail; its job "all together" succeeds only if every part is proved by both programs. The workflow [Checks](https://github.com/arhancanli/quantavane-classical-de-sitter/actions/workflows/checks.yml) runs the other programs. On a GitHub machine `prove1.py` needs about two and a half minutes and `prove2.py` about 14 minutes for all regions together, `verify_p6_diag_1.py` about 10 seconds, `verify_p6_diag_2.py` about a minute, and each of the others a few seconds.

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proofs, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Versions
- **3.1** (25 December 2026): wording only. The abstract and this file said "all constant fluxes" and "any constant fluxes" without the orientifold projection, which the Main Theorem assumes. No statement, proof, number or program is changed.
- **3.0** (24 December 2026): Section 14, varying warp factor, dilaton and fluxes for O4-planes along an isometry, and an inequality for smeared sources, with a program in `programs/varying`. The sentences about what stays open are corrected. All other theorems, their proofs and the numbers of their equations are unchanged; the sections on the programs and on Lean are now 15 and 16.
- **2.2** (24 December 2026): wording only; no statement, proof, number or program is changed.
- **2.1** (24 December 2026): Section 13, spaces that are homogeneous transverse to the sources, with programs in `programs/transverse`. The sentences about what stays open are corrected. All other theorems, their proofs and the numbers of their equations are those of version 2.0.
- **2.0** (23 December 2026): the theorem for p = 6 on so(4), so(3,1) and so(2,2), and with it the conjecture for every p on group manifolds with constant fluxes.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
