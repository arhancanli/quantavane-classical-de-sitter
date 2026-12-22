# No classical de Sitter solution from one set of O4- or O5-planes

**Arhan Canli** (Quantavane). Preprint, 22 December 2026: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

Can string theory give a universe that expands in an accelerated way, as ours does, already at the classical level? Andriot conjectured in 2019
([arXiv 1902.10093](https://arxiv.org/abs/1902.10093), Conjecture 1) that the simplest set-ups, with one family of parallel orientifold planes and D-branes, never do. The open cases were p = 4, 5, 6.

**All results here are for one class of spaces:** type IIA and IIB supergravity on group manifolds with constant fluxes and smeared sources, constant dilaton and no warping.

1. **Four dimensions.** The conjecture holds in this class for p = 4 and p = 5. The case p = 6 stays open.
2. **Six dimensions and more.** No de Sitter solution for any orthogonal sources, supersymmetric or not.
3. **Five dimensions.** None for the supersymmetric source configurations that Andriot and Horer ([arXiv 2208.14462](https://arxiv.org/abs/2208.14462)) had left open, and none for any orthogonal sources whose currents are closed one by one.

**What was known.** For six dimensions with one set of O6-planes a scan of gauged supergravity (Dibitetto, Fernández-Melgarejo, Nozawa, arXiv 1912.04142) had already found no de Sitter point. For the other cases we found no earlier proof. If you know
one, please open an issue and it will be credited.

**What stays open.** General compact manifolds, fluxes that vary, warping, p = 6. The paper also contains a formal zero of the smeared equations in five dimensions. It is **not** a de Sitter solution of string theory: its "branes" cannot lie
anywhere, it has a tachyon, and it is not in the classical regime. It only shows that one hypothesis cannot be dropped.

## Check it
The case distinctions are done by hand in the paper. The polynomial identities behind them are checked in exact arithmetic by two programs that share no code. Python 3; `pip install numpy python-flint`.
```sh
cd programs
python3 check_equations.py      # the equations, tested on published solutions
python3 check_p5.py A           # p = 5; second program: check_p5.py B
python3 identities_d4.py A      # p = 4; second program: identities_d4.py B
```
`programs/README.txt` lists all commands and the last line each one must print. Each runs in a few seconds.

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proofs, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
