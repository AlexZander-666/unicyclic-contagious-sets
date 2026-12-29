# Extremal contagious sets in unicyclic graphs with degree-proportional thresholds

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology.

[Article](paper/main.pdf) · [TeX source](paper/main.tex) · [Formal statement](lean/Specification.lean) · [Proof](lean/Extremal.lean)

Take a connected simple graph with exactly one cycle on n ≥ 3 vertices. For 0 < ρ ≤ 1, a vertex of degree d becomes permanently active when at least ⌈ρd⌉ of its neighbors were active in the preceding round. Minimize the number of initial active vertices, then maximize this minimum over graphs of the given order.

The answer exceeds the maximum over trees by one exactly for odd n with ρ > 1/2, and for n equal to 9 or 12 with 1/3 < ρ ≤ 1/2. In every other case the maxima agree. The tree formula and the single-edge comparison are due to [Choi and McDevitt](https://arxiv.org/abs/2610.35745v1). The article gives explicit sharp examples and a self-contained proof of the extremal values.

## Checking the proof

Use Lean 4.33.1, the pinned Mathlib revision in the Lake manifest, Python 3 and Git. In a fresh checkout with the indicated Lean toolchain, fetch the locked dependencies and their Mathlib cache, then run the verification script.

```sh
cd lean
lake exe cache get
lake env python3 -IB verify.py
```

The script expects the project's own build directory to be empty of compiled modules. It checks dependency revisions, builds project modules sequentially, checks the canonical type, prints the types and axiom reports and runs the kernel checker separately on each module. The reports appear in `lean/verification/`. With the resulting build, the entry point can also be checked directly.

```sh
printf 'import Extremal\nexample : P268.Claim := P268.extremal\n#print axioms P268.extremal\n' | lake env lean -j1 --stdin
```

The [verification map](MAP.md) explains the two formulations and the scope of the proof. To typeset the article run pdfLaTeX three times on main.tex in the paper directory.

## Attribution

Bowen Zuo provided the ideas, decisions and methods and coordinated the research. Xiaojuan Luo oversaw the research direction. AI assisted with code and manuscript preparation. The code in `lean/` is licensed under [Apache 2.0](LICENSE). The authors retain copyright in the [article and TeX source](paper/RIGHTS.md).
