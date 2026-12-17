# Coccia–Litt's (2025) Conjecture Is True for Closed Curves Across All Nine Symmetry Families

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1.08` (December 16, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25313968](https://doi.org/10.5281/zenodo.25313968)  
**Hexagon:** [hexagon:2612.03229](https://hexagonmath.org/2612.03229)

This repository contains the frozen manuscript (`v1.08`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Coccia–Litt's (2025) Conjecture Is True for Closed Curves Across All Nine Symmetry Families*.

## Summary

We prove Coccia and Litt's potential integral density conjecture for every smooth projective curve `X` of genus `g ≥ 1` and every connected reductive Chevalley group scheme `G/Z`, across all nine Killing–Cartan types and all components. Representations `π₁(X) -> G(O_L)` over one explicit genus-independent number field `L`, whose degree is bounded solely in terms of the root system of `G` (a fixed octic field for every simply connected group), are Zariski-dense in every complex component and dense in a nonempty open subset of every compact component. The same method covers punctured curves of genus `g ≥ 3` and balanced genus `2` with quasi-unipotent or compact-realizable semisimple boundary data, a separate algebraic descent settles all complex abelian varieties, and an explicit `SU(3)` example refutes an auxiliary lemma of Pickrell and Xia.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/reductive_character_integral_density_v1.08.pdf` | Frozen `v1.08` manuscript PDF (30 pages) |
| `paper/reductive_character_integral_density.tex` | Public LaTeX source for `v1.08` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`RedChar`, `25` unconditional `PROVED` + `2` conditional `PROVED GIVEN` = `27` mapped declarations, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file and configuration (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Elementary proof steps (`lean/` & `comparator/` — `25` unconditional `PROVED` + `2` conditional `PROVED GIVEN`, `0` custom axioms):** Covers Lemma 3.3, the lattice index in eq. (10), the Cartan determinants, the seed denominator, torsion and fixed-vector calculations in Proposition 3.4, the matrix identities and density of powers given a point of infinite order in Proposition 3.2, the octic degree, and the totient bounds; checked with `lake comparator` using `nanoda 0.4.32`.
- **Conditional steps & scope boundary:** Theorems 1.1–1.3 themselves remain outside the formalization. The commutator calculation assumes the lift's action on the torus (proved explicitly for complex special linear groups; membership in the arithmetic subgroup lies outside the formalization), and the injectivity step of Lemma 6.3 assumes the fixed-space conditions at the exhibited pair.
- **Equation-number note for `v1.08`:** Equation `(71)` in [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) corresponds to equation `(43)` in frozen `v1.08`; all other cited numbers (Theorems 1.1–1.3, Proposition 3.2, Lemma 3.3, eq. (10), Proposition 3.4, Lemma 6.3, and Proposition 7.2) are identical.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/AUDIT.md`](lean/AUDIT.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

```bash
cd lean
bash scripts/check.sh
```

For the comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
