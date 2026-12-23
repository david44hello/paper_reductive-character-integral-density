# Coccia–Litt's (2025) Conjecture Is True for Closed Curves Across All Nine Symmetry Families

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/FOGIQ.AOHSQ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25563858  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25313968  
**Hexagon:** https://hexagonmath.org/2612.03229  

## Summary

We prove Coccia and Litt's potential integral density conjecture for every smooth projective curve `X` of genus `g ≥ 1` and every connected reductive Chevalley group scheme `G/Z`, across all nine Killing–Cartan types and all components. Representations `π₁(X) -> G(O_L)` over one explicit genus-independent number field `L`, whose degree is bounded solely in terms of the root system of `G` (a fixed octic field for every simply connected group), are Zariski-dense in every complex component and dense in a nonempty open subset of every compact component. The same method covers punctured curves of genus `g ≥ 3` and balanced genus `2` with quasi-unipotent or compact-realizable semisimple boundary data, a separate algebraic descent settles all complex abelian varieties, and an explicit `SU(3)` example refutes an auxiliary lemma of Pickrell and Xia.

## Repository Contents

- `paper/reductive_character_integral_density_v2.pdf` — Frozen `v2` manuscript PDF (30 pages).
- `paper/reductive_character_integral_density_v2.tex` — Standalone public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1.08`](https://github.com/david44hello/paper_reductive-character-integral-density/tree/v1.08/lean), Apache License 2.0).
- Earlier release: tag [`v1.08`](https://github.com/david44hello/paper_reductive-character-integral-density/tree/v1.08).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_reductive-character-integral-density/tree/v1.08/lean (checked with `lake comparator` using `nanoda` 0.4.32). 25 of 27 checked statements are proved unconditionally (the arithmetic degree and totient bounds in Theorem 1.1 and Proposition 7.2, the octic field-degree computation of Sections 1.1 and 3.2 and Proposition 7.2, the lattice index in display 10, Euclidean and Zariski density of powers of an infinite-order element in Proposition 3.2 part 1, the matrix identities of Proposition 3.2 part 3, the Cartan, Coxeter-matrix, determinant, inverse, and crystallographic root-system identities of Lemma 3.3, the seed-denominator, type-A matrix-commutator, and fixed-vector steps of Proposition 3.4, and the classical and exceptional Cartan determinants in Proposition 7.2), and 2 (the general-group commutator identity of Proposition 3.4 part 2 and the injectivity step of Lemma 6.3) are proved from the Tits-lift conjugation action of Section 3.1 cited from Conrad, 2014 for the first and, for the second, the unformalized fixed-space properties at the exhibited pair established in Lemma 4.3 and Section 6.3, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 1.1–1.3, 3.5, 4.1, 5.1, and 6.4, Lemmas 2.1, 3.1, 4.3, 5.2, and 6.3 on a Zariski-open locus, Propositions 3.2, 4.4, and 6.1, Corollary 7.1, Remark 4.2, the unit-rank and field-degree formulas, and the character-variety, Chevalley-group, compact-Lie-group, and Goldman-flow arguments are not formalized as stated.

## How to Verify

```bash
cd lean
bash scripts/check.sh
```

For the comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:47:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
