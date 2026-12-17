# Lean proofs: Coxeter elements, Cartan determinants and field degrees for integral points in reductive character varieties

After posting, the paper's link will be on the [front page of this repository](https://github.com/david44hello/paper_reductive-character-integral-density).

This folder proves in Lean 4 the explicit algebraic and arithmetic steps of the paper's proofs: the Coxeter-element computation of Lemma 3.3 and the matrix and torus parts of Proposition 3.4, also for the Weyl group of every finite crystallographic root system over a field of characteristic zero in Lean's mathematical library (Mathlib) and, as a type A complex-matrix identity, Proposition 3.4(2) in `SL_{r+1}(ℂ)`; the index formula of eq. (10) and the Cartan determinants of all types; the rotation and diagonal matrices of Proposition 3.2(3) and the density step of Proposition 3.2(1) given a point of infinite order; the degree 8 of `ℚ(√2, √(1+√2), i)`; the arithmetic of the degree bounds of Theorem 1.1 and Proposition 7.2; and the injectivity step of Lemma 6.3. Two rows take group-action facts as explicit hypotheses: the conjugation action of the Coxeter lift on the torus (general Proposition 3.4(2)) and the fixed-space conditions of Lemma 6.3. The main Theorems 1.1–1.3 are not formalized: Mathlib has no character varieties or reductive group schemes. The Lean files contain no axioms of their own.

What is proved, what is taken as given, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 27 distinct declarations across 27 mapped rows (21 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
