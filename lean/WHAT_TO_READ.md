# What to read

This folder proves in Lean 4 the explicit algebraic and arithmetic steps of the paper's proofs: the Coxeter-element computation of Section 3.3 (Lemma 3.3 and the matrix and torus parts of Proposition 3.4), also for the Weyl group of every finite crystallographic root system over a field of characteristic zero in Lean's mathematical library (Mathlib), and the type A complex-matrix identity of Proposition 3.4(2) in `SL_{r+1}(ℂ)`, with the explicit lifts of Section 3.1; the index formula `|P^∨/Q^∨| = det(A)` of eq. (10) and the values of `det(A)` for all Cartan types; the rotation and diagonal matrices and the density statements of Proposition 3.2; the degree 8 of the field `E₁ = ℚ(√2, √(1+√2), i)`; the arithmetic of the degree bounds of Theorem 1.1 and Proposition 7.2; and the injectivity step of Lemma 6.3.

The paper's main results, Theorems 1.1, 1.2 and 1.3, are not formalized. They concern character varieties of reductive group schemes over `ℤ`, their GIT quotients and the compact real forms of these groups. Mathlib does not contain these objects. The Lean files contain no axioms of their own and take no cited result as given.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized claim, or the reason a claim is outside the formalization. The statements are in [RedChar/Paper/Statements.lean](RedChar/Paper/Statements.lean) and the shared definitions in [RedChar/Defs.lean](RedChar/Defs.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## The definitions

All coordinates are taken in the basis of simple coroots `α_1^∨, …, α_r^∨`. The Cartan matrix is an integer matrix `A` with `A i j = ⟨α_i, α_j^∨⟩`.

- `simpleRefl A k` is the simple reflection `s_{α_k}`: it subtracts row `k` of `A` from row `k` of the identity, so that `s_{α_k}(α_j^∨) = α_j^∨ − A_{kj} α_k^∨`.
- `coxeter A` is the Coxeter element `c_Cox = s_{α_1} s_{α_2} ⋯ s_{α_r}`, the product of the simple reflections in this order.
- `strictLower A` and `strictUpper A` are the parts `L` and `U` of `A = 2I + L + U`.
- `corootLatticeQ r` is `Q^∨ = ℤ^r` inside `ℚ^r`, and `coweightLatticeQ A` is `P^∨ = {v ∈ ℚ^r : A v ∈ ℤ^r}`.
- `torusExp h` is `exp(2πi h)` in `T(ℂ) = (ℂˣ)^r`, written in the same coordinates, and `torusAct W t` is the action on `T(ℂ)` of an integer matrix `W` acting on cocharacters: `(W • t)_i = ∏_j t_j^{W_{ij}}`.

For the group `SL_{r+1}` of type `A_r`, `typeACoroot` gives the simple coroots `α_j^∨ = e_j − e_{j+1}`, `typeATorus t` the diagonal matrix `∏_j α_j^∨(t_j)`, and `typeATits j` the lift `n_{α_j}(1)`: the identity outside rows and columns `j, j + 1`, where it is the block `[[0, 1], [−1, 0]]`.

The rows `sec3_3_coreflection` and `sec3_3_coxeter_action` show that for a crystallographic root pairing in Mathlib over a field of characteristic zero, with a base and an ordering of its simple roots, Mathlib's reflections act on coroot coordinates by exactly `simpleRefl A k` and `coxeter A`, where `A` is Mathlib's Cartan matrix of the base.

## What is taken as given

The library adds no axioms and assumes no cited theorem. Two rows require explicit group-action hypotheses, facts about groups that Mathlib does not have:

- Proposition 3.4(2) (`prop_3_4_2_commutator`) is proved for any group `G` with a homomorphism from `T(ℂ)` and an element `n` such that conjugation by `n` acts on `T(ℂ)` as `c_Cox`. In the paper this is the action of the lift `n_{c_Cox}` of the Coxeter element (Section 3.1). For `SL_{r+1}(ℂ)` this action is proved, so the commutator identity holds there with no hypothesis (`prop_3_4_2_typeA`, the type A complex-matrix identity); this row does not address membership in `Γ`.
- Lemma 6.3 (`lem_6_3_injective`) is proved for linear isometries `Ad_{B⁻¹}`, `Ad_C`, `Ad_{CA}` of a real inner product space and two subspaces `𝔱_A`, `𝔱_B` with `𝔱_A ∩ 𝔱_B = 0`, given the facts that the paper's proof uses for its pair `(A(ε), B)`: `Ad_C` and `Ad_{CA}` fix `𝔱_A` pointwise, every fixed vector of `Ad_{B⁻¹}` lies in `𝔱_B`, and every fixed vector of `Ad_{CA}` lies in `𝔱_A`.

## Proved

- Lemma 3.3: `c_Cox = −(I + U)⁻¹(I + L)` when the diagonal entries of `A` are 2; `I − c_Cox = (I + U)⁻¹ A`, `det(I − c_Cox) = det(A)` and, when `det(A) ≠ 0`, `(I − c_Cox)⁻¹ = A⁻¹(I + U)` with `det(A) (I − c_Cox)⁻¹ = adj(A)(I + U)` an integer matrix. The last three hold for every integer matrix `A`.
- For the Weyl group of every finite crystallographic root system in Mathlib over a field of characteristic zero: `det(I − c_Cox) = det(A) ≠ 0`, and `c_Cox` fixes no nonzero vector.
- Eq. (10): for every integer matrix `A` with `det(A) ≠ 0`, the index of `Q^∨` in `P^∨` is `|det(A)|`. The values of `det(A)` for Mathlib's Cartan matrices: `n + 1` for type `A` of rank `n`, 2 for types `B` and `C`, 4 for type `D` (rank at least 2), 1 for `G₂`, `F₄`, `E₈`, 2 for `E₇` and 3 for `E₆`.
- Proposition 3.4(1): for `v ∈ (1/N) P^∨`, the seed `h = (I − c_Cox)⁻¹ v` lies in `(1/(N d²)) Q^∨ ⊂ (1/(2M)) Q^∨` with `M = 2N d²`, and `exp(2πi h)` has order dividing `2M`. Proposition 3.4(2) as described above, and, as the type A complex-matrix identity with no hypothesis, in `SL_{r+1}(ℂ)` for every `r`: conjugation by `n_{c_Cox} = n_{α_1}(1) ⋯ n_{α_r}(1)` acts on the diagonal torus as `c_Cox`, and `[t_0, n_{c_Cox}] = exp(2πi v)`. Proposition 3.4(3), first part: `c_Cox` fixes no nonzero vector over any field of characteristic zero when `det(A) ≠ 0`.
- Proposition 3.2(3), the steps of its proof, over a field of characteristic different from two: for `w ≠ 0` and `i² = −1`, `a = (w + w⁻¹)/2` and `b = (w − w⁻¹)/(2i)` satisfy `a² + b² = 1`; `R(w)` and `D(w)` have determinant 1; `θ(g) = (gᵀ)⁻¹` fixes `R(w)` and inverts `D(w)`; an automorphism `σ` with `σ(i) = −i` and `σ(w) = w⁻¹` does the same; `a` and `b` have no denominators when `w ≡ w⁻¹ ≡ 1 (mod 2)`; and `a = cos ϑ`, `b = sin ϑ` when `w = e^{iϑ}`.
- Proposition 3.2(1), the density step: if a subgroup `U` of the unit circle contains a point of infinite order, then `U^s` is dense in `(S¹)^s`; and a polynomial in `s` variables that vanishes at all `s`-tuples of powers of a nonzero complex number of infinite order is zero.
- The field `E₁ = ℚ(√2, √(1+√2), i) ⊂ ℂ` has degree 8 over `ℚ`.
- The arithmetic of the degree bounds: `4 φ(2 M_G) ≤ 8 d_G²` for `M_G = 2 d_G²` (Theorem 1.1); `4 φ(4d²) ≤ 8d²` and `2 φ(4d²) ≤ 4d²`, and the values 8, 16, 48 and 64 at `d = 1, 2, 3, 4` (Proposition 7.2).
- Lemma 6.3: the injectivity of `Λ(Z_A, Z_B) = (Ad_{B⁻¹} − Ad_C)(Z_A) − (1 − Ad_{CA})(Z_B)` on `𝔱_A × 𝔱_B`, given the facts listed above.

## Not formalized

Theorems 1.1, 1.2 and 1.3, Lemma 2.1, Lemma 3.1, Theorem 3.5, Theorem 4.1, Lemma 4.3, Proposition 4.4, Theorem 5.1, Lemma 5.2, Proposition 6.1, Theorem 6.4 and Corollary 7.1, which need character varieties, reductive group schemes or compact Lie groups. In Proposition 3.2: the rank formula `rk U_1(E/F) = r_2(F)` and the existence of the unit in (1), part (2), and the density of `Γ` in `K` in (3). The second part of Proposition 3.4(3) (finiteness of a centralizer in `K`). Remark 4.2. The Zariski-open locus in Lemma 6.3 and the construction of its pair, which uses Lemma 4.3. The degree `[E:ℚ]` of eq. (16) and the exact degrees of Proposition 7.2: the Lean rows prove the arithmetic of these numbers, not the field degrees, except for `E₁`. The inclusion `t_0 ∈ Γ` in Proposition 3.4(1), which uses Proposition 3.2(2).

## Where Lean takes another route

The matrix identities of Lemma 3.3 and the algebraic steps of Proposition 3.4 are proved over integer matrices with the stated hypotheses: a diagonal of 2s or `det(A) ≠ 0` only where it is needed. The root-system results identify the action on coroots, compute the determinant and rule out nonzero fixed vectors over fields of characteristic zero. Lemma 6.3 is proved exactly at the given pair, without the limiting argument in `ε`: pairing the equation `Λ(Z_A, Z_B) = 0` with `Z_A` gives `‖Ad_{B⁻¹} Z_A − Z_A‖² = 0`, so `Z_A ∈ 𝔱_A ∩ 𝔱_B = 0`, and then `Ad_{CA}` fixes `Z_B`, so `Z_B = 0`. The paper states that `E₁` has degree 8; Lean proves it by Eisenstein's criterion at 2 for the minimal polynomial `X⁴ − 2X² − 1` of `√(1+√2)` after the substitution `X ↦ X + 1`, and then by complex conjugation, since the quartic field is real and so does not contain `i`. The density steps use Mathlib's criterion for dense cyclic subgroups of the circle and its identity theorem for polynomials vanishing on a product of infinite sets.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the theorems of `RedChar/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. [comparator/README.md](../comparator/README.md) gives the commands.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md).
- `#print axioms` for each of the 27 theorems: only `propext`, `Classical.choice` and `Quot.sound`, as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats nine of them.
- The Lean kernel replayed the 12 modules containing declarations. The root module contains imports only.
- The export of the whole library (34,734 declaration records including dependencies) was checked by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche` and `con-ron` (verified mode), NanoDa as bundled with the comparator, and NanoDa 0.4.32. All seven passed. `lean4lean` and NanoDa count quotient and inductive declarations differently, so their record counts differ.
- `lake comparator` on the 27 theorems: four runs, standard and `--paranoid`, once with the NanoDa bundled with the comparator and once with NanoDa 0.4.32. All four passed.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
