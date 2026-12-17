-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RedChar.Defs
public import RedChar.Proofs.TypeA
public import RedChar.Proofs.Roots
public import RedChar.Proofs.Octic
public import RedChar.Proofs.Types
public import RedChar.Proofs.Totient
public import RedChar.Proofs.SL2
public import RedChar.Proofs.Mixed
public import RedChar.Proofs.Index
public import RedChar.Proofs.Density
public import RedChar.Proofs.Cartan
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Data.Nat.Totient

/-!
# Statements

One theorem per formalized claim of the paper *Coccia–Litt's (2025) Conjecture Is True for Closed
Curves Across All Nine Symmetry Families*. Each docstring names the result of the paper.

Formalized: the Coxeter-element engine of Section 3.3 (Lemma 3.3 and Proposition 3.4(1), (2) and
the first part of (3)) for an arbitrary integer matrix `A` and for the Weyl group of every finite
crystallographic root system in Mathlib, the index formula `|P^∨/Q^∨| = |det A|`
of eq. (10), the determinants of the Cartan matrices used in Proposition 7.2, the `SL₂` rotation and
diagonal matrices of Proposition 3.2(3), the density statements of Proposition 3.2(1), the degree of
`E₁ = ℚ(√2, √(1+√2), i)`, the arithmetic of the degree bounds of Theorem 1.1 and Proposition 7.2,
and the injectivity step of Lemma 6.3 at its exhibited pair.

Not formalized: Theorems 1.1–1.3 and the other results on reductive group schemes, character
varieties, GIT quotients and compact Lie groups.
-/

@[expose] public section

noncomputable section

open Matrix

namespace RedChar

variable {r : ℕ}

/-! ## Section 3.3: the Coxeter element on the coroot lattice (Lemma 3.3, Proposition 3.4) -/

/-- Proof of Lemma 3.3: `s_{α_k}(α_j^∨) = α_j^∨ - A_{kj} α_k^∨`. -/
theorem sec3_3_simpleRefl_coroot (A : Matrix (Fin r) (Fin r) ℤ) (k j : Fin r) :
    simpleRefl A k *ᵥ Pi.single j 1 = Pi.single j 1 - A k j • Pi.single k 1 :=
  sec3_3_simpleRefl_coroot_proof A k j

/-- Lemma 3.3: if `A = 2I + L + U` (diagonal entries `2`), the matrix of `c_Cox` on `Q^∨` is
`-(I + U)⁻¹ (I + L)`. -/
theorem lem_3_3_coxeter_matrix (A : Matrix (Fin r) (Fin r) ℤ) (hA : ∀ i, A i i = 2) :
    coxeter A = -((1 + strictUpper A)⁻¹ * (1 + strictLower A)) :=
  lem_3_3_coxeter_matrix_proof A hA

/-- Lemma 3.3: `I - c_Cox = (I + U)⁻¹ A`. (This holds for every integer matrix `A`.) -/
theorem lem_3_3_cartan_factor (A : Matrix (Fin r) (Fin r) ℤ) :
    1 - coxeter A = (1 + strictUpper A)⁻¹ * A :=
  lem_3_3_cartan_factor_proof A

/-- Lemma 3.3: `det(I - c_Cox |_{Q^∨}) = det(A)`. -/
theorem lem_3_3_det (A : Matrix (Fin r) (Fin r) ℤ) : (1 - coxeter A).det = A.det :=
  lem_3_3_det_proof A

/-- Lemma 3.3: if `d = det(A) ≠ 0`, then `I - c_Cox` is invertible over `ℚ`,
`(I - c_Cox)⁻¹ = A⁻¹ (I + U)`, and `d (I - c_Cox)⁻¹ = adj(A) (I + U)` has integer entries, so
`(I - c_Cox)⁻¹ ∈ (1/d) M_r(ℤ)`. -/
theorem lem_3_3_inverse (A : Matrix (Fin r) (Fin r) ℤ) (hd : A.det ≠ 0) :
    IsUnit (ratMat (1 - coxeter A)) ∧
    (ratMat (1 - coxeter A))⁻¹ = (ratMat A)⁻¹ * ratMat (1 + strictUpper A) ∧
    (A.det : ℚ) • (ratMat (1 - coxeter A))⁻¹ = ratMat (A.adjugate * (1 + strictUpper A)) :=
  lem_3_3_inverse_proof A hd

/-- Eq. (10): `|P^∨ / Q^∨| = det(A)`; for any integer matrix with `det(A) ≠ 0`, the index of
`Q^∨ = ℤ^r` in `P^∨ = {v ∈ ℚ^r : A v ∈ ℤ^r}` is `|det(A)|`. -/
theorem eq_10_index (A : Matrix (Fin r) (Fin r) ℤ) (hd : A.det ≠ 0) :
    (corootLatticeQ r).relIndex (coweightLatticeQ A) = A.det.natAbs :=
  eq_10_index_proof A hd

/-- Proposition 3.4(1): for `v ∈ (1/N) P^∨`, the seed `h = (I - c_Cox)⁻¹ v` lies in
`(1/(N d²)) Q^∨ ⊂ (1/(2M)) Q^∨` with `M = 2 N d²` (eq. (15)), and so `t_0 = exp(2πi h)` has order
dividing `2M` (`t_0 ∈ T(μ_{2M})`). -/
theorem prop_3_4_1_seed (A : Matrix (Fin r) (Fin r) ℤ) (hd : A.det ≠ 0) (N : ℕ)
    (v : Fin r → ℚ) (hv : (N : ℚ) • v ∈ coweightLatticeQ A) :
    ((N * A.det ^ 2 : ℤ) : ℚ) • ((ratMat (1 - coxeter A))⁻¹ *ᵥ v) ∈ corootLatticeQ r ∧
    ((2 * (2 * N * A.det ^ 2) : ℤ) : ℚ) • ((ratMat (1 - coxeter A))⁻¹ *ᵥ v) ∈
      corootLatticeQ r ∧
    ∀ j, torusExp ((ratMat (1 - coxeter A))⁻¹ *ᵥ v) j ^ (2 * (2 * N * A.det ^ 2) : ℤ) = 1 :=
  prop_3_4_1_seed_proof A hd N v hv

/-- Proposition 3.4(2): if conjugation by `n` acts on the torus `T(ℂ)` as `c_Cox` (as conjugation
by the Tits lift `n_{c_Cox}` does, §3.1), then `t_0 = exp(2πi (I - c_Cox)⁻¹ v)` satisfies
`[t_0, n] = t_0 n t_0⁻¹ n⁻¹ = exp(2πi v) = c_tot`. -/
theorem prop_3_4_2_commutator (A : Matrix (Fin r) (Fin r) ℤ) (hd : A.det ≠ 0)
    {G : Type*} [Group G] (ι : (Fin r → ℂˣ) →* G) (n : G)
    (hn : ∀ t, n * ι t * n⁻¹ = ι (torusAct (coxeter A) t)) (v : Fin r → ℚ) :
    ι (torusExp ((ratMat (1 - coxeter A))⁻¹ *ᵥ v)) * n *
        (ι (torusExp ((ratMat (1 - coxeter A))⁻¹ *ᵥ v)))⁻¹ * n⁻¹ = ι (torusExp v) :=
  prop_3_4_2_commutator_proof A hd ι n hn v

/-- Proposition 3.4(2) for `SL_{r+1}` (type `A_r`), with no hypothesis: the diagonal torus
`ι(t) = ∏_j α_j^∨(t_j)` and the lifts `n_{α_j}(1)` of §3.1 exist in `SL_{r+1}(ℂ)`; conjugation by
`n_{c_Cox} = n_{α_1}(1) ⋯ n_{α_r}(1)` acts on the torus as `c_Cox`, and
`[t_0, n_{c_Cox}] = exp(2πi v)` for `t_0 = exp(2πi (I - c_Cox)⁻¹ v)` and every `v ∈ ℚ^r`. -/
theorem prop_3_4_2_typeA (r : ℕ) :
    ∃ (ι : (Fin r → ℂˣ) →* SpecialLinearGroup (Fin (r + 1)) ℂ)
      (lift : Fin r → SpecialLinearGroup (Fin (r + 1)) ℂ),
      Function.Injective ι ∧
      (∀ t, (ι t : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) = typeATorus t) ∧
      (∀ j, (lift j : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) = typeATits j) ∧
      let n := ((List.finRange r).map lift).prod
      (∀ t, n * ι t * n⁻¹ = ι (torusAct (coxeter (CartanMatrix.A r)) t)) ∧
      ∀ v : Fin r → ℚ,
        let h := (ratMat (1 - coxeter (CartanMatrix.A r)))⁻¹ *ᵥ v
        ι (torusExp h) * n * (ι (torusExp h))⁻¹ * n⁻¹ = ι (torusExp v) :=
  prop_3_4_2_typeA_proof r

/-- Proposition 3.4(3), first part: `𝔱^{c_Cox} = 0`. Over any field of characteristic zero,
`c_Cox` fixes no nonzero vector when `det(A) ≠ 0`. -/
theorem prop_3_4_3_no_fixed (A : Matrix (Fin r) (Fin r) ℤ) (hd : A.det ≠ 0)
    {k : Type*} [Field k] [CharZero k] (x : Fin r → k)
    (hx : (coxeter A).map (Int.cast : ℤ → k) *ᵥ x = x) : x = 0 :=
  prop_3_4_3_no_fixed_proof A hd x hx

/-! ## Section 3.3 for the Weyl group of a root system in Mathlib

`P` is a crystallographic root pairing over a field `R` of characteristic zero, `b` a base, and
`e : Fin r ≃ b.support` an ordering `α_1, …, α_r` of the simple roots. Mathlib's Cartan matrix of
`b` has entries `⟨α_i, α_j^∨⟩`, as in the paper. -/

/-- Proof of Lemma 3.3: the simple reflection `s_{α_k}` of the Weyl group acts on
`∑_j v_j α_j^∨` by the matrix `simpleRefl A k` in the coordinates of the simple coroots. -/
theorem sec3_3_coreflection {ι R M N : Type*} [Field R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base) (e : Fin r ≃ b.support)
    (k : Fin r) (v : Fin r → R) :
    P.coreflection (e k) (∑ j, v j • P.coroot (e j)) =
      ∑ j, (((simpleRefl (b.cartanMatrix.submatrix e e) k).map (Int.cast : ℤ → R)) *ᵥ v) j •
        P.coroot (e j) :=
  sec3_3_coreflection_proof P b e k v

/-- §3.3: the Coxeter element `c_Cox = s_{α_1} s_{α_2} ⋯ s_{α_r}` of the Weyl group acts on
`∑_j v_j α_j^∨` by the matrix `coxeter A`. -/
theorem sec3_3_coxeter_action {ι R M N : Type*} [Field R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base) (e : Fin r ≃ b.support)
    (v : Fin r → R) :
    ((List.finRange r).map (fun k => P.coreflection (e k))).prod
        (∑ j, v j • P.coroot (e j)) =
      ∑ j, (((coxeter (b.cartanMatrix.submatrix e e)).map (Int.cast : ℤ → R)) *ᵥ v) j •
        P.coroot (e j) :=
  sec3_3_coxeter_action_proof P b e v

/-- Lemma 3.3 and eq. (10) for every finite crystallographic root system:
`det(I - c_Cox) = det(A) = d ≠ 0`. -/
theorem lem_3_3_root_system_det {ι R M N : Type*} [Field R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Finite ι] (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsRootSystem]
    (b : P.Base) (e : Fin r ≃ b.support) :
    (1 - coxeter (b.cartanMatrix.submatrix e e)).det = (b.cartanMatrix.submatrix e e).det ∧
    (b.cartanMatrix.submatrix e e).det ≠ 0 :=
  lem_3_3_root_system_det_proof P b e

/-- Proposition 3.4(3), first part, for every finite crystallographic root system: the Coxeter
element `c_Cox = s_{α_1} ⋯ s_{α_r}` of the Weyl group fixes no nonzero vector (`𝔱^{c_Cox} = 0`). -/
theorem prop_3_4_3_root_system {ι R M N : Type*} [Field R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Finite ι] (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsRootSystem]
    (b : P.Base) (e : Fin r ≃ b.support) (x : N)
    (hx : ((List.finRange r).map (fun k => P.coreflection (e k))).prod x = x) : x = 0 :=
  prop_3_4_3_root_system_proof P b e x hx

/-! ## Eq. (10) and Proposition 7.2: `d = det(A)` for the Cartan types -/

/-- Proposition 7.2 with eq. (10): `d = det(A)` is `1` for `G₂`, `F₄`, `E₈`, `2` for `E₇` and
`3` for `E₆`. -/
theorem prop_7_2_det_exceptional :
    CartanMatrix.G₂.det = 1 ∧ CartanMatrix.F₄.det = 1 ∧ (CartanMatrix.E 8).det = 1 ∧
    (CartanMatrix.E 7).det = 2 ∧ (CartanMatrix.E 6).det = 3 :=
  prop_7_2_det_exceptional_proof

/-- Proposition 7.2 with eq. (10): `d = det(A)` is `n + 1` for the rank-`n` matrix of type `A`,
`2` for types `B` and `C` (rank `n ≥ 1`), and `4` for type `D` (rank `n ≥ 2`). -/
theorem prop_7_2_det_classical (n : ℕ) :
    (CartanMatrix.A n).det = n + 1 ∧
    (1 ≤ n → (CartanMatrix.B n).det = 2) ∧ (1 ≤ n → (CartanMatrix.C n).det = 2) ∧
    (2 ≤ n → (CartanMatrix.D n).det = 4) :=
  prop_7_2_det_classical_proof n

/-! ## Section 3.2: rotation and diagonal matrices from a norm-one unit (Proposition 3.2) -/

/-- Proposition 3.2(3), eq. (19): for `w ≠ 0` and `i² = -1`, the elements `a = (w + w⁻¹)/2` and
`b = (w - w⁻¹)/(2i)` satisfy `a² + b² = 1`; `R(w) = [[a, b], [-b, a]]` and `D(w) = diag(w, w⁻¹)`
have determinant `1`, and `θ_{SL₂}(g) = (gᵀ)⁻¹` gives `θ(R(w)) = R(w)` and `θ(D(w)) = D(w)⁻¹`. -/
theorem prop_3_2_3_rotation {K : Type*} [Field K] (i w : K) (hi : i ^ 2 = -1)
    (h2 : (2 : K) ≠ 0) (hw : w ≠ 0) :
    ((w + w⁻¹) / 2) ^ 2 + ((w - w⁻¹) / (2 * i)) ^ 2 = 1 ∧
    (!![(w + w⁻¹) / 2, (w - w⁻¹) / (2 * i); -((w - w⁻¹) / (2 * i)), (w + w⁻¹) / 2]).det = 1 ∧
    (!![w, 0; 0, w⁻¹]).det = 1 ∧
    (!![(w + w⁻¹) / 2, (w - w⁻¹) / (2 * i); -((w - w⁻¹) / (2 * i)), (w + w⁻¹) / 2]).transpose⁻¹ =
      !![(w + w⁻¹) / 2, (w - w⁻¹) / (2 * i); -((w - w⁻¹) / (2 * i)), (w + w⁻¹) / 2] ∧
    (!![w, 0; 0, w⁻¹]).transpose⁻¹ = (!![w, 0; 0, w⁻¹])⁻¹ :=
  prop_3_2_3_rotation_proof i w hi h2 hw

/-- Proposition 3.2(3): if `σ` is a ring endomorphism with `σ(i) = -i` and `σ(w) = w⁻¹` (a
norm-one unit), then `σ(a) = a`, `σ(b) = b`, `σ(R(w)) = R(w)` and `σ(D(w)) = D(w)⁻¹`. -/
theorem prop_3_2_3_sigma {K : Type*} [Field K] (σ : K →+* K) (i w : K) (hi : i ^ 2 = -1)
    (h2 : (2 : K) ≠ 0) (hw : w ≠ 0) (hσi : σ i = -i) (hσw : σ w = w⁻¹) :
    σ ((w + w⁻¹) / 2) = (w + w⁻¹) / 2 ∧ σ ((w - w⁻¹) / (2 * i)) = (w - w⁻¹) / (2 * i) ∧
    (!![(w + w⁻¹) / 2, (w - w⁻¹) / (2 * i); -((w - w⁻¹) / (2 * i)), (w + w⁻¹) / 2]).map σ =
      !![(w + w⁻¹) / 2, (w - w⁻¹) / (2 * i); -((w - w⁻¹) / (2 * i)), (w + w⁻¹) / 2] ∧
    (!![w, 0; 0, w⁻¹]).map σ = (!![w, 0; 0, w⁻¹])⁻¹ :=
  prop_3_2_3_sigma_proof σ i w hi h2 hw hσi hσw

/-- Proposition 3.2(3): if `i ∈ 𝒪` and `w ≡ w⁻¹ ≡ 1 (mod 2𝒪)`, then `a` and `b` lie in `𝒪`
(no denominators). -/
theorem prop_3_2_3_integral {K : Type*} [Field K] (O : Subring K) (i w x y : K)
    (hi : i ^ 2 = -1) (h2 : (2 : K) ≠ 0) (hiO : i ∈ O) (hx : x ∈ O) (hy : y ∈ O)
    (hwx : w = 1 + 2 * x) (hwy : w⁻¹ = 1 + 2 * y) :
    (w + w⁻¹) / 2 ∈ O ∧ (w - w⁻¹) / (2 * i) ∈ O :=
  prop_3_2_3_integral_proof O i w x y hi h2 hiO hx hy hwx hwy

/-- Proposition 3.2(3): if `ι(w) = e^{iϑ}`, then `ι(a) = cos ϑ` and `ι(b) = sin ϑ`. -/
theorem prop_3_2_3_cos_sin (ϑ : ℝ) :
    (Complex.exp (ϑ * Complex.I) + (Complex.exp (ϑ * Complex.I))⁻¹) / 2 = (Real.cos ϑ : ℂ) ∧
    (Complex.exp (ϑ * Complex.I) - (Complex.exp (ϑ * Complex.I))⁻¹) / (2 * Complex.I) =
      (Real.sin ϑ : ℂ) :=
  prop_3_2_3_cos_sin_proof ϑ

/-- Proposition 3.2(1): if a subgroup `U ⊂ S¹` contains a point of infinite order, then `U^s` is
Euclidean-dense in `(S¹)^s`. -/
theorem prop_3_2_1_dense (U : Subgroup Circle) (z : Circle) (hzU : z ∈ U)
    (hz : ¬ IsOfFinOrder z) (s : ℕ) :
    Dense {f : Fin s → Circle | ∀ k, f k ∈ U} :=
  prop_3_2_1_dense_proof U z hzU hz s

/-- Proposition 3.2(1): for `z ∈ ℂˣ` of infinite order, the `s`-tuples of powers of `z` are
Zariski-dense in `(ℂˣ)^s`: a polynomial vanishing on all of them is zero. -/
theorem prop_3_2_1_zariski (z : ℂ) (hz0 : z ≠ 0) (hz : ∀ n : ℕ, 0 < n → z ^ n ≠ 1) (s : ℕ)
    (p : MvPolynomial (Fin s) ℂ)
    (hp : ∀ m : Fin s → ℕ, MvPolynomial.eval (fun k => z ^ m k) p = 0) : p = 0 :=
  prop_3_2_1_zariski_proof z hz0 hz s p hp

/-- §3.2 and Proposition 7.2: the field `E₁ = ℚ(√2, √(1+√2), i) ⊂ ℂ` has degree `8`. -/
theorem sec3_2_E1_degree :
    Module.finrank ℚ (IntermediateField.adjoin ℚ
      ({((Real.sqrt 2 : ℝ) : ℂ), ((Real.sqrt (1 + Real.sqrt 2) : ℝ) : ℂ), Complex.I} : Set ℂ)) =
      8 :=
  sec3_2_E1_degree_proof

/-! ## Theorem 1.1 and Proposition 7.2: arithmetic of the degree bounds -/

/-- Theorem 1.1: `4 φ(2 M_G) ≤ 8 d_G²` for `M_G = 2 d_G²`. -/
theorem thm_1_1_degree_bound (d : ℕ) : 4 * Nat.totient (2 * (2 * d ^ 2)) ≤ 8 * d ^ 2 :=
  thm_1_1_degree_bound_proof d

/-- Proposition 7.2, eq. (71): `4 φ(4 d²) ≤ 8 d²` and `2 φ(4 d²) ≤ 4 d²`. -/
theorem prop_7_2_bounds (d : ℕ) :
    4 * Nat.totient (4 * d ^ 2) ≤ 8 * d ^ 2 ∧ 2 * Nat.totient (4 * d ^ 2) ≤ 4 * d ^ 2 :=
  prop_7_2_bounds_proof d

/-- Proposition 7.2: the degrees `8, 16, 48, 64` at `d_G = 1, 2, 3, 4`
(`4 φ(4)`, `2 φ(16)`, `4 φ(36)`, `2 φ(64)`). -/
theorem prop_7_2_values :
    4 * Nat.totient (4 * 1 ^ 2) = 8 ∧ 2 * Nat.totient (4 * 2 ^ 2) = 16 ∧
    4 * Nat.totient (4 * 3 ^ 2) = 48 ∧ 2 * Nat.totient (4 * 4 ^ 2) = 64 :=
  prop_7_2_values_proof

/-! ## Section 6.2: the injectivity step of Lemma 6.3 -/

/-- Lemma 6.3, injectivity at the exhibited pair: let `Ad_{B⁻¹}`, `Ad_C`, `Ad_{CA}` be linear
isometries of a real inner product space `𝔨`, and `𝔱_A, 𝔱_B ⊂ 𝔨` subspaces with
`𝔱_A ∩ 𝔱_B = 0`, such that `Ad_C` and `Ad_{CA}` fix `𝔱_A` pointwise, every fixed vector of
`Ad_{B⁻¹}` lies in `𝔱_B` and every fixed vector of `Ad_{CA}` lies in `𝔱_A`. Then
`Λ(Z_A, Z_B) = (Ad_{B⁻¹} - Ad_C)(Z_A) - (1 - Ad_{CA})(Z_B)` is injective on `𝔱_A × 𝔱_B`. -/
theorem lem_6_3_injective {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (AdBinv AdC AdCA : V →ₗᵢ[ℝ] V) (tA tB : Submodule ℝ V) (hAB : tA ⊓ tB = ⊥)
    (hC : ∀ z ∈ tA, AdC z = z) (hCA : ∀ z ∈ tA, AdCA z = z)
    (hBfix : ∀ z, AdBinv z = z → z ∈ tB) (hCAfix : ∀ z, AdCA z = z → z ∈ tA)
    (ZA ZB : V) (hZA : ZA ∈ tA) (hZB : ZB ∈ tB)
    (hΛ : (AdBinv ZA - AdC ZA) - (ZB - AdCA ZB) = 0) : ZA = 0 ∧ ZB = 0 :=
  lem_6_3_injective_proof AdBinv AdC AdCA tA tB hAB hC hCA hBfix hCAfix ZA ZB hZA hZB hΛ

end RedChar
