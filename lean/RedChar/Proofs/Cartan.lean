-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RedChar.Defs
public import Mathlib.LinearAlgebra.Matrix.Block

/-! Integral factorization of the ordered Coxeter product in the simple coroot basis. -/

public section
open Matrix
noncomputable section
namespace RedChar

variable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)

private def prefixProd (k : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  (((List.finRange r).take k).map (simpleRefl A)).prod

private theorem prefix_step (k : ℕ) (hk : k < r) :
    prefixProd A (k + 1) = prefixProd A k * simpleRefl A ⟨k, hk⟩ := by
  have h : k < (List.finRange r).length := by simpa using hk
  have he : (List.finRange r)[k]'h = ⟨k, hk⟩ := by simp
  simp only [prefixProd, List.take_succ_eq_append_getElem h, he, List.map_append,
    List.map_singleton, List.prod_append, List.prod_singleton]

private theorem det_upper : (1 + strictUpper A).det = 1 := by
  have ht : (1 + strictUpper A).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [strictUpper, one_apply, h.ne', h.not_gt]
  rw [det_of_isUpperTriangular ht]
  simp [strictUpper]

/-- Each successive reflection subtracts one more row of `A` from the upper factor.
The current column is a standard basis vector because all earlier rows have been cleared. -/
private theorem prefix_entry (k : ℕ) (hk : k ≤ r) (i j : Fin r) :
    ((1 + strictUpper A) * prefixProd A k) i j = (1 + strictUpper A) i j - if i.val < k then A i j else 0 := by
  induction k generalizing j with
  | zero => simp [prefixProd]
  | succ k ih =>
    have hkr : k < r := hk
    let a : Fin r := ⟨k, hkr⟩
    have col : ((1 + strictUpper A) * prefixProd A k) i a = (1 : Matrix (Fin r) (Fin r) ℤ) i a := by
      rw [ih hkr.le]
      change (1 + strictUpper A) i a - (if i < a then A i a else 0) = _
      simp [strictUpper]
    rw [prefix_step A k hkr, ← Matrix.mul_assoc, simpleRefl, mul_sub, Matrix.mul_one,
      Matrix.sub_apply, ih hkr.le, Matrix.mul_apply]
    simp only [of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [col, one_apply]
    by_cases heq : i = a
    · subst i
      simp [a]
    · have hne : i.val ≠ k := fun h => heq (Fin.ext h)
      have hiff : i.val < k + 1 ↔ i.val < k := by omega
      simp [heq, hiff]

private theorem factor : (1 + strictUpper A) * (1 - coxeter A) = A := by
  rw [mul_sub, Matrix.mul_one]
  ext i j
  have total : prefixProd A r = coxeter A := by
    unfold prefixProd coxeter
    rw [List.take_of_length_le (by simp)]
  rw [Matrix.sub_apply, ← total, prefix_entry A r le_rfl, ite_eq_left i.isLt, sub_sub_cancel]

private theorem cartan_factor :
    1 - coxeter A = (1 + strictUpper A)⁻¹ * A ∧ (1 - coxeter A).det = A.det := by
  have unit : IsUnit (1 + strictUpper A).det := by simp [det_upper]
  constructor
  · calc
      1 - coxeter A = (1 + strictUpper A)⁻¹ * ((1 + strictUpper A) * (1 - coxeter A)) :=
        (Matrix.nonsing_inv_mul_cancel_left _ _ unit).symm
      _ = _ := by rw [factor]
  · simpa [Matrix.det_mul, det_upper] using congrArg Matrix.det (factor A)

/-- With diagonal entries two, the ordered product is minus the inverse
upper factor times the lower factor. -/
private theorem lower_factor (hdiag : ∀ i, A i i = 2) :
    coxeter A = -((1 + strictUpper A)⁻¹ * (1 + strictLower A)) := by
  have hu : IsUnit (1 + strictUpper A).det := by simp [det_upper]
  have hl : (1 + strictLower A) = A - (1 + strictUpper A) := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [strictLower, strictUpper, one_apply, hij, hij.ne, hij.not_gt]
    · simp [strictLower, strictUpper, hdiag]
    · simp [strictLower, strictUpper, one_apply, hij, hij.ne', hij.not_gt]
  rw [hl, mul_sub, Matrix.nonsing_inv_mul _ hu, ← (cartan_factor A).1, sub_right_comm,
    sub_self, zero_sub, neg_neg]

private theorem rat_eq (M : Matrix (Fin r) (Fin r) ℤ) :
    ratMat M = (Int.castRingHom ℚ).mapMatrix M := rfl

private theorem lattice_mul {v : Fin r → ℚ} (hv : v ∈ corootLatticeQ r) : ratMat A *ᵥ v ∈ corootLatticeQ r := by
  obtain ⟨z, rfl⟩ := hv
  exact ⟨A *ᵥ z, funext ((Int.castRingHom ℚ).map_mulVec A z)⟩

private theorem det_rat : (ratMat A).det = (A.det : ℚ) :=
  ((Int.castRingHom ℚ).map_det A).symm

private theorem adj_rat :
    ratMat A.adjugate * ratMat A = (A.det : ℚ) • (1 : Matrix (Fin r) (Fin r) ℚ) := by
  rw [rat_eq, rat_eq, ← map_mul, Matrix.adjugate_mul]
  ext i j
  simp [Matrix.one_apply, Matrix.intCast_apply]

private theorem scaled_integral {v : Fin r → ℚ} (hv : ratMat A *ᵥ v ∈ corootLatticeQ r) :
    (A.det : ℚ) • v ∈ corootLatticeQ r := by
  have h := lattice_mul A.adjugate hv
  rwa [Matrix.mulVec_mulVec, adj_rat, Matrix.smul_mulVec, Matrix.one_mulVec] at h

/-- The seed is the unique rational solution of the torus difference equation. -/
private def seed (v : Fin r → ℚ) : Fin r → ℚ :=
  (ratMat (1 - coxeter A))⁻¹ *ᵥ v

private theorem seed_eq (hd : A.det ≠ 0) (v : Fin r → ℚ) :
    ratMat (1 - coxeter A) *ᵥ seed A v = v := by
  have hu : IsUnit (ratMat (1 - coxeter A)).det := by
    rw [det_rat, (cartan_factor A).2, isUnit_iff_ne_zero]
    exact_mod_cast hd
  rw [seed, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

/-- A coweight with denominator `N` gives a seed of coroot denominator dividing
`N * det(A)^2`. Apply the integral adjugates first to `A`, then to `1 - coxeter A`. -/
private theorem seed_denominator (hd : A.det ≠ 0) (N : ℕ) (v : Fin r → ℚ)
    (hv : (N : ℚ) • v ∈ coweightLatticeQ A) :
    ((N : ℚ) * (A.det : ℚ) ^ 2) • seed A v ∈ corootLatticeQ r := by
  change ratMat A *ᵥ ((N : ℚ) • v) ∈ corootLatticeQ r at hv
  have hs := scaled_integral A hv
  have hx : ratMat (1 - coxeter A) *ᵥ ((A.det : ℚ) • (N : ℚ) • seed A v) ∈ corootLatticeQ r := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, seed_eq A hd]
    exact hs
  have hy := scaled_integral _ hx
  rw [(cartan_factor A).2, smul_smul, smul_smul, ← sq, mul_comm] at hy
  exact hy

/-- Exponentiation on the torus intertwines the integral matrix action. -/
private theorem torusAct_exp (h : Fin r → ℚ) :
    torusAct A (torusExp h) = torusExp (ratMat A *ᵥ h) := by
  funext i
  apply Units.ext
  simp only [torusAct, torusExp, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    ← Complex.exp_int_mul, ← Complex.exp_sum, Matrix.mulVec, dotProduct, ratMat,
    Matrix.map_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem torusExp_sub (x y : Fin r → ℚ) :
    torusExp (x - y) = torusExp x * (torusExp y)⁻¹ := by
  funext i
  apply Units.ext
  rw [← div_eq_mul_inv, Pi.div_apply, Units.val_div_eq_div_val]
  simp [torusExp, mul_sub, Complex.exp_sub]

private theorem torusExp_torsion (x : Fin r → ℚ) (m : ℤ)
    (hx : (m : ℚ) • x ∈ corootLatticeQ r) (i : Fin r) : torusExp x i ^ m = 1 := by
  obtain ⟨z, hz⟩ := hx
  apply Units.ext
  have hi : (z i : ℚ) = m * x i := congrFun hz i
  simp only [Units.val_zpow_eq_zpow_val, Units.val_one, torusExp,
    Units.val_mk0, ← Complex.exp_int_mul]
  have he : (z i : ℂ) = m * (x i : ℂ) := by exact_mod_cast hi
  rw [mul_left_comm, ← he, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

theorem sec3_3_simpleRefl_coroot_proof (A : Matrix (Fin r) (Fin r) ℤ) (k j : Fin r) :
    simpleRefl A k *ᵥ Pi.single j 1 = Pi.single j 1 - A k j • Pi.single k 1 := by
  rw [Matrix.mulVec_single_one]
  funext i
  simp [Matrix.col_apply, simpleRefl, Matrix.one_apply, Pi.single_apply]

theorem lem_3_3_coxeter_matrix_proof (A : Matrix (Fin r) (Fin r) ℤ) (hA : ∀ i, A i i = 2) :
    coxeter A = -((1 + strictUpper A)⁻¹ * (1 + strictLower A)) := by
  exact lower_factor A hA

theorem lem_3_3_cartan_factor_proof (A : Matrix (Fin r) (Fin r) ℤ) :
    1 - coxeter A = (1 + strictUpper A)⁻¹ * A := by
  exact (cartan_factor A).1

theorem lem_3_3_det_proof (A : Matrix (Fin r) (Fin r) ℤ) : (1 - coxeter A).det = A.det := by
  exact (cartan_factor A).2

theorem lem_3_3_inverse_proof (A : Matrix (Fin r) (Fin r) ℤ) (hd : A.det ≠ 0) :
    IsUnit (ratMat (1 - coxeter A)) ∧
    (ratMat (1 - coxeter A))⁻¹ = (ratMat A)⁻¹ * ratMat (1 + strictUpper A) ∧
    (A.det : ℚ) • (ratMat (1 - coxeter A))⁻¹ = ratMat (A.adjugate * (1 + strictUpper A)) := by
  have hdiff : IsUnit (ratMat (1 - coxeter A)).det := by
    rw [det_rat, (cartan_factor A).2, isUnit_iff_ne_zero]
    exact_mod_cast hd
  have hu : IsUnit (ratMat A).det := by
    rw [det_rat, isUnit_iff_ne_zero]
    exact_mod_cast hd
  have hf : ratMat (1 + strictUpper A) * ratMat (1 - coxeter A) = ratMat A := by
    rw [rat_eq, rat_eq, ← map_mul, factor, rat_eq]
  have hi : (ratMat (1 - coxeter A))⁻¹ = (ratMat A)⁻¹ * ratMat (1 + strictUpper A) := by
    calc
      _ = ((ratMat A)⁻¹ * (ratMat (1 + strictUpper A) * ratMat (1 - coxeter A))) *
          (ratMat (1 - coxeter A))⁻¹ := by rw [hf, Matrix.nonsing_inv_mul _ hu, one_mul]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdiff, mul_one]
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hdiff, hi, ?_⟩
  have hc : (A.det : ℚ) • (ratMat A)⁻¹ = ratMat A.adjugate := by
    calc
      _ = (ratMat A.adjugate * ratMat A) * (ratMat A)⁻¹ :=
        by rw [adj_rat, smul_mul_assoc, one_mul]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]
  rw [hi, ← smul_mul_assoc, hc]
  simp only [rat_eq, map_mul]

theorem prop_3_4_1_seed_proof (A : Matrix (Fin r) (Fin r) ℤ) (hd : A.det ≠ 0) (N : ℕ)
    (v : Fin r → ℚ) (hv : (N : ℚ) • v ∈ coweightLatticeQ A) :
    ((N * A.det ^ 2 : ℤ) : ℚ) • ((ratMat (1 - coxeter A))⁻¹ *ᵥ v) ∈ corootLatticeQ r ∧
    ((2 * (2 * N * A.det ^ 2) : ℤ) : ℚ) • ((ratMat (1 - coxeter A))⁻¹ *ᵥ v) ∈
      corootLatticeQ r ∧
    ∀ j, torusExp ((ratMat (1 - coxeter A))⁻¹ *ᵥ v) j ^ (2 * (2 * N * A.det ^ 2) : ℤ) = 1 := by
  have h1 := seed_denominator A hd N v hv
  have h2 : ((2 * (2 * N * A.det ^ 2) : ℤ) : ℚ) • seed A v ∈ corootLatticeQ r := by
    have hm := (corootLatticeQ r).zsmul_mem h1 4
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul] at hm
    convert hm using 2
    push_cast
    ring
  exact ⟨by simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, seed] using h1,
    h2, torusExp_torsion _ _ h2⟩

theorem prop_3_4_2_commutator_proof (A : Matrix (Fin r) (Fin r) ℤ) (hd : A.det ≠ 0)
    {G : Type*} [Group G] (ι : (Fin r → ℂˣ) →* G) (n : G)
    (hn : ∀ t, n * ι t * n⁻¹ = ι (torusAct (coxeter A) t)) (v : Fin r → ℚ) :
    ι (torusExp ((ratMat (1 - coxeter A))⁻¹ *ᵥ v)) * n *
        (ι (torusExp ((ratMat (1 - coxeter A))⁻¹ *ᵥ v)))⁻¹ * n⁻¹ = ι (torusExp v) := by
  let h := (ratMat (1 - coxeter A))⁻¹ *ᵥ v
  have hx := seed_eq A hd v
  rw [rat_eq, map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec] at hx
  calc
    _ = ι (torusExp h) * (n * ι (torusExp h) * n⁻¹)⁻¹ := by simp [h, mul_assoc]
    _ = ι (torusExp h * (torusAct (coxeter A) (torusExp h))⁻¹) := by rw [hn, map_mul, map_inv]
    _ = ι (torusExp (h - ratMat (coxeter A) *ᵥ h)) := by rw [torusAct_exp, torusExp_sub]
    _ = _ := congrArg (fun z => ι (torusExp z)) hx

theorem prop_3_4_3_no_fixed_proof (A : Matrix (Fin r) (Fin r) ℤ) (hd : A.det ≠ 0)
    {k : Type*} [Field k] [CharZero k] (x : Fin r → k)
    (hx : (coxeter A).map (Int.cast : ℤ → k) *ᵥ x = x) : x = 0 := by
  have hu : IsUnit ((Int.castRingHom k).mapMatrix (1 - coxeter A)).det := by
    rw [← RingHom.map_det, (cartan_factor A).2, isUnit_iff_ne_zero, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr hd
  change (Int.castRingHom k).mapMatrix (coxeter A) *ᵥ x = x at hx
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  rw [map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec, hx, sub_self, Matrix.mulVec_zero]

end RedChar
