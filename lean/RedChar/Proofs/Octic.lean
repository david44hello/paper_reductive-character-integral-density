-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RedChar.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Nat.Prime.Int

/-! The real subfield has degree four by Eisenstein after translating a
generator by one. Complex conjugation then detects the final quadratic step. -/

public section
noncomputable section

open Polynomial IntermediateField
open scoped ComplexConjugate
namespace RedChar

private def shifted : ℤ[X] := X ^ 4 + C 4 * X ^ 3 + C 4 * X ^ 2 - C 2

private theorem shifted_degree : shifted.natDegree = 4 := by
  unfold shifted
  compute_degree!

private theorem shifted_monic : shifted.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 4 shifted_degree.le
  simp [shifted, coeff_X_pow]

private theorem shifted_irreducible : Irreducible shifted := by
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  apply Polynomial.irreducible_of_eisenstein_criterion hp _ _ _ _ shifted_monic.isPrimitive
  · rw [shifted_monic.leadingCoeff, Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [degree_eq_natDegree shifted_monic.ne_zero, shifted_degree] at hn
    have hn' : n < 4 := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [shifted, coeff_C_mul_X_pow, coeff_X_pow, coeff_C]
  · rw [← natDegree_pos_iff_degree_pos, shifted_degree]
    decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [shifted, coeff_C_mul_X_pow, coeff_X_pow, coeff_C]

private theorem quartic (a b : ℂ) (ha : a ^ 2 = 2) (hb : b ^ 2 = 1 + a) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({b - 1} : Set ℂ)) = 4 := by
  let P := shifted.map (Int.castRingHom ℚ)
  have hm : P.Monic := shifted_monic.map _
  have hirr : Irreducible P :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      shifted_monic.isPrimitive).mp shifted_irreducible
  have hz : aeval (b - 1) P = 0 := by
    change aeval (b - 1) (shifted.map (algebraMap ℤ ℚ)) = 0
    rw [aeval_map_algebraMap]
    simp only [shifted, map_add, map_sub, map_pow, map_mul, aeval_C, aeval_X]
    norm_num
    calc
      _ = (b ^ 2 - 1) ^ 2 - 2 := by ring
      _ = 0 := by rw [hb, add_sub_cancel_left, ha, sub_self]
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hz hm
  have hint : IsIntegral ℚ (b - 1) := ⟨P, hm, hz⟩
  rw [IntermediateField.adjoin.finrank hint, ← hmin]
  exact (Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective shifted).trans
    shifted_degree

private theorem conj_fixed (b : ℂ) (hb : conj b = b) (z : ℂ)
    (hz : z ∈ IntermediateField.adjoin ℚ ({b - 1} : Set ℂ)) : conj z = z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    have : x = b - 1 := hx
    simp [this, hb]
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]

private theorem imaginary_quadratic (K : IntermediateField ℚ ℂ) (hi : Complex.I ∉ K) :
    Module.finrank K (IntermediateField.adjoin K ({Complex.I} : Set ℂ)) = 2 := by
  let p : Polynomial K := X ^ 2 + C 1
  have hm : p.Monic := monic_X_pow_add_C 1 (by decide)
  have hz : aeval Complex.I p = 0 := by simp [p, Complex.I_sq]
  have hi' : IsIntegral K Complex.I := ⟨p, hm, hz⟩
  have hne : Module.finrank K (IntermediateField.adjoin K ({Complex.I} : Set ℂ)) ≠ 1 := by
    intro h
    obtain ⟨z, hz'⟩ := IntermediateField.mem_bot.mp
      (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp h)
    exact hi (hz' ▸ (show algebraMap K ℂ z ∈ K from z.property))
  rw [IntermediateField.adjoin.finrank hi'] at hne ⊢
  have hpos := minpoly.natDegree_pos hi'
  have hle := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K Complex.I hm.ne_zero hz)
  have hdeg : p.natDegree = 2 := natDegree_X_pow_add_C
  omega

private theorem adjoin_generators (a b : ℂ) (hb : b ^ 2 = 1 + a) :
    IntermediateField.adjoin ℚ ({a, b, Complex.I} : Set ℂ) =
    IntermediateField.adjoin ℚ (({b - 1} : Set ℂ) ∪ {Complex.I}) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    let L := IntermediateField.adjoin ℚ (({b - 1} : Set ℂ) ∪ {Complex.I})
    have hbL : b ∈ L := by
      have hx : b - 1 ∈ L := IntermediateField.subset_adjoin _ _ (by simp)
      simpa using L.add_mem hx L.one_mem
    have haL : a ∈ L := by
      simpa [hb] using L.sub_mem (L.pow_mem hbL 2) L.one_mem
    have hiL : Complex.I ∈ L := IntermediateField.subset_adjoin _ _ (by simp)
    simpa only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe] using
      And.intro haL (And.intro hbL hiL)
  · apply IntermediateField.adjoin_le_iff.mpr
    let L := IntermediateField.adjoin ℚ ({a, b, Complex.I} : Set ℂ)
    have hbL : b ∈ L := IntermediateField.subset_adjoin _ _ (by simp)
    have hiL : Complex.I ∈ L := IntermediateField.subset_adjoin _ _ (by simp)
    exact Set.union_subset (Set.singleton_subset_iff.mpr (L.sub_mem hbL L.one_mem))
      (Set.singleton_subset_iff.mpr hiL)

theorem sec3_2_E1_degree_proof :
    Module.finrank ℚ (IntermediateField.adjoin ℚ
      ({((Real.sqrt 2 : ℝ) : ℂ), ((Real.sqrt (1 + Real.sqrt 2) : ℝ) : ℂ), Complex.I} : Set ℂ)) =
      8 := by
  let a : ℂ := Real.sqrt 2
  let b : ℂ := Real.sqrt (1 + Real.sqrt 2)
  have ha : a ^ 2 = 2 := by
    unfold a
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  have hb : b ^ 2 = 1 + a := by
    simpa [a, b] using congrArg Complex.ofReal
      (Real.sq_sqrt (by positivity : 0 ≤ 1 + Real.sqrt 2))
  let K := IntermediateField.adjoin ℚ ({b - 1} : Set ℂ)
  have hi : Complex.I ∉ K := by
    intro h
    have he := conj_fixed b (by simp [b]) Complex.I h
    have := congrArg Complex.im he
    norm_num at this
  rw [adjoin_generators a b hb, ← IntermediateField.adjoin_adjoin_left]
  change Module.finrank ℚ (IntermediateField.adjoin K ({Complex.I} : Set ℂ)) = 8
  rw [← Module.finrank_mul_finrank ℚ K, imaginary_quadratic K hi, quartic a b ha hb]

end RedChar
