-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RedChar.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The rotation and diagonal matrices of Proposition 3.2(3)

For a unit `w` and `i² = -1`, put `a = (w + w⁻¹)/2` and `b = (w - w⁻¹)/(2i)`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace RedChar

variable {K : Type*} [Field K]

theorem i_ne_zero_of_sq {i : K} (hi : i ^ 2 = -1) : i ≠ 0 := by
  rintro rfl
  simp at hi

theorem ab_sq_add {i w : K} (hi : i ^ 2 = -1) (h2 : (2 : K) ≠ 0) (hw : w ≠ 0) :
    ((w + w⁻¹) / 2) ^ 2 + ((w - w⁻¹) / (2 * i)) ^ 2 = 1 := by
  have hi0 := i_ne_zero_of_sq hi
  field_simp
  linear_combination (w ^ 2 - 1) ^ 2 * hi

theorem rot_transpose_inv {a b : K} (h : a ^ 2 + b ^ 2 = 1) :
    (!![a, b; -b, a]).transpose⁻¹ = !![a, b; -b, a] := by
  apply inv_eq_left_inv
  ext p q
  fin_cases p <;> fin_cases q <;> simp [mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination h | ring1

theorem rotation_det {i w : K} (hi : i ^ 2 = -1) (h2 : (2 : K) ≠ 0) (hw : w ≠ 0) :
    (!![(w + w⁻¹) / 2, (w - w⁻¹) / (2 * i); -((w - w⁻¹) / (2 * i)), (w + w⁻¹) / 2]).det = 1 := by
  rw [det_fin_two_of]
  have := ab_sq_add hi h2 hw
  linear_combination this

theorem diag_det {w : K} (hw : w ≠ 0) : (!![w, 0; 0, w⁻¹]).det = 1 := by
  rw [det_fin_two_of]
  field_simp
  ring

theorem prop_3_2_3_rotation_proof (i w : K) (hi : i ^ 2 = -1)
    (h2 : (2 : K) ≠ 0) (hw : w ≠ 0) :
    ((w + w⁻¹) / 2) ^ 2 + ((w - w⁻¹) / (2 * i)) ^ 2 = 1 ∧
    (!![(w + w⁻¹) / 2, (w - w⁻¹) / (2 * i); -((w - w⁻¹) / (2 * i)), (w + w⁻¹) / 2]).det = 1 ∧
    (!![w, 0; 0, w⁻¹]).det = 1 ∧
    (!![(w + w⁻¹) / 2, (w - w⁻¹) / (2 * i); -((w - w⁻¹) / (2 * i)), (w + w⁻¹) / 2]).transpose⁻¹ =
      !![(w + w⁻¹) / 2, (w - w⁻¹) / (2 * i); -((w - w⁻¹) / (2 * i)), (w + w⁻¹) / 2] ∧
    (!![w, 0; 0, w⁻¹]).transpose⁻¹ = (!![w, 0; 0, w⁻¹])⁻¹ := by
  have hsq := ab_sq_add hi h2 hw
  refine ⟨hsq, rotation_det hi h2 hw, diag_det hw, rot_transpose_inv hsq, ?_⟩
  · congr 1
    ext p q
    fin_cases p <;> fin_cases q <;> simp

theorem prop_3_2_3_sigma_proof (σ : K →+* K) (i w : K) (hi : i ^ 2 = -1)
    (h2 : (2 : K) ≠ 0) (hw : w ≠ 0) (hσi : σ i = -i) (hσw : σ w = w⁻¹) :
    σ ((w + w⁻¹) / 2) = (w + w⁻¹) / 2 ∧ σ ((w - w⁻¹) / (2 * i)) = (w - w⁻¹) / (2 * i) ∧
    (!![(w + w⁻¹) / 2, (w - w⁻¹) / (2 * i); -((w - w⁻¹) / (2 * i)), (w + w⁻¹) / 2]).map σ =
      !![(w + w⁻¹) / 2, (w - w⁻¹) / (2 * i); -((w - w⁻¹) / (2 * i)), (w + w⁻¹) / 2] ∧
    (!![w, 0; 0, w⁻¹]).map σ = (!![w, 0; 0, w⁻¹])⁻¹ := by
  have hi0 := i_ne_zero_of_sq hi
  have hσa : σ ((w + w⁻¹) / 2) = (w + w⁻¹) / 2 := by
    rw [map_div₀, map_add, map_inv₀, hσw, map_ofNat, inv_inv, add_comm]
  have hσb : σ ((w - w⁻¹) / (2 * i)) = (w - w⁻¹) / (2 * i) := by
    rw [map_div₀, map_sub, map_mul, map_inv₀, hσw, hσi, map_ofNat, inv_inv]
    field_simp
    ring
  refine ⟨hσa, hσb, ?_, ?_⟩
  · ext p q
    fin_cases p <;> fin_cases q <;> simp [hσa, hσb]
  · rw [inv_eq_left_inv]
    ext p q
    fin_cases p <;> fin_cases q <;> simp [hσw, mul_apply, Fin.sum_univ_two, hw]

theorem prop_3_2_3_integral_proof (O : Subring K) (i w x y : K)
    (hi : i ^ 2 = -1) (h2 : (2 : K) ≠ 0) (hiO : i ∈ O) (hx : x ∈ O) (hy : y ∈ O)
    (hwx : w = 1 + 2 * x) (hwy : w⁻¹ = 1 + 2 * y) :
    (w + w⁻¹) / 2 ∈ O ∧ (w - w⁻¹) / (2 * i) ∈ O := by
  have hi0 := i_ne_zero_of_sq hi
  constructor
  · have : (w + w⁻¹) / 2 = 1 + x + y := by
      rw [hwy, hwx, div_eq_iff h2]; ring
    rw [this]
    exact O.add_mem (O.add_mem O.one_mem hx) hy
  · have : (w - w⁻¹) / (2 * i) = -(i * (x - y)) := by
      rw [hwy, hwx, div_eq_iff (mul_ne_zero h2 hi0)]
      linear_combination (2 * (x - y)) * hi
    rw [this]
    exact O.neg_mem (O.mul_mem hiO (O.sub_mem hx hy))

theorem prop_3_2_3_cos_sin_proof (ϑ : ℝ) :
    (Complex.exp (ϑ * Complex.I) + (Complex.exp (ϑ * Complex.I))⁻¹) / 2 = (Real.cos ϑ : ℂ) ∧
    (Complex.exp (ϑ * Complex.I) - (Complex.exp (ϑ * Complex.I))⁻¹) / (2 * Complex.I) =
      (Real.sin ϑ : ℂ) := by
  rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos, Complex.sin]
  constructor
  · ring_nf
  · simp only [neg_mul]
    rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    linear_combination
      (Complex.exp (ϑ * Complex.I) - Complex.exp (-(ϑ * Complex.I))) * Complex.I_sq

end RedChar
