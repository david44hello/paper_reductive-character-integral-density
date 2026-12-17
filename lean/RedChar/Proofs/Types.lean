-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RedChar.Defs
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-! Determinants of the nine Cartan families. For each classical family,
two Laplace expansions at a simple end of the diagram give the same recurrence. -/

public section
open Matrix CartanMatrix
namespace RedChar

private theorem end_node (n : ℕ) (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (h00 : M 0 0 = 2) (hr : M 0 (Fin.succ 0) = -1) (hc : M (Fin.succ 0) 0 = -1)
    (hrz : ∀ i : Fin n, M 0 i.succ.succ = 0)
    (hcz : ∀ i : Fin n, M i.succ.succ 0 = 0) :
    M.det = 2 * (M.submatrix Fin.succ Fin.succ).det -
      ((M.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).det := by
  let P := M.submatrix Fin.succ (Fin.succAbove (Fin.succ (0 : Fin (n + 1))))
  have hp : P 0 0 = -1 := by
    simp only [P, Matrix.submatrix_apply, Fin.succ_succAbove_zero, hc]
  have hz (i : Fin n) : P i.succ 0 = 0 := by
    simp only [P, Matrix.submatrix_apply, Fin.succ_succAbove_zero, hcz]
  have hm : P.submatrix Fin.succ Fin.succ =
      (M.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ := by
    ext
    simp only [P, Matrix.submatrix_apply, Fin.succ_succAbove_succ, Fin.zero_succAbove]
  have hdet : P.det = -((M.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero P, Fin.sum_univ_succ]
    simp [hz, hp, hm]
  rw [Matrix.det_succ_row_zero M, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [hrz, hr, h00, Fin.val_zero, Fin.val_succ, Fin.succAbove_zero, pow_zero,
    zero_add, pow_one, neg_mul_neg, one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [hdet, sub_eq_add_neg]

private theorem A_tail (n : ℕ) : (A (n+1)).submatrix Fin.succ Fin.succ = A n := by
  ext i j
  simp [A]

private theorem B_tail (n : ℕ) : (B (n+1)).submatrix Fin.succ Fin.succ = B n := by
  ext i j
  simp only [B, Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_inj, Fin.val_succ]
  split_ifs <;> omega

private theorem D_tail (n : ℕ) : (D (n+1)).submatrix Fin.succ Fin.succ = D n := by
  ext i j
  simp only [D, Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_inj, Fin.val_succ]
  split_ifs <;> omega

private theorem det_A (n : ℕ) : (A n).det = n + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n hn hn1 =>
    have h := end_node n (A (n + 2)) (by simp [A]) (by simp [A]) (by simp [A])
      (by intro i; simp [A, Ne.symm (Fin.succ_ne_zero i.succ)]) (by intro i; simp [A])
    rw [h, A_tail, A_tail, hn, hn1]
    omega

private theorem det_B (n : ℕ) : (B (n + 1)).det = 2 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n hn hn1 =>
    have h := end_node (n + 1) (B (n + 3)) (by simp [B]) (by simp [B]) (by simp [B])
      (by intro i; simp [B, Ne.symm (Fin.succ_ne_zero i.succ)]) (by intro i; simp [B])
    rw [h, B_tail, B_tail, hn, hn1]
    decide

private theorem det_D (n : ℕ) : (D (n + 2)).det = 4 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n hn hn1 =>
    have h := end_node (n + 2) (D (n + 4)) (by simp [D])
      (by simp [D]) (by simp [D])
      (by intro i; simp [D, Ne.symm (Fin.succ_ne_zero i.succ)]) (by intro i; simp [D])
    rw [h, D_tail, D_tail, hn, hn1]
    decide

theorem prop_7_2_det_exceptional_proof :
    CartanMatrix.G₂.det = 1 ∧ CartanMatrix.F₄.det = 1 ∧ (CartanMatrix.E 8).det = 1 ∧
    (CartanMatrix.E 7).det = 2 ∧ (CartanMatrix.E 6).det = 3 := by
  exact ⟨G₂_det, F₄_det, E₈_det, E₇_det, E₆_det⟩

theorem prop_7_2_det_classical_proof (n : ℕ) :
    (CartanMatrix.A n).det = n + 1 ∧
    (1 ≤ n → (CartanMatrix.B n).det = 2) ∧ (1 ≤ n → (CartanMatrix.C n).det = 2) ∧
    (2 ≤ n → (CartanMatrix.D n).det = 4) := by
  have hb : 1 ≤ n → (B n).det = 2 := by
    intro h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact det_B k
  refine ⟨det_A n, hb, fun h => ?_, fun h => ?_⟩
  · rw [← B_transpose, Matrix.det_transpose, hb h]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact det_D k

end RedChar
