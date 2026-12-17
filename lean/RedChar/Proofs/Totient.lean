-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RedChar.Defs
public import Mathlib.Data.Nat.Totient

/-!
# Totient bounds for the field degrees of Theorem 1.1 and Proposition 7.2
-/

@[expose] public section

namespace RedChar

/-- `φ(2m) ≤ m`: the totatives of an even number are odd. -/
theorem totient_two_mul_le (m : ℕ) : Nat.totient (2 * m) ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨k, rfl⟩ := hm
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      rw [Nat.totient_two_mul_of_even ⟨k, rfl⟩, ← two_mul]
      have := ih k (by omega)
      omega
    · rw [Nat.totient_two_mul_of_odd hm]
      exact Nat.totient_le m

theorem thm_1_1_degree_bound_proof (d : ℕ) :
    4 * Nat.totient (2 * (2 * d ^ 2)) ≤ 8 * d ^ 2 := by
  have := totient_two_mul_le (2 * d ^ 2)
  omega

theorem prop_7_2_bounds_proof (d : ℕ) :
    4 * Nat.totient (4 * d ^ 2) ≤ 8 * d ^ 2 ∧ 2 * Nat.totient (4 * d ^ 2) ≤ 4 * d ^ 2 := by
  have h := totient_two_mul_le (2 * d ^ 2)
  rw [← mul_assoc] at h
  norm_num at h
  omega

theorem prop_7_2_values_proof :
    4 * Nat.totient (4 * 1 ^ 2) = 8 ∧ 2 * Nat.totient (4 * 2 ^ 2) = 16 ∧
    4 * Nat.totient (4 * 3 ^ 2) = 48 ∧ 2 * Nat.totient (4 * 4 ^ 2) = 64 := by
  decide

end RedChar
