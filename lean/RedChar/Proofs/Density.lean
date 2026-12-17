-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RedChar.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Density of the powers of an infinite-order point (Proposition 3.2(1))

Euclidean density in `(S¹)^s` and Zariski density in `(ℂˣ)^s`.
-/

@[expose] public section

noncomputable section

namespace RedChar

/-- The powers of a point of infinite order on the unit circle are dense. -/
theorem circle_dense_zpowers (z : Circle) (hz : ¬ IsOfFinOrder z) :
    Dense (Subgroup.zpowers z : Set Circle) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  obtain ⟨a, rfl⟩ := e.surjective z
  have ha : addOrderOf a = 0 := by
    by_contra h
    apply hz
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨addOrderOf a, Nat.pos_of_ne_zero h, ?_⟩
    simp only [e, AddCircle.homeomorphCircle_apply]
    rw [← AddCircle.toCircle_nsmul, addOrderOf_nsmul_eq_zero, AddCircle.toCircle_zero]
  have hd : DenseRange (· • a : ℤ → AddCircle (1 : ℝ)) := AddCircle.denseRange_zsmul_iff.mpr ha
  have hcomp := e.surjective.denseRange.comp hd e.continuous
  have hfun : (⇑e ∘ fun n : ℤ => n • a) = fun n : ℤ => e a ^ n := by
    funext n
    simp [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul]
  rw [hfun] at hcomp
  rw [Subgroup.coe_zpowers]
  exact hcomp

theorem prop_3_2_1_dense_proof (U : Subgroup Circle) (z : Circle) (hzU : z ∈ U)
    (hz : ¬ IsOfFinOrder z) (s : ℕ) :
    Dense {f : Fin s → Circle | ∀ k, f k ∈ U} := by
  have hU : Dense (U : Set Circle) :=
    (circle_dense_zpowers z hz).mono (Subgroup.zpowers_le.mpr hzU)
  have hset : {f : Fin s → Circle | ∀ k, f k ∈ U} = Set.pi Set.univ (fun _ => (U : Set Circle)) := by
    ext f
    simp
  rw [hset]
  exact dense_pi Set.univ (fun _ _ => hU)

/-- The powers `z ^ m`, `m : ℕ`, of a nonzero `z` of infinite order are pairwise distinct. -/
theorem pow_injective_of_infinite_order (z : ℂ) (hz0 : z ≠ 0)
    (hz : ∀ n : ℕ, 0 < n → z ^ n ≠ 1) : Function.Injective (fun m : ℕ => z ^ m) := by
  let u : ℂˣ := Units.mk0 z hz0
  have hu : ¬ IsOfFinOrder u := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, hun⟩
    exact hz n hn (by simpa [u] using congrArg Units.val hun)
  intro a b hab
  have hinj := injective_pow_iff_not_isOfFinOrder.mpr hu
  apply hinj
  ext
  simpa [u] using hab

theorem prop_3_2_1_zariski_proof (z : ℂ) (hz0 : z ≠ 0) (hz : ∀ n : ℕ, 0 < n → z ^ n ≠ 1) (s : ℕ)
    (p : MvPolynomial (Fin s) ℂ)
    (hp : ∀ m : Fin s → ℕ, MvPolynomial.eval (fun k => z ^ m k) p = 0) : p = 0 := by
  have hinj := pow_injective_of_infinite_order z hz0 hz
  refine MvPolynomial.funext_set (fun _ => Set.range (fun m : ℕ => z ^ m))
    (fun _ => Set.infinite_range_of_injective hinj) ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_range, forall_const] at hx
  choose m hm using hx
  have : x = fun k => z ^ m k := funext fun k => (hm k).symm
  rw [this, hp m, map_zero]

end RedChar
