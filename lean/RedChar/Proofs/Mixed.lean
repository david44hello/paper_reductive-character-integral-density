-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RedChar.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Injectivity at the two-torus witness by an exact orthogonality argument. -/

public section
open scoped RealInnerProductSpace
namespace RedChar

/-- Pairing with `ZA` directly replaces the limiting argument. The displacement of `ZA`
by the first isometry is perpendicular to `ZA`, and hence is zero. -/
theorem lem_6_3_injective_proof {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (AdBinv AdC AdCA : V →ₗᵢ[ℝ] V) (tA tB : Submodule ℝ V) (hAB : tA ⊓ tB = ⊥)
    (hC : ∀ z ∈ tA, AdC z = z) (hCA : ∀ z ∈ tA, AdCA z = z)
    (hBfix : ∀ z, AdBinv z = z → z ∈ tB) (hCAfix : ∀ z, AdCA z = z → z ∈ tA)
    (ZA ZB : V) (hZA : ZA ∈ tA) (hZB : ZB ∈ tB)
    (hΛ : (AdBinv ZA - AdC ZA) - (ZB - AdCA ZB) = 0) : ZA = 0 ∧ ZB = 0 := by
  have horth : ⟪AdCA ZB, ZA⟫ = ⟪ZB, ZA⟫ := by
    calc
      _ = ⟪AdCA ZB, AdCA ZA⟫ := by rw [hCA _ hZA]
      _ = _ := AdCA.inner_map_map _ _
  rw [sub_eq_zero, hC _ hZA] at hΛ
  have hz : ⟪AdBinv ZA, ZA⟫ = ⟪ZA, ZA⟫ := by
    rw [← sub_eq_zero, ← inner_sub_left, hΛ, inner_sub_left, horth, sub_self]
  have hfix : AdBinv ZA = ZA := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_sub_self, AdBinv.inner_map_map, real_inner_comm (AdBinv ZA) ZA, hz]
    simp
  have hzero : ∀ z ∈ tA ⊓ tB, z = 0 := by simp [hAB]
  rw [hfix, sub_self, eq_comm, sub_eq_zero] at hΛ
  exact ⟨hzero ZA ⟨hZA, hBfix ZA hfix⟩, hzero ZB ⟨hCAfix ZB hΛ.symm, hZB⟩⟩

end RedChar
