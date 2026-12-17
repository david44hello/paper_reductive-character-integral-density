-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RedChar.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! The coweight index via the cokernel of the integer Cartan matrix. -/

public section
open Matrix
namespace RedChar

variable {r : ℕ}

private theorem image_index (A : Matrix (Fin r) (Fin r) ℤ) (hd : A.det ≠ 0) :
    A.mulVecLin.toAddMonoidHom.range.index = A.det.natAbs := by
  have hinj : Function.Injective A.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero hd
  let e := LinearEquiv.ofInjective A.mulVecLin hinj
  have he := Submodule.natAbs_det_equiv (LinearMap.range A.mulVecLin) e
  change (LinearMap.det (Matrix.toLin' A)).natAbs = _ at he
  rw [LinearMap.det_toLin'] at he
  exact he.symm

/-- Multiplication by `A` transports the coweight lattice onto the coroot lattice
and the coroot lattice onto the image of the integral matrix. -/
theorem eq_10_index_proof (A : Matrix (Fin r) (Fin r) ℤ) (hd : A.det ≠ 0) :
    (corootLatticeQ r).relIndex (coweightLatticeQ A) = A.det.natAbs := by
  let lift := AddMonoidHom.compLeft (Int.castAddHom ℚ) (Fin r)
  let f := (ratMat A).mulVecLin.toAddMonoidHom
  let g := A.mulVecLin.toAddMonoidHom
  have hdet : (ratMat A).det ≠ 0 := by
    have heq : (ratMat A).det = (A.det : ℚ) := ((Int.castRingHom ℚ).map_det A).symm
    rw [heq]
    exact_mod_cast hd
  have hfinj : Function.Injective f := Matrix.mulVec_injective_of_det_ne_zero hdet
  have hlinj : Function.Injective lift := by
    intro x y he
    funext i
    exact Int.cast_injective (α := ℚ) (congrFun he i)
  have hcomm : f.comp lift = lift.comp g := by
    apply AddMonoidHom.ext
    intro x
    funext i
    exact ((Int.castRingHom ℚ).map_mulVec A x i).symm
  have hmap : (coweightLatticeQ A).map f = lift.range := by
    refine le_antisymm (AddSubgroup.map_comap_le _ _) ?_
    intro y hy
    let z := (ratMat A)⁻¹ *ᵥ y
    have hz : f z = y := by
      change ratMat A *ᵥ ((ratMat A)⁻¹ *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    exact ⟨z, show f z ∈ lift.range from hz.symm ▸ hy, hz⟩
  change lift.range.relIndex (coweightLatticeQ A) = _
  rw [← AddSubgroup.relIndex_map_map_of_injective _ _ hfinj, hmap,
    AddMonoidHom.map_range, hcomm, AddMonoidHom.range_comp]
  have hrel := AddSubgroup.relIndex_map_map_of_injective g.range ⊤ hlinj
  rw [AddSubgroup.map_top, AddSubgroup.relIndex_top_right] at hrel
  exact hrel.trans (image_index A hd)

end RedChar
