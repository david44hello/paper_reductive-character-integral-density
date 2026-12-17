-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RedChar.Defs
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

public import RedChar.Proofs.Cartan

/-! From the Cartan matrix to the actual action on simple coroots.
No irreducibility or reducedness hypothesis is needed. -/

public section
open Matrix
namespace RedChar
variable {r : ℕ}

theorem sec3_3_coreflection_proof {ι R M N : Type*} [Field R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base) (e : Fin r ≃ b.support)
    (k : Fin r) (v : Fin r → R) :
    P.coreflection (e k) (∑ j, v j • P.coroot (e j)) =
      ∑ j, (((simpleRefl (b.cartanMatrix.submatrix e e) k).map (Int.cast : ℤ → R)) *ᵥ v) j •
        P.coroot (e j) := by
  simp only [map_sum, map_smul, P.coreflection_apply_coroot, Matrix.mulVec, dotProduct,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hcast : (b.cartanMatrix (e k) (e j) : R) = P.pairing (e k) (e j) :=
    b.algebraMap_cartanMatrixIn_apply ℤ _ _
  simp [simpleRefl, Matrix.one_apply, sub_mul, sub_smul, Finset.sum_sub_distrib,
    ite_mul, ite_smul, hcast, smul_sub, smul_smul]
  rw [mul_comm]

theorem sec3_3_coxeter_action_proof {ι R M N : Type*} [Field R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base) (e : Fin r ≃ b.support)
    (v : Fin r → R) :
    ((List.finRange r).map (fun k => P.coreflection (e k))).prod
        (∑ j, v j • P.coroot (e j)) =
      ∑ j, (((coxeter (b.cartanMatrix.submatrix e e)).map (Int.cast : ℤ → R)) *ᵥ v) j •
        P.coroot (e j) := by
  unfold coxeter
  generalize List.finRange r = l
  induction l with
  | nil =>
    change (1 : N ≃ₗ[R] N) (∑ j, v j • P.coroot (e j)) =
      ∑ j, (((Int.castRingHom R).mapMatrix (1 : Matrix (Fin r) (Fin r) ℤ)) *ᵥ v) j •
        P.coroot (e j)
    rw [map_one, Matrix.one_mulVec]
    rfl
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons, LinearEquiv.mul_apply]
    rw [ih, sec3_3_coreflection_proof]
    simp only [Matrix.mulVec_mulVec]
    have h (S T : Matrix (Fin r) (Fin r) ℤ) :
        (S * T).map (Int.cast : ℤ → R) =
          S.map (Int.cast : ℤ → R) * T.map (Int.cast : ℤ → R) :=
      map_mul (Int.castRingHom R).mapMatrix S T
    rw [h]

theorem lem_3_3_root_system_det_proof {ι R M N : Type*} [Field R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Finite ι] (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsRootSystem]
    (b : P.Base) (e : Fin r ≃ b.support) :
    (1 - coxeter (b.cartanMatrix.submatrix e e)).det = (b.cartanMatrix.submatrix e e).det ∧
    (b.cartanMatrix.submatrix e e).det ≠ 0 := by
  classical
  refine ⟨lem_3_3_det_proof _, ?_⟩
  rw [Matrix.det_submatrix_equiv_self]
  exact b.cartanMatrix_nondegenerate.det_ne_zero

theorem prop_3_4_3_root_system_proof {ι R M N : Type*} [Field R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Finite ι] (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsRootSystem]
    (b : P.Base) (e : Fin r ≃ b.support) (x : N)
    (hx : ((List.finRange r).map (fun k => P.coreflection (e k))).prod x = x) : x = 0 := by
  let B := b.toCoweightBasis.reindex e.symm
  let v : Fin r → R := B.equivFun x
  have hb (i : Fin r) : B i = P.coroot (e i) := by simp [B]
  have hv : ∑ j, v j • P.coroot (e j) = x := by
    simp_rw [← hb]
    exact B.sum_repr x
  have heq := sec3_3_coxeter_action_proof P b e v
  rw [hv, hx] at heq
  have hli : LinearIndependent R (fun i => P.coroot (e i)) := by
    simp_rw [← hb]
    exact B.linearIndependent
  have hfix := Fintype.linearIndependent_iffₛ.mp hli _ _ (heq.symm.trans hv.symm)
  have hz := prop_3_4_3_no_fixed_proof _ (lem_3_3_root_system_det_proof P b e).2 v
    (funext hfix)
  simpa only [hz, Pi.zero_apply, zero_smul, Finset.sum_const_zero] using hv.symm

end RedChar
