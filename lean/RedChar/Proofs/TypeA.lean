-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RedChar.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import RedChar.Proofs.Cartan
public import RedChar.Proofs.Types

/-! Explicit Tits lifts and the Coxeter commutator in the special linear group. -/

public section
noncomputable section
open Matrix
namespace RedChar
variable {r : ℕ}

private theorem powers_product {α : Type*} (s : Finset α) (x : ℂˣ) (a : α → ℤ) :
    (∏ i ∈ s, x ^ a i) = x ^ (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, _root_.zpow_add]

private theorem torus_det (t : Fin r → ℂˣ) : (typeATorus t).det = 1 := by
  rw [typeATorus, det_diagonal, ← Units.coe_prod, Finset.prod_comm]
  have h (j : Fin r) : ∑ i, typeACoroot i j = 0 := by
    simp [typeACoroot, Finset.sum_sub_distrib]
  simp_rw [powers_product, h]
  simp

/-- The product of the first k+1 diagonal entries recovers the k-th torus parameter. -/
private theorem prefix_entry_typeA (t : Fin r → ℂˣ) (k : Fin r) :
    (∏ i ∈ Finset.Iic k.castSucc, typeATorus t i i) = (t k : ℂ) := by
  have hs (j : Fin r) :
      (∑ i ∈ Finset.Iic k.castSucc, typeACoroot i j) = if j = k then 1 else 0 := by
    simp only [typeACoroot, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_Iic,
      Fin.castSucc_le_castSucc_iff, Fin.succ_le_castSucc_iff]
    split_ifs <;> omega
  simp only [typeATorus, diagonal_apply_eq]
  rw [← Units.coe_prod, Finset.prod_comm]
  simp_rw [powers_product, hs]
  simp [apply_ite]

private def typeAEmbedding (r : ℕ) :
    (Fin r → ℂˣ) →* SpecialLinearGroup (Fin (r + 1)) ℂ where
  toFun t := ⟨typeATorus t, torus_det t⟩
  map_one' := by
    apply Subtype.ext
    change typeATorus (1 : Fin r → ℂˣ) = 1
    simp [typeATorus]
  map_mul' t u := by
    apply Subtype.ext
    change typeATorus (t * u) = typeATorus t * typeATorus u
    simp [typeATorus, mul_zpow, Finset.prod_mul_distrib, Matrix.diagonal_mul_diagonal]

private theorem typeA_injective : Function.Injective (typeAEmbedding r) := by
  intro t u he
  have h : typeATorus t = typeATorus u := congrArg Subtype.val he
  funext k
  apply Units.ext
  rw [← prefix_entry_typeA t k, ← prefix_entry_typeA u k, h]

private theorem adjacent_ne (k : Fin r) : k.castSucc ≠ k.succ := by
  simp [Fin.ext_iff]

private theorem tits_det (k : Fin r) : (typeATits k).det = 1 := by
  rw [typeATits, Matrix.det_permute', Equiv.Perm.sign_swap (adjacent_ne k), Matrix.det_diagonal]
  simp

private def typeALift (k : Fin r) : SpecialLinearGroup (Fin (r + 1)) ℂ :=
  ⟨typeATits k, tits_det k⟩

/-- Pairing a simple root with a coroot subtracts the two adjacent entries. -/
private theorem typeA_pairing (k j : Fin r) :
    CartanMatrix.A r k j = typeACoroot k.castSucc j - typeACoroot k.succ j := by
  simp only [CartanMatrix.A, Matrix.of_apply, typeACoroot, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

/-- Acting on the coroot coordinates by a simple reflection swaps precisely
the two corresponding entries of the diagonal. -/
private theorem typeA_swap (i : Fin (r + 1)) (k j : Fin r) :
    (∑ p, simpleRefl (CartanMatrix.A r) k p j * typeACoroot i p) =
      typeACoroot (Equiv.swap k.castSucc k.succ i) j := by
  simp only [simpleRefl, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [typeA_pairing]
  have hne := adjacent_ne k
  by_cases ha : i = k.castSucc
  · subst i
    rw [Equiv.swap_apply_left]
    have he : typeACoroot k.castSucc k = 1 := by simp [typeACoroot, hne]
    rw [he, mul_one, sub_sub_cancel]
  by_cases hb : i = k.succ
  · subst i
    rw [Equiv.swap_apply_right]
    have he : typeACoroot k.succ k = -1 := by simp [typeACoroot, hne.symm]
    rw [he]
    ring
  have he : typeACoroot i k = 0 := by simp [typeACoroot, ha, hb]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, he, mul_zero, sub_zero]

private theorem typeA_swap_torus (k : Fin r) (t : Fin r → ℂˣ) (i : Fin (r + 1)) :
    (∏ p, torusAct (simpleRefl (CartanMatrix.A r) k) t p ^ typeACoroot i p) =
      ∏ j, t j ^ typeACoroot (Equiv.swap k.castSucc k.succ i) j := by
  simp only [torusAct, ← Finset.prod_zpow, ← _root_.zpow_mul]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun j _ => by rw [powers_product, typeA_swap])

private theorem typeA_intertwine (k : Fin r) (t : Fin r → ℂˣ) :
    typeATits k * typeATorus t =
      typeATorus (torusAct (simpleRefl (CartanMatrix.A r) k) t) * typeATits k := by
  ext i j
  rw [typeATorus, typeATorus, Matrix.mul_diagonal, Matrix.diagonal_mul, typeA_swap_torus]
  simp only [typeATits, Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
  split
  · next h =>
    rw [h, Equiv.swap_apply_self, mul_comm]
  · rw [zero_mul, mul_zero]

private theorem torusAct_mul_typeA (U V : Matrix (Fin r) (Fin r) ℤ) (t : Fin r → ℂˣ) :
    torusAct (U * V) t = torusAct U (torusAct V t) := by
  funext i
  simp only [torusAct, Matrix.mul_apply, ← Finset.prod_zpow, ← _root_.zpow_mul]
  rw [Finset.prod_comm (f := fun k j => t j ^ (V k j * U i k))]
  apply Finset.prod_congr rfl
  intro j _
  rw [powers_product]
  simp only [mul_comm (V _ j)]

private theorem typeA_product (l : List (Fin r)) (t : Fin r → ℂˣ) :
    (l.map typeALift).prod * typeAEmbedding r t =
      typeAEmbedding r (torusAct ((l.map (simpleRefl (CartanMatrix.A r))).prod) t) *
        (l.map typeALift).prod := by
  have hs (k : Fin r) (u : Fin r → ℂˣ) :
      typeALift k * typeAEmbedding r u =
        typeAEmbedding r (torusAct (simpleRefl (CartanMatrix.A r) k) u) * typeALift k := by
    apply Subtype.ext
    exact typeA_intertwine k u
  induction l with
  | nil =>
    have h1 : torusAct 1 t = t := by
      funext i
      simp [torusAct, Matrix.one_apply, apply_ite]
    simp [h1]
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, ih, ← mul_assoc, hs, mul_assoc, torusAct_mul_typeA]

/-- The explicit simple-coroot embedding and the ordered product of the pinned
adjacent lifts supply the conjugation hypothesis in the special linear group. -/
theorem prop_3_4_2_typeA_proof (r : ℕ) :
    ∃ (ι : (Fin r → ℂˣ) →* SpecialLinearGroup (Fin (r + 1)) ℂ)
      (lift : Fin r → SpecialLinearGroup (Fin (r + 1)) ℂ),
      Function.Injective ι ∧
      (∀ t, (ι t : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) = typeATorus t) ∧
      (∀ j, (lift j : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) = typeATits j) ∧
      let n := ((List.finRange r).map lift).prod
      (∀ t, n * ι t * n⁻¹ = ι (torusAct (coxeter (CartanMatrix.A r)) t)) ∧
      ∀ v : Fin r → ℚ,
        let h := (ratMat (1 - coxeter (CartanMatrix.A r)))⁻¹ *ᵥ v
        ι (torusExp h) * n * (ι (torusExp h))⁻¹ * n⁻¹ = ι (torusExp v) := by
  let n := ((List.finRange r).map typeALift).prod
  have hact (t : Fin r → ℂˣ) :
      n * typeAEmbedding r t * n⁻¹ =
        typeAEmbedding r (torusAct (coxeter (CartanMatrix.A r)) t) := by
    rw [mul_inv_eq_iff_eq_mul]
    exact typeA_product (List.finRange r) t
  have hd : (CartanMatrix.A r).det ≠ 0 := by
    rw [(prop_7_2_det_classical_proof r).1]
    omega
  exact ⟨typeAEmbedding r, typeALift, typeA_injective, fun _ => rfl, fun _ => rfl, hact,
    fun v => prop_3_4_2_commutator_proof (CartanMatrix.A r) hd (typeAEmbedding r) n hact v⟩

end RedChar
