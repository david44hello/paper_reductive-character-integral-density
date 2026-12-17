-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions

Section 3 of the paper, in the basis of simple coroots `α_1^∨, …, α_r^∨` of the coroot lattice
`Q^∨ = ℤ^r`. The Cartan matrix is an integer matrix `A` with `A i j = ⟨α_i, α_j^∨⟩`.

* `simpleRefl A k` is the simple reflection `s_{α_k}`, with `s_{α_k}(α_j^∨) = α_j^∨ - A_{kj} α_k^∨`.
* `coxeter A` is the Coxeter element `c_Cox = s_{α_1} s_{α_2} ⋯ s_{α_r}` (§3.3).
* `strictLower A`, `strictUpper A` are the parts `L`, `U` of `A = 2I + L + U` (Lemma 3.3).
* `corootLatticeQ r` is `Q^∨ = ℤ^r` inside `Q^∨ ⊗ ℚ = ℚ^r`; `coweightLatticeQ A` is
  `P^∨ = {v ∈ ℚ^r : ⟨α_i, v⟩ ∈ ℤ for all i}`, that is `{v : A v ∈ ℤ^r}`.
* `torusExp h` is `exp(2πi h) = ∏_j α_j^∨(exp(2πi h_j))` in `T(ℂ) = (ℂˣ)^r`, written in the
  coordinates of the simple coroots; `torusAct W t` is the action on `T(ℂ)` of an integer matrix
  `W` acting on cocharacters, `(W • t)_i = ∏_j t_j ^ W_{ij}`.
* `typeACoroot`, `typeATorus` and `typeATits` are the simple coroots, the torus elements and the
  lifts `n_{α_j}(1)` of the group `SL_{r+1}` of type `A_r`.
-/

@[expose] public section

noncomputable section

namespace RedChar

variable {r : ℕ}

/-- The simple reflection `s_{α_k}` on `Q^∨`, in the basis of simple coroots. On coordinate
vectors it subtracts row `k` of `A` from row `k` of the identity, so that
`s_{α_k}(α_j^∨) = α_j^∨ - A_{kj} α_k^∨` (proof of Lemma 3.3). -/
def simpleRefl (A : Matrix (Fin r) (Fin r) ℤ) (k : Fin r) : Matrix (Fin r) (Fin r) ℤ :=
  1 - Matrix.of fun i j => if i = k then A k j else 0

/-- The Coxeter element `c_Cox = s_{α_1} s_{α_2} ⋯ s_{α_r}` on `Q^∨` (§3.3): the ordered
product of the simple reflections, with `s_{α_1}` leftmost. -/
def coxeter (A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  ((List.finRange r).map (simpleRefl A)).prod

/-- The strictly lower-triangular part `L` of `A`. -/
def strictLower (A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => if j < i then A i j else 0

/-- The strictly upper-triangular part `U` of `A`. -/
def strictUpper (A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => if i < j then A i j else 0

/-- An integer matrix viewed over `ℚ`. -/
def ratMat (M : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℚ :=
  M.map (Int.cast : ℤ → ℚ)

/-- The coroot lattice `Q^∨ = ℤ^r` inside `ℚ^r`. -/
def corootLatticeQ (r : ℕ) : AddSubgroup (Fin r → ℚ) :=
  (AddMonoidHom.compLeft (Int.castAddHom ℚ) (Fin r)).range

/-- The coweight lattice `P^∨ = {v ∈ ℚ^r : ⟨α_i, v⟩ ∈ ℤ ∀ i}`; since
`⟨α_i, v⟩ = ∑_j A_{ij} v_j`, this is `{v : A v ∈ ℤ^r}`. -/
def coweightLatticeQ (A : Matrix (Fin r) (Fin r) ℤ) : AddSubgroup (Fin r → ℚ) :=
  (corootLatticeQ r).comap (Matrix.mulVecLin (ratMat A)).toAddMonoidHom

/-- `exp(2πi h) ∈ T(ℂ)` for `h ∈ Q^∨ ⊗ ℚ`, in simple-coroot coordinates:
`exp(2πi h) = ∏_j α_j^∨(exp(2πi h_j))`. -/
def torusExp (h : Fin r → ℚ) : Fin r → ℂˣ :=
  fun j => Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (h j : ℂ))) (Complex.exp_ne_zero _)

/-- The action on `T(ℂ) = (ℂˣ)^r` of an integer matrix `W` acting on cocharacters:
`(W • t)_i = ∏_j t_j ^ W_{ij}`, so that `W • exp(2πi h) = exp(2πi W h)`. -/
def torusAct (W : Matrix (Fin r) (Fin r) ℤ) (t : Fin r → ℂˣ) : Fin r → ℂˣ :=
  fun i => ∏ j, t j ^ W i j

/-! ### Type `A_r`: the group `SL_{r+1}` -/

/-- The simple coroot `α_j^∨ = e_j - e_{j+1}` of `SL_{r+1}`: entry `i` is `1` at `i = j`, `-1` at
`i = j + 1`, and `0` otherwise. -/
def typeACoroot (i : Fin (r + 1)) (j : Fin r) : ℤ :=
  (if i = j.castSucc then 1 else 0) - (if i = j.succ then 1 else 0)

/-- The torus element `∏_j α_j^∨(t_j)` of `SL_{r+1}(ℂ)`: the diagonal matrix with entry
`∏_j t_j ^ (α_j^∨)_i` in place `i`. -/
def typeATorus (t : Fin r → ℂˣ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.diagonal fun i => ((∏ j, t j ^ typeACoroot i j : ℂˣ) : ℂ)

/-- The lift `n_{α_j}(1) = φ_{α_j}([[0, 1], [-1, 0]])` in `SL_{r+1}(ℂ)` (§3.1): the identity outside
rows and columns `j, j + 1`, where it is the block `[[0, 1], [-1, 0]]`. -/
def typeATits (j : Fin r) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  (Matrix.diagonal fun i => if i = j.succ then (-1 : ℂ) else 1).submatrix
    id (Equiv.swap j.castSucc j.succ)

end RedChar
