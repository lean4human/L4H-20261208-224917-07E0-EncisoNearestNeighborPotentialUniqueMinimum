import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Rotate

open scoped BigOperators

/-- Equation (6), with cyclic predecessor and successor on the zero-based index type. -/
def EncisoFreezing.Sites {N : ℕ} (ξ : Fin N → ℝ) : Prop :=
  ∀ i, ξ i = 1 / (ξ i - ξ ((finRotate N).symm i)) + 1 / (ξ i - ξ (finRotate N i))

/-- The scalar potential of equation (31), including the edge from the last site to the first. -/
noncomputable def EncisoFreezing.U {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (∑ i, x i ^ 2) +
    (∑ i, 2 / (x i - x (finRotate N i)) ^ 2) +
    (∑ i, 2 / ((x i - x ((finRotate N).symm i)) * (x i - x (finRotate N i))))

/-- The site configuration is the unique global minimizer in the increasing chamber. -/
def wishpool_target_prop : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ ξ : Fin N → ℝ, StrictMono ξ ∧ EncisoFreezing.Sites ξ ∧
    ∀ x : Fin N → ℝ, StrictMono x →
      EncisoFreezing.U ξ ≤ EncisoFreezing.U x ∧
      (EncisoFreezing.U x = EncisoFreezing.U ξ → x = ξ)
