module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section

open Finset

namespace DifferentialGeometry.Analysis

theorem norm_sub_apply_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} (L₁ L₂ : (ℝ × ℝ) [×m]→L[ℝ] G) (u : Fin m → ℝ × ℝ) (hu : ‖u‖ ≤ 1) :
    ‖L₁ u - L₂ u‖ ≤ ‖L₁ - L₂‖ := by
  have h : (L₁ - L₂) u = L₁ u - L₂ u := sub_apply L₁ L₂ u
  rw [← h]
  calc ‖(L₁ - L₂) u‖ ≤ ‖L₁ - L₂‖ * ∏ i, ‖u i‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖L₁ - L₂‖ * 1 := by
        have hprod : ∏ i, ‖u i‖ ≤ ∏ _ : Fin m, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
            (fun i _ => (norm_le_pi_norm u i).trans hu)
        simpa using mul_le_mul_of_nonneg_left hprod (norm_nonneg (L₁ - L₂))
    _ = ‖L₁ - L₂‖ := mul_one _

end DifferentialGeometry.Analysis
