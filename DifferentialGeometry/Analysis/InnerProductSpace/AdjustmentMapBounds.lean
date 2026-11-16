module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import DifferentialGeometry.Analysis.Calculus.AdjustmentFactorization

@[expose] public section

open Set

namespace DifferentialGeometry.Analysis

theorem starProjection_adjustmentMap_of_apply_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Q : Submodule ℝ H) [Q.HasOrthogonalProjection] (a : H → H)
    (ψ : H → ℝ) {y : H} (hψ : ψ y = 1) :
    Q.starProjection (adjustmentMap Q (fun z => Q.starProjection (a z)) ψ y) =
      Q.starProjection (a (Q.starProjection y)) := by
  rw [adjustmentMap_apply, hψ, one_smul, map_add, map_sub,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem Q _),
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem Q _)]
  abel

section FiniteDimensional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem norm_starProjection_adjust_sub_le (Q P : Submodule ℝ H) (a : H → H) {x w : H}
    (hw : w ∈ Q) {E : ℝ} (ha : ‖a w - (x + P.starProjection (w - x))‖ ≤ E) :
    ‖Q.starProjection (a w) - w‖ ≤ E + ‖w - x‖ := by
  have h1 : Q.starProjection (a w) - w = Q.starProjection (a w - w) := by
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hw]
  have h2 : ‖x + P.starProjection (w - x) - w‖ ≤ ‖w - x‖ := by
    have hs := P.starProjection_add_starProjection_orthogonal (w - x)
    have h3 : x + P.starProjection (w - x) - w = -(Pᗮ.starProjection (w - x)) := by
      rw [eq_neg_iff_add_eq_zero]
      calc x + P.starProjection (w - x) - w + Pᗮ.starProjection (w - x)
          = x - w + (P.starProjection (w - x) + Pᗮ.starProjection (w - x)) := by abel
        _ = 0 := by rw [hs]; abel
    rw [h3, norm_neg]
    exact Pᗮ.norm_starProjection_apply_le _
  calc ‖Q.starProjection (a w) - w‖ = ‖Q.starProjection (a w - w)‖ := by rw [h1]
    _ ≤ ‖a w - w‖ := Q.norm_starProjection_apply_le _
    _ = ‖(a w - (x + P.starProjection (w - x))) + (x + P.starProjection (w - x) - w)‖ := by
        congr 1; abel
    _ ≤ E + ‖w - x‖ := (norm_add_le _ _).trans (add_le_add ha h2)

theorem norm_adjustmentMap_sub_le_of_affine (Q P : Submodule ℝ H) (a : H → H) (ψ : H → ℝ)
    {x z w : H} (hw : Q.starProjection z = w) (hψ : ψ z ∈ Icc (0 : ℝ) 1) {E : ℝ}
    (ha : ‖a w - (x + P.starProjection (w - x))‖ ≤ E) :
    ‖adjustmentMap Q (fun y => Q.starProjection (a y)) ψ z - z‖ ≤ E + ‖w - x‖ := by
  subst hw
  exact (norm_adjustmentMap_sub_le Q a ψ z hψ).trans
    (norm_starProjection_adjust_sub_le Q P a (Q.starProjection_apply_mem z) ha)

end FiniteDimensional

end DifferentialGeometry.Analysis
