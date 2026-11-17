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

theorem kappa_error {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (κ : H →L[ℝ] F) (L : Submodule ℝ H)
    [L.HasOrthogonalProjection] (Da : H →L[ℝ] H) {Ξ k : ℝ} (hk : ‖κ‖ ≤ k)
    (hD : ‖Da - L.starProjection‖ ≤ Ξ) (w : H) :
    ‖κ (Da w) - κ w‖ ≤ k * (Ξ * ‖w‖ + ‖Lᗮ.starProjection w‖) := by
  have hw : L.starProjection w + Lᗮ.starProjection w = w := by
    have h := congrArg (fun T : H →L[ℝ] H => T w)
      L.id_eq_sum_starProjection_self_orthogonalComplement
    simp only [ContinuousLinearMap.id_apply, add_apply] at h
    exact h.symm
  have hsplit : Da w - w = (Da - L.starProjection) w - Lᗮ.starProjection w := by
    calc Da w - w = Da w - (L.starProjection w + Lᗮ.starProjection w) := by rw [hw]
      _ = (Da - L.starProjection) w - Lᗮ.starProjection w := by
        rw [sub_apply]
        abel
  have hk0 : 0 ≤ k := (norm_nonneg _).trans hk
  rw [← map_sub, hsplit]
  calc ‖κ ((Da - L.starProjection) w - Lᗮ.starProjection w)‖
      ≤ ‖κ‖ * ‖(Da - L.starProjection) w - Lᗮ.starProjection w‖ := κ.le_opNorm _
    _ ≤ k * (Ξ * ‖w‖ + ‖Lᗮ.starProjection w‖) := by
      refine mul_le_mul hk ?_ (norm_nonneg _) hk0
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      exact ((Da - L.starProjection).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hD (norm_nonneg w))

theorem kappa_error_gen {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (κ : H →L[ℝ] F) (L : Submodule ℝ H)
    [L.HasOrthogonalProjection] (P : H →L[ℝ] H) (hP : ∀ u, ‖P u‖ ≤ ‖u‖) (Da : H →L[ℝ] H)
    {Ξ k : ℝ} (hk : ‖κ‖ ≤ k) (hD : ‖Da - L.starProjection‖ ≤ Ξ) (a b : H) :
    ‖κ (Da (P a)) - κ (P b)‖ ≤ k * (Ξ * ‖a‖ + ‖a - b‖ + ‖Lᗮ.starProjection (P b)‖) := by
  have hw : L.starProjection (P b) + Lᗮ.starProjection (P b) = P b := by
    have h := congrArg (fun T : H →L[ℝ] H => T (P b))
      L.id_eq_sum_starProjection_self_orthogonalComplement
    simp only [ContinuousLinearMap.id_apply, add_apply] at h
    exact h.symm
  have hsplit : Da (P a) - P b = ((Da - L.starProjection) (P a) +
      L.starProjection (P a - P b)) - Lᗮ.starProjection (P b) := by
    calc Da (P a) - P b = Da (P a) - (L.starProjection (P b) + Lᗮ.starProjection (P b)) := by
          rw [hw]
      _ = ((Da - L.starProjection) (P a) + L.starProjection (P a - P b)) -
          Lᗮ.starProjection (P b) := by
        rw [sub_apply, map_sub]
        abel
  have hk0 : 0 ≤ k := (norm_nonneg _).trans hk
  have h1 : ‖(Da - L.starProjection) (P a)‖ ≤ Ξ * ‖a‖ :=
    ((Da - L.starProjection).le_opNorm _).trans (mul_le_mul hD (hP a) (norm_nonneg _)
      ((norm_nonneg _).trans hD))
  have h2 : ‖L.starProjection (P a - P b)‖ ≤ ‖a - b‖ := by
    refine (Submodule.norm_starProjection_apply_le _ _).trans ?_
    rw [← map_sub]
    exact hP _
  rw [← map_sub, hsplit]
  calc ‖κ (((Da - L.starProjection) (P a) + L.starProjection (P a - P b)) -
        Lᗮ.starProjection (P b))‖
      ≤ ‖κ‖ * ‖((Da - L.starProjection) (P a) + L.starProjection (P a - P b)) -
          Lᗮ.starProjection (P b)‖ := κ.le_opNorm _
    _ ≤ k * (Ξ * ‖a‖ + ‖a - b‖ + ‖Lᗮ.starProjection (P b)‖) := by
      refine mul_le_mul hk ?_ (norm_nonneg _) hk0
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)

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
