module

public import DifferentialGeometry.Analysis.Spectral.FiniteDimensional.EigenpairExistence

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace DifferentialGeometry.Analysis

theorem iInf_rayleigh_ge_scaled_relative_low_cluster
    (A B : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3))) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {v : (EuclideanSpace ℝ (Fin 3))} (hv : ‖v‖ = 1) {δ ε : ℝ}
    (hcloseA : ∀ x : (EuclideanSpace ℝ (Fin 3)),
      ‖(A - InnerProductSpace.rankOne ℝ v v) x‖ ≤ δ * ‖x‖)
    (hcloseB : ∀ x : (EuclideanSpace ℝ (Fin 3)),
      ‖(B - InnerProductSpace.rankOne ℝ v v) x‖ ≤ ε * ‖x‖)
    {t α η : ℝ} (ht : 1 ≤ t) (hα : 0 ≤ α)
    (hincrement : ∀ x : (EuclideanSpace ℝ (Fin 3)),
      α * (‖x‖ ^ 2 - ⟪v, x⟫_ℝ ^ 2) - η * ‖x‖ ^ 2 ≤
        ⟪(B - t • A) x, x⟫_ℝ) :
    (⨅ x : {x : (EuclideanSpace ℝ (Fin 3)) // x ≠ 0}, A.rayleighQuotient x) +
        α * (1 - 2 * ε) - η - (t - 1) * δ ≤
      (⨅ x : {x : (EuclideanSpace ℝ (Fin 3)) // x ≠ 0}, B.rayleighQuotient x) := by
  obtain ⟨_, _, _, hleastA, _, _⟩ :=
    Spectral.FiniteDimensional.exists_unit_least_eigenvector_low_cluster
      (by norm_num : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) A hA hv hcloseA
  have hscale := mul_le_mul_of_nonneg_left (abs_le.mp hleastA).1 (sub_nonneg.mpr ht)
  have hgain := Spectral.FiniteDimensional.iInf_rayleigh_ge_relative_low_cluster
    (by norm_num : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) A B hA hB hv hcloseB
    (le_trans zero_le_one ht) hα hincrement
  nlinarith

end DifferentialGeometry.Analysis
