module

public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciPointwise
public import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison

universe u

theorem exists_riemannianVolumeMeasure_ball_ge_of_rm_le :
    ∃ c : ℝ, 0 < c ∧ ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [T2Space M] [CompactSpace M]
      (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (p : M) {r R : ℝ},
      0 < r → r ≤ R →
      (∀ x ∈ riemannianBallOf g p R,
        R ^ 4 * normSq0S g x 4 (metricRm04At g x) ≤ 1) →
      ENNReal.ofReal (c * (r / R) ^ 3) *
          riemannianVolumeMeasure (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M g
            (riemannianBallOf g p R) ≤
        riemannianVolumeMeasure (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M g
          (riemannianBallOf g p r) := by
  refine ⟨Real.exp (-6) / 8, by positivity, ?_⟩
  intro M _ _ _ _ _ g p r R hr hrR hRm
  have hR : 0 < R := hr.trans_le hrR
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hRic : ∀ y ∈ riemannianBallOf g p R,
      ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y,
      -(((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 : ℕ) : ℝ) * (3 / R) ^ 2) *
          g.inner y v v ≤
        ricciTensor (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g y v v := by
    intro y hy v
    have hN4 : normSq0S g y 4 (metricRm04At g y) ≤ ((R ^ 2)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul, ← one_div, le_div_iff₀ (by positivity)]
      rw [show (2 * 2 : ℕ) = 4 by norm_num, mul_comm]
      exact hRm y hy
    have hsq : Real.sqrt (normSq0S g y 4 (metricRm04At g y)) ≤ (R ^ 2)⁻¹ :=
      (Real.sqrt_le_sqrt hN4).trans_eq (Real.sqrt_sq (by positivity))
    have hlow := DifferentialGeometry.Geometry.Comparison.BonnetMyers.ricciLowerAt_of_rm
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) g hsq v
    have hinner : 0 ≤ g.inner y v v := by
      rcases eq_or_ne v 0 with hv | hv
      · subst v
        simp
      · exact (g.pos y v hv).le
    rw [hdim] at hlow ⊢
    have hcoef : -(((3 - 1 : ℕ) : ℝ) * (3 / R) ^ 2) ≤
        -(((3 : ℕ) : ℝ) ^ 2 * (R ^ 2)⁻¹) := by
      rw [div_pow]
      field_simp
      norm_num
    exact (mul_le_mul_of_nonneg_right hcoef hinner).trans hlow
  have hmain :=
    DifferentialGeometry.Geometry.Comparison.Volume.Bishop.riemannianBallOf_volume_ratio_ge_of_ricci_lower
      g (RiemannianMetricComplete.of_compact g) p (q := 3 / R) (by positivity) hr hrR hRic
  have hc : Real.exp (-(3 / R * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 : ℕ) : ℝ) * R)) *
      (r / (2 * R)) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Real.exp (-6) / 8 * (r / R) ^ 3 := by
    rw [hdim]
    have h6 : 3 / R * ((3 - 1 : ℕ) : ℝ) * R = 6 := by
      field_simp
      norm_num
    rw [h6]
    field_simp
    ring
  rwa [hc] at hmain

end DifferentialGeometry.Geometry.Comparison
