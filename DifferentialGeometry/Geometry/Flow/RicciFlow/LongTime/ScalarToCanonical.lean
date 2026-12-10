module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LargerBallCanonicalSupply

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem largerBallCanonicalLate_of_scalarLarge {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ ρ : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    {ε C1 C2 A : ℝ} (hacc : LargerBallAccuracySupply δ α) (hA : 0 < A)
    (hS8 : LargerBallScalarAt F δ α A)
    (hcanon : HistoryCanonicalSupply F ρ ε C1 C2) :
    ∃ rbar : ℝ, 0 < rbar ∧
      ((∃ K₁ T : ℝ, 0 < K₁ ∧ 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) → rbar * Real.sqrt t < r → 2 * r ^ 2 < (t : ℝ) →
          hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
          ∀ y ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
            K₁ * (r ^ 2)⁻¹ ≤ metricScalarAt (H.stageMetric (H.activeStage t) t) y →
            metricScalarAt (H.stageMetric (H.activeStage t) t) y ≤ (ρ t ^ 2)⁻¹ →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage t) t) ε C1 C2 y,
              W.capTubeHasNeckChart ε) →
        LargerBallCanonicalLateAt F ε C1 C2 A) := by
  obtain ⟨rbar, K, hrbar, hK, hbody⟩ := hS8
  refine ⟨rbar, hrbar, ?_⟩
  rintro ⟨K₁, T, hK₁, hT, hband⟩
  refine ⟨max K₁ (K + 1), max T A, lt_max_of_lt_left hK₁, lt_max_of_lt_left hT, ?_⟩
  intro n H t p r hTt h2 hsmall hvol y hy hKy
  have hr : 0 < r := hsmall.1
  have hinv : 0 < (r ^ 2)⁻¹ := inv_pos.mpr (pow_pos hr 2)
  by_cases hρ : (ρ t ^ 2)⁻¹ < metricScalarAt (H.stageMetric (H.activeStage t) t) y
  · exact hcanon n t y hρ
  · have hρ' := not_lt.mp hρ
    have hKy' : K₁ * (r ^ 2)⁻¹ ≤ metricScalarAt (H.stageMetric (H.activeStage t) t) y :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hinv.le).trans hKy
    by_cases hrs : r ≤ rbar * Real.sqrt t
    · exfalso
      have hlate := accuracy_on_late_half hacc hA ((le_max_right T A).trans hTt)
      have hbd := hbody n t p r h2 hlate hsmall hvol hrs y hy
      have hK1 : (K + 1) * (r ^ 2)⁻¹ ≤ metricScalarAt (H.stageMetric (H.activeStage t) t) y :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hinv.le).trans hKy
      nlinarith
    · exact hband n t p r ((le_max_left T A).trans hTt) (not_le.mp hrs) h2 hsmall hvol y hy
        hKy' hρ'

end DifferentialGeometry.RicciFlow.LongTime
