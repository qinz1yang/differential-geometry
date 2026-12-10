module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgerySupplies
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalScalarGapBallVolume

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_tested_kappa_of_scalar_gap (ε C1 C2 : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
      {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters},
      HistoryCanonicalSupply F q.neckRadius ε C1 C2 →
      ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (v : Icc (0 : ℝ) H.horizon) (x p : (H.stageAt v).Carrier),
      p ∈ connectedComponent x →
      (q.neckRadius v ^ 2)⁻¹ < metricScalarAt (H.stageMetric (H.activeStage v) v) x →
      C2 * metricScalarAt (H.stageMetric (H.activeStage v) v) p <
        metricScalarAt (H.stageMetric (H.activeStage v) v) x →
      ∀ b : ℝ, H.isParabolicallyRmControlledBall v x b →
        ENNReal.ofReal (κ * b ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) x b := by
  obtain ⟨κ, hκ, hvol⟩ :=
    exists_ball_volume_of_spatialCanonicalWitness_of_scalar_gap.{u} ε C1 C2
  refine ⟨κ, hκ, ?_⟩
  intro P g F q hcan n H v x p hp hR hgap b hball
  obtain ⟨W, hchart⟩ := hcan n v x hR
  have hx : x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v) x b := by
    change riemannianEDistOf _ x x < ENNReal.ofReal b
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hball.1
  exact hvol W hchart p hp hgap b hball.1
    (EventData.ObservedHistory.isParabolicallyRmControlledBall.terminal_curvature_bound H hball x hx)

theorem exists_tested_kappa_of_smallParabolicCurvature_and_scalar_gap (ε C1 C2 : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
      {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters},
      HistoryCanonicalSupply F q.neckRadius ε C1 C2 →
      ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
      hasSmallParabolicCurvature H t p r → r ≤ q.neckRadius t →
      ∀ x ∈ connectedComponent p,
      4 * max C2 1 * (r ^ 2)⁻¹ ≤ metricScalarAt (H.stageMetric (H.activeStage t) t) x →
      ∀ b : ℝ, H.isParabolicallyRmControlledBall t x b →
        ENNReal.ofReal (κ * b ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) x b := by
  obtain ⟨κ, hκ, hvol⟩ := exists_tested_kappa_of_scalar_gap.{u} ε C1 C2
  refine ⟨κ, hκ, ?_⟩
  intro P g F q hcan n H t p r hsmall hradius x hx hR b hball
  have hr : 0 < r := hsmall.1
  have hi : 0 < (r ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hr)
  have hm : 1 ≤ max C2 1 := le_max_right _ _
  have hnative : (q.neckRadius t ^ 2)⁻¹ <
      metricScalarAt (H.stageMetric (H.activeStage t) t) x := by
    have hle := (inv_le_inv₀ (sq_pos_of_pos (q.neckRadius_pos t t.2.1))
      (sq_pos_of_pos hr)).mpr (pow_le_pow_left₀ hr.le hradius 2)
    have h4M : 1 < 4 * max C2 1 := by nlinarith [hm]
    exact hle.trans_lt
      (lt_of_lt_of_le (by simpa only [one_mul] using mul_lt_mul_of_pos_right h4M hi) hR)
  obtain ⟨W, -⟩ := hcan n t x hnative
  have hC2 : 0 < C2 := zero_lt_one.trans_le W.one_le_comparison_constant
  have hpball : p ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r := by
    change riemannianEDistOf _ p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hpR := (le_abs_self _).trans
    (hasSmallParabolicCurvature_scalar_abs_le hsmall hpball)
  have hgap : C2 * metricScalarAt (H.stageMetric (H.activeStage t) t) p <
      metricScalarAt (H.stageMetric (H.activeStage t) t) x := by
    calc
      _ ≤ C2 * (3 * (r ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hpR hC2.le
      _ ≤ 3 * max C2 1 * (r ^ 2)⁻¹ := by
        calc C2 * (3 * (r ^ 2)⁻¹) = 3 * (C2 * (r ^ 2)⁻¹) := by ring
          _ ≤ 3 * (max C2 1 * (r ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_max_left C2 1) hi.le) (by norm_num)
          _ = 3 * max C2 1 * (r ^ 2)⁻¹ := by ring
      _ < 4 * max C2 1 * (r ^ 2)⁻¹ := by
        have hMpos : 0 < max C2 1 := zero_lt_one.trans_le hm
        have h3M : 3 * max C2 1 < 4 * max C2 1 :=
          mul_lt_mul_of_pos_right (by norm_num) hMpos
        exact mul_lt_mul_of_pos_right h3M hi
      _ ≤ _ := hR
  have hp : p ∈ connectedComponent x := by
    rw [← connectedComponent_eq hx]
    exact mem_connectedComponent
  exact hvol hcan n t x p hp hnative hgap b hball

end DifferentialGeometry.RicciFlow.LongTime
