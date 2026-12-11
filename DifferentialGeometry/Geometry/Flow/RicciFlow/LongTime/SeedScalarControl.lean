module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalarControl.TimeLocal

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private theorem native_threshold_le_seed {q : CutoffParameters}
    (hanti : AntitoneOn q.neckRadius (Ici 0)) {T v r : ℝ}
    (hv0 : 0 ≤ v) (hvT : v ≤ T) (hr : 0 < r) (hradius : r ≤ q.neckRadius T) :
    (q.neckRadius v ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ := by
  have hrv : r ≤ q.neckRadius v := hradius.trans (hanti hv0 (hv0.trans hvT) hvT)
  exact (inv_le_inv₀ (sq_pos_of_pos (q.neckRadius_pos v hv0)) (sq_pos_of_pos hr)).mpr
    (pow_le_pow_left₀ hr.le hrv 2)

theorem hasSpatialCanonicalTimeControl_of_seed_scalar_lower_bound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime : ℝ≥0} (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hcan : HistoryCanonicalSupply F q.neckRadius ε C1 C2)
    (hder : TimeDerivativeSupply F q.neckRadius Ctime)
    {T r H₀ : ℝ} (hr : 0 < r) (hradius : r ≤ q.neckRadius T) (hH : 2 < H₀)
    (n : ℕ) (v : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
    (hvT : (v : ℝ) ≤ T) (z : ((F.tower.history n).toHistory.stageAt v).Carrier)
    (hR : H₀ / 2 * (r ^ 2)⁻¹ ≤ metricScalarAt
      ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage v) v) z) :
    (F.tower.history n).toHistory.HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z := by
  have hq : (r ^ 2)⁻¹ < H₀ / 2 * (r ^ 2)⁻¹ := by
    nlinarith [inv_pos.mpr (sq_pos_of_pos hr)]
  have hnative := (native_threshold_le_seed hanti v.2.1 hvT hr hradius).trans_lt
    (hq.trans_le hR)
  exact ⟨hcan n v z hnative, fun hage htop =>
    stageDerivative_of_timeDerivativeSupply hder n v z hage htop hnative⟩

theorem metricScalarAt_le_two_mul_on_backwardTrace
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {q : CutoffParameters} {Ctime : ℝ≥0}
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : TimeDerivativeSupply F q.neckRadius Ctime)
    {T r : ℝ} (hr : 0 < r) (hradius : r ≤ q.neckRadius T) (n : ℕ)
    {a t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon} (hat : a ≤ t)
    (htT : (t : ℝ) ≤ T) {y : ((F.tower.history n).toHistory.stageAt t).Carrier}
    (A : BackwardPointTrace (F.tower.history n).toHistory
      ((F.tower.history n).toHistory.activeStage a)
      ((F.tower.history n).toHistory.activeStage t)
      ((F.tower.history n).toHistory.activeStage_mono hat) y)
    {M : ℝ} (hM : 0 < M) (hqM : (r ^ 2)⁻¹ ≤ M)
    (hscalar : metricScalarAt ((F.tower.history n).toHistory.stageMetric
      ((F.tower.history n).toHistory.activeStage t) t) y ≤ M)
    (htime : Ctime * M * ((t : ℝ) - a) ≤ 1 / 2) :
    ∀ (v : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      metricScalarAt ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage v) v)
        (A.point ((F.tower.history n).toHistory.activeStage v)
          ((F.tower.history n).toHistory.activeStage_mono hav)
          ((F.tower.history n).toHistory.activeStage_mono hvt)) ≤ 2 * M := by
  exact A.scalar_le_two_mul_of_time_local_derivative_control hat hM
    (fun v _hav hvt hage htop hR =>
      stageDerivative_of_timeDerivativeSupply hder n v _ hage htop
        ((native_threshold_le_seed hanti v.2.1
          ((show (v : ℝ) ≤ t from hvt).trans htT) hr hradius).trans_lt
          (hqM.trans_lt hR))) hscalar htime

end DifferentialGeometry.RicciFlow.LongTime
