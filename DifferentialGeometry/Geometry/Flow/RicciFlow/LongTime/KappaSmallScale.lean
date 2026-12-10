module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalKappa
public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciPointwise
public import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio

public section

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem volume_ge_small_scale_of_controlled :
    ∃ c : ℝ, 0 < c ∧ ∀ (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
      (x : (H.stageAt t).Carrier) {ℓ κ r : ℝ}, 0 ≤ κ →
      H.isParabolicallyRmControlledBall t x ℓ →
      ENNReal.ofReal (κ * ℓ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) x ℓ →
      0 < r → r ≤ ℓ →
      ENNReal.ofReal (c * κ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) x r := by
  let c : ℝ := Real.exp (-6) / 8
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro H t x ℓ κ r hκ hball hvol hr hrℓ
  have hℓ : 0 < ℓ := hball.1
  obtain ⟨-, a, hat, -, htr⟩ := hball
  have hRm : ∀ z ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) x ℓ,
      ℓ ^ 4 * normSq0S (H.stageMetric (H.activeStage t) t) z 4
        (metricRm04At (H.stageMetric (H.activeStage t) t) z) ≤ 1 := by
    intro z hz
    obtain ⟨B, hB⟩ := htr z hz
    have h := hB.1 t hat le_rfl
    rw [B.endpoint_eq] at h
    exact h
  have hcmp := DifferentialGeometry.Geometry.Comparison.BonnetMyers.ballVolume_ge_of_rm_le
    (H.stageMetric (H.activeStage t) t) (RiemannianMetricComplete.of_compact _) x
    (r := r) (R := ℓ) hr hrℓ hRm
  have hratio : c * κ * r ^ 3 = c * (r / ℓ) ^ 3 * (κ * ℓ ^ 3) := by
    field_simp
  calc ENNReal.ofReal (c * κ * r ^ 3)
      = ENNReal.ofReal (c * (r / ℓ) ^ 3) * ENNReal.ofReal (κ * ℓ ^ 3) := by
        rw [hratio, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (c * (r / ℓ) ^ 3) *
          DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) x ℓ := by gcongr
    _ ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) x r := hcmp

theorem localKappaWindow_small_scale :
    ∃ c : ℝ, 0 < c ∧ ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
      {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {nr : ℝ → ℝ} {A κ : ℝ}, 0 ≤ κ →
      LocalKappaWindowAt F nr A κ →
      ∃ T : ℝ, 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) →
        2 * r ^ 2 < (t : ℝ) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t), (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
        ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
          (H.activeStage_mono haT) p,
        ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
          (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
          (A * r),
        nr v / 100 < r / 100 →
        H.isParabolicallyRmControlledBall v x (nr v / 100) →
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ nr v / 100 →
          ENNReal.ofReal (c * κ * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) x r'' := by
  obtain ⟨c, hc, hsmall⟩ := volume_ge_small_scale_of_controlled.{u}
  refine ⟨c, hc, ?_⟩
  intro P g F nr A κ hκ hW
  obtain ⟨T, hT, hK⟩ := hW
  refine ⟨T, hT, ?_⟩
  intro n H t p r hTt hr hsm hvol aSeed haT hclock seedTrace v hav hvt hv x hx hlt hctrl
    r'' hr'' hr''le
  have hℓ := hK n t p r hTt hr hsm hvol aSeed haT hclock seedTrace v hav hvt hv x hx
    (nr v / 100) le_rfl hlt hctrl
  exact hsmall H v x hκ hctrl hℓ hr'' hr''le

end DifferentialGeometry.RicciFlow.LongTime
