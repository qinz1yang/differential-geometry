import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialOwnThresholdDerivatives
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.NativeObservationCertificates
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RecentCaptureScale
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabGradientScalarControlOfPositiveMaximum
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialStatePort
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Geometry.Neck.PinchingDatum
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PinchingDatum
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStatePort
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStepRetention
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.Basic

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal Topology
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem PreparedSpatialStepRetention.isParabolicallyRmControlledBall_at_reserve_of_scalar_le
    {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {E B Bnext d eta εcut Dcut : ℝ} {mcut : ℕ}
    {L : PreparedSpatialState pBase C P g E B}
    {R : PreparedSpatialState pBase C P g B Bnext}
    (W : PreparedSpatialStepRetention L R d eta εcut Dcut mcut)
    (hcan : ∀ i b, ((W.oldNativeRecords i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((W.oldNativeRecords i).static b).neck.scale / 2 ≤
      metricScalarAt ((W.oldNativeRecords i).static b).witness.metric
        (((W.oldNativeRecords i).static b).witness.cap z))
    {phi : ℝ → ℝ} (hphi : Perelman.AdmissiblePinchingFunction phi)
    (hpinch : W.oldNative.EventSlabsPinched phi)
    (t : Icc (0 : ℝ) W.oldNative.horizon) (htop : (t : ℝ) < W.oldNative.horizon)
    (hlast : W.oldNative.toHistory.activeStage t = Fin.last W.oldNative.eventCount →
      ∃ h : W.oldNative.time (Fin.last W.oldNative.eventCount) < W.oldNative.horizon,
        Perelman.PhiAlmostNonnegative (W.oldNative.finalSlab h).flow
          (Icc (W.oldNative.time (Fin.last W.oldNative.eventCount)) W.oldNative.horizon) phi)
    (y : (W.oldNative.toHistory.stageAt t).Carrier)
    (hRle : metricScalarAt
      (W.oldNative.toHistory.stageMetric (W.oldNative.toHistory.activeStage t) t) y ≤ L.prepared.Qall)
    (hback : (L.radius / 100) ^ 2 ≤ (t : ℝ))
    (hgradScale : (C.Cgrad : ℝ) * (L.radius / 100) * Real.sqrt L.prepared.Qall ≤ 1 / 4)
    (htimeScale : C.Ctime * (4 * L.prepared.Qall) * (L.radius / 100) ^ 2 ≤ 1 / 2)
    (hpinchScale : (L.radius / 100) ^ 4 *
      (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * (4 * L.prepared.Qall)) ^ 2 ≤ 1)
    (hlarge : ∀ i : Fin W.oldNative.eventCount,
      W.oldNative.time i.succ ∈ Ioc ((t : ℝ) - (L.radius / 100) ^ 2) (t : ℝ) →
      ∀ b : (W.oldNative.toHistory.event i).RetainedBoundaryIndex,
        16 * L.prepared.Qall < ((W.oldNativeRecords i).static b).neck.scale) :
    W.oldNative.toHistory.isParabolicallyRmControlledBall t y (L.radius / 100) := by
  let K := W.oldNative
  let M := L.prepared.Qall
  let b := L.radius / 100
  have hb : 0 < b := div_pos L.radius_pos (by norm_num)
  let u : Icc (0 : ℝ) K.horizon :=
    ⟨(t : ℝ) - b ^ 2, sub_nonneg.mpr hback,
      (sub_le_self _ (sq_nonneg b)).trans t.property.2⟩
  have hut : u ≤ t := sub_le_self _ (sq_nonneg b)
  have hM : 1 ≤ M := by
    apply le_trans ((le_max_left 1 (max L.prepared.qcan L.prepared.qs)).trans
      L.prepared.Qbirth_ge)
    change L.prepared.Qbirth ≤ L.prepared.Qall
    rw [L.prepared.Qall_eq]
    exact le_max_left _ _
  obtain ⟨hslabs, _, hcurrent, hfinal, hpoint⟩ := W.own_threshold_native_certificates t htop
  obtain ⟨s, G, _, _, _, hG, _, _, _, _⟩ :=
    W.oldNative_estimates.exists_outgoingSlab_of_lt_horizon t htop
  have hgradNow : ∀ w, M < G.flow.scalar t w → ∀ v : TangentSpace ThreeSpaceModel w,
      |Perelman.CanonicalNeighborhood.scalarDifferential G.flow t w v| ≤
        C.Cgrad * G.flow.scalar t w * Real.sqrt (G.flow.scalar t w) *
          Real.sqrt ((G.flow.base.metric t).inner w v v) := by
    intro w hw
    have hw' : M < metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage t) t) w := by
      change M < metricScalarAt (G.flow.base.metric t) w at hw
      rwa [hG t] at hw
    change ∀ v : TangentSpace ThreeSpaceModel w,
      |(show ℝ from mfderiv ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt (G.flow.base.metric t)) w v)| ≤
        C.Cgrad * metricScalarAt (G.flow.base.metric t) w *
          Real.sqrt (metricScalarAt (G.flow.base.metric t) w) *
          Real.sqrt ((G.flow.base.metric t).inner w v v)
    rw [hG t]
    exact (hpoint w hw').2
  have hmax : max (G.flow.scalar t y) M = M := by
    apply max_eq_right
    change metricScalarAt (G.flow.base.metric t) y ≤ M
    rw [hG t]
    exact hRle
  have hmaxPos : 0 < max (G.flow.scalar t y) M := by
    rw [hmax]
    exact zero_lt_one.trans_le hM
  have hgradNorm : (C.Cgrad : ℝ) * b * Real.sqrt (max (G.flow.scalar t y) M) ≤ 1 / 4 := by
    rw [hmax]
    exact hgradScale
  have hspace : ∀ x ∈ riemannianBallOf
      (K.toHistory.stageMetric (K.toHistory.activeStage t) t) y b,
      metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage t) t) x ≤ 4 * M := by
    intro x hx
    have hxG : x ∈ riemannianClosedBallOf (G.flow.base.metric t) y b := by
      rw [hG t]
      exact (show riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage t) t) y x <
        ENNReal.ofReal b from hx).le
    have h := G.scalar_le_four_mul_max_of_gradient_bound_at_time_of_max_pos
      hgradNow hmaxPos hgradNorm hxG
    rw [hmax] at h
    change metricScalarAt (G.flow.base.metric t) x ≤ 4 * M at h
    rwa [hG t] at h
  exact K.isParabolicallyRmControlledBall_of_recent_cap_scale_separation
    W.oldNativeRecords hcan hscale hphi hpinch hut hb rfl hlast y
    hslabs hcurrent hfinal (by linarith) (le_refl M) hspace htimeScale hpinchScale hlarge

end DifferentialGeometry.RicciFlow.Surgery
