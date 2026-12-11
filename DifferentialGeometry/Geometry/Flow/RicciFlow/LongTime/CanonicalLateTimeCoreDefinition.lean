module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCore

@[expose] public section


set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def CanonicalLateTimeCore
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (ε C1 C2 : ℝ) (Ctime : ℝ≥0) : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ K1 T : ℝ, 0 < K1 ∧ 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory
      ∀ (t : Icc (0 : ℝ) H.horizon)
        (p : (H.stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) →
        2 * r ^ 2 < (t : ℝ) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ y ∈ riemannianBallOf
            (H.stageMetric (H.activeStage t) t) p (A * r),
          K1 * (r ^ 2)⁻¹ ≤
            metricScalarAt (H.stageMetric (H.activeStage t) t) y →
          H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime t y

theorem canonicalLateCore_of_timeCore {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    (h : CanonicalLateTimeCore F ε C1 C2 Ctime) : CanonicalLateCore F ε C1 C2 := by
  intro A hA
  obtain ⟨K1, T, hK1, hT, hB⟩ := h A hA
  exact ⟨K1, T, hK1, hT, fun n t p r hTt ht hs hv y hy hK => (hB n t p r hTt ht hs hv y hy hK).1⟩

theorem largerBallCanonicalLateSupply_of_timeCore {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    (h : CanonicalLateTimeCore F ε C1 C2 Ctime) :
    largerBallCanonicalLateSupply F ε C1 C2 :=
  canonicalLateCore_iff_largerBallCanonicalLateSupply.mp (canonicalLateCore_of_timeCore h)

end DifferentialGeometry.RicciFlow.LongTime
