module

public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDefs
public import DifferentialGeometry.Geometry.Metric.Convergence.EndRayCompactBalls

public section

set_option autoImplicit false
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Topology.Homotopy.LoopModel
universe u
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem NormalizedSequence.basepoint_distance_and_compact_ball_on_affine_endRay
    {eps kappa sigma : ℝ} {pinching : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma pinching)
    (Q : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (hconnected : ConnectedSpace Q.M)
    (chi : ℕ → ℕ) (F : Convergence.PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) Q chi)
    (C : Convergence.MetricConvergenceData F)
    (href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric)
    (L : ℝ)
    (hcapture : ∀ A : ℝ, A < L → ∃ K : Set Q.M, IsCompact K ∧ ∀ᶠ i in atTop,
      riemannianBallOf ((X.term (chi i)).S.metric 0) (X.term (chi i)).basepoint A ⊆ F.map i '' K)
    (gamma : ∀ i, ℝ → (X.term (chi i)).M) (length start : ℕ → ℝ) (ell : ℝ)
    (hstart : ∀ i, start i ∈ Icc 0 (length i))
    (hzero : ∀ i, gamma i 0 = (X.term (chi i)).basepoint)
    (hsegment : ∀ i, ∀ s ∈ Icc 0 (length i), ∀ t ∈ Icc 0 (length i),
      DifferentialGeometry.Geometry.Neck.metricDistance ((X.term (chi i)).S.metric 0) (gamma i s) (gamma i t) = |s - t|)
    (hlen : Tendsto length atTop (𝓝 L))
    (htail : Tendsto (fun i => length i - start i) atTop (𝓝 ell)) :
    letI := hconnected
    letI : RiemannianBundle (fun x : Q.M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := Q.riemBundle
    letI : IsContinuousRiemannianBundle ThreeSpace (fun x : Q.M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := Q.riemBundle_cont
    letI : TopologicalSpace.MetrizableSpace Q.M := Manifold.metrizableSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q.M
    letI : T3Space Q.M := inferInstance
    letI : MetricSpace Q.M := DifferentialGeometry.Geometry.Comparison.HopfRinow.riemMetricSpace (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    ∀ (E : UniformSpace.Completion Q.M) (ray : Geometry.EndRay E), ray.length = ell →
      (∀ r : ℝ, r < ell → TendstoUniformlyOn
        (fun i (s : Ico 0 ell) => (F.partialDiffeomorph i).symm
          (gamma i (start i + (length i - start i) * s / ell)))
        (fun s : Ico 0 ell => ray.point (ell - s)) atTop {s | (s : ℝ) ≤ r}) →
      ∀ s ∈ Ioo 0 ell,
        DifferentialGeometry.Geometry.Neck.metricDistance Q.metric Q.basepoint (ray.point s) = L - s ∧
        ∀ r : ℝ, r < s → IsCompact (riemannianClosedBallOf Q.metric (ray.point s) r) := by
  intro E ray hray huniform s hs
  let : ConnectedSpace Q.M := hconnected
  let : RiemannianBundle (fun x : Q.M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := Q.riemBundle
  let : IsContinuousRiemannianBundle ThreeSpace (fun x : Q.M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := Q.riemBundle_cont
  let : TopologicalSpace.MetrizableSpace Q.M := Manifold.metrizableSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q.M
  let : T3Space Q.M := inferInstance
  let : MetricSpace Q.M := DifferentialGeometry.Geometry.Comparison.HopfRinow.riemMetricSpace (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
  let ray' : DifferentialGeometry.Geometry.Metric.Convergence.LimitRay Q :=
    { length := ell, length_pos := by rw [← hray]; exact ray.length_pos, point := ray.point }
  have hray' : DifferentialGeometry.Geometry.Metric.Convergence.IsLimitRay
      F gamma length start ray' ell := ⟨rfl, by
    intro s hs
    have ht : ell - s ∈ Ico 0 ell := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hh := (huniform (ell - s) (by linarith [hs.1])).tendsto_at
      (show (⟨ell - s, ht⟩ : Ico 0 ell) ∈ {q : Ico 0 ell | (q : ℝ) ≤ ell - s} from by simp)
    simpa only [ray', sub_sub_cancel] using hh⟩
  have h := DifferentialGeometry.Geometry.Metric.Convergence.endRay_basepoint_distance_and_compact_ball
    (X := X.toFlowSequence.atTime 0) (P := Q) F C href
    (fun i => X.connected (chi i)) gamma length start ray' hstart hzero
    (fun i s hs t ht => hsegment i s hs t ht)
    hlen htail hray' (fun A hA => hcapture A hA) hs
  refine ⟨?_, ?_⟩
  · simpa only [DifferentialGeometry.Geometry.Neck.metricDistance, ray'] using h.1
  · simpa only [ray'] using h.2

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
