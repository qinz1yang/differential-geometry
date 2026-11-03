module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Instances
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
public import DifferentialGeometry.Topology.MetricSpace.Completeness

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

open Bundle
open scoped Manifold ContDiff Bundle Topology

namespace DifferentialGeometry
namespace CheegerGromovCompactness
namespace MetricComplete

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]

omit [CompleteSpace E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem complete_of_lower
    {I : ModelWithCorners Real E H}
    (X : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hX : MetricComplete (I := I) X) :
    letI : TopologicalSpace X.M := X.topology
    letI : ChartedSpace H X.M := X.charted
    letI : IsManifold I ∞ X.M := X.smooth
    letI : IsManifold I 1 X.M :=
      IsManifold.of_le (I := I) (M := X.M) (n := ∞)
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    letI : SigmaCompactSpace X.M := X.sigmaCompact
    letI : T2Space X.M := X.t2
    letI : TopologicalSpace.MetrizableSpace X.M :=
      Manifold.metrizableSpace I X.M
    letI : T3Space X.M := inferInstance
    ∀ (h : SmoothRiemannianMetric I X.M)
      (c : Real) (_ : 0 < c),
      (∀ x v, c * X.metric.inner x v v ≤ h.inner x v v) →
    let Y : PointedRiemannianManifold.{u, uE, uH} (I := I) :=
      { X with metric := h }
    letI : RiemannianBundle (fun x : X.M => TangentSpace I x) :=
      Y.riemBundle (I := I)
    letI : (x : X.M) → InnerProductSpace Real (TangentSpace I x) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : X.M => TangentSpace I x) :=
      Y.riemBundle_cont (I := I)
    letI : EMetricSpace X.M := EMetricSpace.ofRiemannianMetric I X.M
    CompleteSpace X.M := by
  intro h c hc hlower
  let : TopologicalSpace X.M := X.topology
  let : ChartedSpace H X.M := X.charted
  let : IsManifold I ∞ X.M := X.smooth
  let : IsManifold I 1 X.M :=
    IsManifold.of_le (I := I) (M := X.M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : SigmaCompactSpace X.M := X.sigmaCompact
  let : T2Space X.M := X.t2
  let : TopologicalSpace.MetrizableSpace X.M :=
    Manifold.metrizableSpace I X.M
  let : T3Space X.M := inferInstance
  let Y : PointedRiemannianManifold.{u, uE, uH} (I := I) :=
    { X with metric := h }
  let dS : PseudoEMetricSpace X.M := X.emetricSpace.toPseudoEMetricSpace
  let dT : PseudoEMetricSpace X.M := Y.emetricSpace.toPseudoEMetricSpace
  have htop : dS.toUniformSpace.toTopologicalSpace =
      dT.toUniformSpace.toTopologicalSpace := by
    change X.topology = X.topology
    rfl
  have hScomplete : @CompleteSpace X.M dS.toUniformSpace := by
    let : EMetricSpace X.M := X.emetricSpace
    simpa [MetricComplete, dS] using hX
  have hc0 : ENNReal.ofReal (Real.sqrt c) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 hc))
  have hctop : ENNReal.ofReal (Real.sqrt c) ≠ (⊤ : ENNReal) := ENNReal.ofReal_ne_top
  have hdist : ∀ x y : X.M,
      ENNReal.ofReal (Real.sqrt c) * @edist X.M dS.toEDist x y ≤
        @edist X.M dT.toEDist x y := by
    intro x y
    have hlower' : ENNReal.ofReal (Real.sqrt c) *
        riemannianEDistOf (I := I) X.metric x y ≤
        riemannianEDistOf (I := I) h x y := by
      rw [← edistOf_scale (I := I) c hc X.metric x y]
      exact edistOf_mono (I := I) _ _ (by
        intro z v
        simpa only [scaleMetric_inner] using hlower z v) x y
    change ENNReal.ofReal (Real.sqrt c) *
      (letI : EMetricSpace X.M := X.emetricSpace; edist x y) ≤
      (letI : EMetricSpace X.M := Y.emetricSpace; edist x y)
    exact hlower'
  let : @CompleteSpace X.M dS.toUniformSpace := hScomplete
  exact EMetric.completeSpace_of_edist_lower dS dT htop hc0 hctop hdist

end MetricComplete
end CheegerGromovCompactness
end DifferentialGeometry

end
