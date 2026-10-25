import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Linearity
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
import DifferentialGeometry.Geometry.Curvature.Components.LocalFrame
import DifferentialGeometry.Geometry.Curvature.Components.RicciIdentity
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Exponential.RadialGeodesic
import DifferentialGeometry.Topology.MetricSpace.SpatialPointSelection
import DifferentialGeometry.Topology.Metric.PointSelection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set
open scoped _root_.Topology

section ProperMetric

variable {X : Type*} [MetricSpace X] [ProperSpace X]

end ProperMetric

open Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [CompleteSpace E] in
theorem exists_anchoredSpatialPointSelection_riemannian
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete (I := I) g)
    {f : M → ℝ} (hf : Continuous f) (p : M) {D : ℝ} (hD : 0 ≤ D)
    (q : M) (hq : (riemannianEDistOf (I := I) g p q).toReal < D) (hfq : 0 < f q) :
    let d := fun x y : M => (riemannianEDistOf (I := I) g x y).toReal
    ∃ w : M,
      let sigma := D + 1 - d p w
      let s := (1 - 1 / Real.sqrt 2) * sigma
      d p w < D + 1 ∧ 0 < sigma ∧ 0 < s ∧ 0 < f w ∧
        (1 - 1 / Real.sqrt 2) ^ 2 * f q ≤ f w * s ^ 2 ∧
        ∀ z : M, riemannianEDistOf (I := I) g w z < ENNReal.ofReal s →
          f z ≤ 2 * f w := by
  classical
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g := fun x v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  let : MetricSpace M := riemMetricSpace (I := I) (M := M)
  let : ProperSpace M := by
    by_cases hz : Module.finrank ℝ E = 0
    · let : Subsingleton E := Module.finrank_zero_iff.mp hz
      let : Subsingleton H := I.injective.subsingleton
      let : DiscreteTopology H := inferInstance
      let : DiscreteTopology M := ChartedSpace.discreteTopology H M
      let : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
      infer_instance
    · let : NeZero (Module.finrank ℝ E) := ⟨hz⟩
      exact properSpace_riemMetric (I := I) hcomplete.complete g hEnorm
  have hd (a b : M) : dist a b = (riemannianEDistOf (I := I) g a b).toReal := by
    rw [riemMetric_dist_eq (I := I),
      ← riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
  have hqMetric : dist p q < D := by simpa only [hd] using hq
  obtain ⟨w, hw, hsigma, hs, hfw, hweight, hcontrol⟩ :=
    DifferentialGeometry.Topology.PointSelection.exists_continuous_ball_growth_le_two
      f hf p q hD hqMetric hfq
  refine ⟨w, ?_, ?_, ?_, hfw, ?_, ?_⟩
  · simpa only [hd] using hw
  · simpa only [hd] using hsigma
  · simpa only [hd] using hs
  · simpa only [hd] using hweight
  · intro z hz
    apply hcontrol z
    simpa only [hd] using ENNReal.toReal_lt_of_lt_ofReal hz

theorem exists_anchoredScalarSpatialPointSelection
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete (I := I) g)
    (p : M) {D : ℝ} (hD : 0 ≤ D) (q : M)
    (hq : (riemannianEDistOf (I := I) g p q).toReal < D)
    (hRq : 0 < metricScalarAt (I := I) g q) :
    let d := fun x y : M => (riemannianEDistOf (I := I) g x y).toReal
    ∃ w : M,
      let sigma := D + 1 - d p w
      let s := (1 - 1 / Real.sqrt 2) * sigma
      d p w < D + 1 ∧ 0 < sigma ∧ 0 < s ∧ 0 < metricScalarAt (I := I) g w ∧
        (1 - 1 / Real.sqrt 2) ^ 2 * metricScalarAt (I := I) g q ≤
          metricScalarAt (I := I) g w * s ^ 2 ∧
        ∀ z : M, riemannianEDistOf (I := I) g w z < ENNReal.ofReal s →
          metricScalarAt (I := I) g z ≤ 2 * metricScalarAt (I := I) g w := by
  exact exists_anchoredSpatialPointSelection_riemannian g hcomplete
    (metricScalar_smooth (I := I) g).continuous p hD q hq hRq

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
