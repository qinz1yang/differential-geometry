module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecificLimits.Basic
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Topology.MetricSpace.PointSelection

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set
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
theorem exists_spatialPointSelection_riemannian
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete (I := I) g)
    {f : M → ℝ} (hf : Continuous f) (hnonneg : ∀ z, 0 ≤ f z)
    (hunbounded : ¬ BddAbove (Set.range f)) (p : M) :
    let d := fun x y : M => (riemannianEDistOf (I := I) g x y).toReal
    ∃ (x : ℕ → M) (r : ℕ → ℝ),
      (∀ i, 0 < r i ∧ r i ≤ 1 / 2 ∧ 0 < f (x i)) ∧
      Tendsto (fun i => f (x i)) atTop atTop ∧
      Tendsto (fun i => f (x i) * r i ^ 2) atTop atTop ∧
      Tendsto (fun i => d p (x i)) atTop atTop ∧
      Tendsto (fun i => d p (x i) / r i) atTop atTop ∧
      ∀ i z, d z (x i) < r i → f z ≤ 4 * f (x i) := by
  classical
  by_cases hz : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hz
    let : Subsingleton H := I.injective.subsingleton
    let : DiscreteTopology H := inferInstance
    let : DiscreteTopology M := ChartedSpace.discreteTopology H M
    let : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
    apply (hunbounded ?_).elim
    refine ⟨f p, ?_⟩
    rintro b ⟨x, rfl⟩
    exact le_of_eq (congrArg f (Subsingleton.elim x p))
  · let : NeZero (Module.finrank ℝ E) := ⟨hz⟩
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
    let : ProperSpace M := properSpace_riemMetric (I := I) hcomplete.complete g hEnorm
    have hd (a b : M) : dist a b = (riemannianEDistOf (I := I) g a b).toReal := by
      rw [riemMetric_dist_eq (I := I),
        ← riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
    simpa only [hd] using DifferentialGeometry.Topology.exists_pointSelection hf hnonneg hunbounded p

theorem exists_scalarSpatialPointSelection
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete (I := I) g)
    (hnonneg : ∀ z, 0 ≤ metricScalarAt (I := I) g z)
    (hunbounded : ¬ BddAbove (Set.range (metricScalarAt (I := I) g))) (p : M) :
    let d := fun x y : M => (riemannianEDistOf (I := I) g x y).toReal
    ∃ (x : ℕ → M) (r : ℕ → ℝ),
      (∀ i, 0 < r i ∧ r i ≤ 1 / 2 ∧ 0 < metricScalarAt (I := I) g (x i)) ∧
      Tendsto (fun i => metricScalarAt (I := I) g (x i)) atTop atTop ∧
      Tendsto (fun i => metricScalarAt (I := I) g (x i) * r i ^ 2) atTop atTop ∧
      Tendsto (fun i => d p (x i)) atTop atTop ∧
      Tendsto (fun i => d p (x i) / r i) atTop atTop ∧
      ∀ i z, d z (x i) < r i → metricScalarAt (I := I) g z ≤
        4 * metricScalarAt (I := I) g (x i) := by
  classical
  by_cases hz : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hz
    let : Subsingleton H := I.injective.subsingleton
    let : DiscreteTopology H := inferInstance
    let : DiscreteTopology M := ChartedSpace.discreteTopology H M
    let : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
    apply (hunbounded ?_).elim
    refine ⟨metricScalarAt (I := I) g p, ?_⟩
    rintro b ⟨x, rfl⟩
    exact le_of_eq (congrArg (metricScalarAt (I := I) g) (Subsingleton.elim x p))
  · let : NeZero (Module.finrank ℝ E) := ⟨hz⟩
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
    let : ProperSpace M := properSpace_riemMetric (I := I) hcomplete.complete g hEnorm
    have hd (a b : M) : dist a b = (riemannianEDistOf (I := I) g a b).toReal := by
      rw [riemMetric_dist_eq (I := I),
        ← riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
    simpa only [hd] using DifferentialGeometry.Topology.exists_pointSelection
      (metricScalar_smooth (I := I) g).continuous hnonneg hunbounded p

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
