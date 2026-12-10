module

public import DifferentialGeometry.Geometry.Exponential.Flat.ExpCovering
public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.Defs
public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.FlatUniversalCover
public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Exponential.Flat

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private instance finrankTorusModelNeZero : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :=
  ⟨by simp⟩

def TorusSyn : Type := Topology.Torus

instance : TopologicalSpace TorusSyn := inferInstanceAs (TopologicalSpace Topology.Torus)
instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) TorusSyn :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) Topology.Torus)
instance : IsManifold torusModel ∞ TorusSyn := inferInstanceAs (IsManifold torusModel ∞ Topology.Torus)
instance : T2Space TorusSyn := inferInstanceAs (T2Space Topology.Torus)
instance : CompactSpace TorusSyn := inferInstanceAs (CompactSpace Topology.Torus)
instance : ConnectedSpace TorusSyn := inferInstanceAs (ConnectedSpace Topology.Torus)
instance : SigmaCompactSpace TorusSyn := inferInstanceAs (SigmaCompactSpace Topology.Torus)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_flat_cover_torus (C : HyperbolicCusp) :
    ∃ cov : E2 → Topology.Torus, IsLocalDiffeomorph 𝓘(ℝ, E2) torusModel ∞ cov ∧ IsCoveringMap cov ∧
      Function.Surjective cov ∧
      ∀ (x v w : E2), C.torusMetric.inner (cov x) (mfderiv 𝓘(ℝ, E2) torusModel cov x v)
        (mfderiv 𝓘(ℝ, E2) torusModel cov x w) = inner ℝ v w := by
  let h : SmoothRiemannianMetric torusModel TorusSyn := C.torusMetric
  let : IsManifold torusModel 1 TorusSyn :=
    IsManifold.of_le (I := torusModel) (M := TorusSyn) (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace TorusSyn := Manifold.metrizableSpace torusModel TorusSyn
  let : T3Space TorusSyn := inferInstance
  let : RiemannianBundle (fun x : TorusSyn => TangentSpace torusModel x) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (fun x : TorusSyn => TangentSpace torusModel x) :=
    ⟨⟨h.inner, h.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace TorusSyn := EMetricSpace.ofRiemannianMetric torusModel TorusSyn
  let : CompleteSpace TorusSyn := (RiemannianMetricComplete.of_compact h).complete
  have hEg : IsMetricNorm (I := torusModel) (M := TorusSyn) h := fun z v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := torusModel) h z v
  exact DifferentialGeometry.Geometry.Exponential.Flat.exists_flat_cover_metric
    (I := torusModel) (M := TorusSyn) (n := 2)
    (by simp) h hEg (HyperbolicCusp.torus_riemannOp_eq_zero C)

end DifferentialGeometry.Geometry.Exponential.Flat
