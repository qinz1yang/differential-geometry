module

public import DifferentialGeometry.Geometry.Exponential.Flat.ExpCovering
public import DifferentialGeometry.Geometry.Hyperbolic.Cusp
public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.FlatSurface

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private instance finrankTorusModelNeZero : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :=
  ⟨by simp⟩

theorem torus_riemannOp_eq_zero (C : HyperbolicCusp) (x : Topology.Torus)
    (X Y Z : TangentSpace torusModel x) :
    riemannOp (leviCivitaConnection (I := torusModel) C.torusMetric) x X Y Z = 0 := by
  have hsec : DifferentialGeometry.Geometry.HasConstantSectionalCurvature C.torusMetric (0 : ℝ) := by
    intro p v w _
    exact sectionalCurvature_eq_zero_of_metricRm04StandardAt_eq_zero C.torusMetric p v w
      (C.torus_flat p v w)
  have hEq :
      riemannOp (leviCivitaConnection (I := torusModel) C.torusMetric) x X Y Z =
        (0 : ℝ) • (C.torusMetric.inner x Y Z • X - C.torusMetric.inner x X Z • Y) :=
    DifferentialGeometry.Geometry.riemannOp_eq_smul_of_hasConstantSectionalCurvature
      hsec x X Y Z
  rw [hEq, zero_smul]

def TorusSyn : Type := Topology.Torus

instance : TopologicalSpace TorusSyn := inferInstanceAs (TopologicalSpace Topology.Torus)
instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) TorusSyn :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) Topology.Torus)
instance : IsManifold torusModel ∞ TorusSyn := inferInstanceAs (IsManifold torusModel ∞ Topology.Torus)
instance : T2Space TorusSyn := inferInstanceAs (T2Space Topology.Torus)
instance : CompactSpace TorusSyn := inferInstanceAs (CompactSpace Topology.Torus)
instance : ConnectedSpace TorusSyn := inferInstanceAs (ConnectedSpace Topology.Torus)
instance : SigmaCompactSpace TorusSyn := inferInstanceAs (SigmaCompactSpace Topology.Torus)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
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
  exact DifferentialGeometry.Geometry.Riemannian.Exponential.exists_flat_cover_metric
    (I := torusModel) (M := TorusSyn) (n := 2)
    (by simp) h hEg (torus_riemannOp_eq_zero C)

end DifferentialGeometry.Geometry.FlatSurface
