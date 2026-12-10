module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.Defs
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.ThreeManifold.EventData
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

private def overlapCastPoint {P Q : OrientedThreeStage.{u}}
    (h : P = Q) (x : P.Carrier) : Q.Carrier := h ▸ x

private theorem overlapCastPoint_heq {P Q : OrientedThreeStage.{u}}
    (h : P = Q) (x : P.Carrier) : HEq (overlapCastPoint h x) x := by
  cases h
  exact HEq.rfl

theorem overlap_spatialWitness_transport {P Q : OrientedThreeStage.{u}}
    (h : P = Q) {g : P.Metric} {g' : Q.Metric} (hg : HEq g g')
    {x : P.Carrier} {y : Q.Carrier} (hx : HEq x y)
    {ε C1 C2 : ℝ} (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ε C1 C2 x)
    (hW : W.capTubeHasNeckChart ε) :
    ∃ W' : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g' ε C1 C2 y,
      W'.capTubeHasNeckChart ε ∧ HEq W' W := by
  cases h
  cases eq_of_heq hg
  cases eq_of_heq hx
  exact ⟨W, hW, HEq.rfl⟩

end DifferentialGeometry.RicciFlow.Surgery
