module

public import DifferentialGeometry.Topology.Manifold.ClosedOriented
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RegularSublevelAtlas
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable (W : CompactCarrier.{u}) (h : W.model.boundary W.Carrier = ∅)

@[reducible]
def boundaryEmptyChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W.Carrier :=
  haveI : BoundarylessManifold W.model W.Carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty h
  DifferentialGeometry.Manifold.interiorChartedSpace W.model ∞

theorem boundaryEmptyIsManifold :
    letI := boundaryEmptyChartedSpace W h
    IsManifold (𝓡 3) ∞ W.Carrier := by
  have : BoundarylessManifold W.model W.Carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty h
  exact DifferentialGeometry.Manifold.interiorIsManifold W.model ∞

def boundaryEmptyDiffeomorph :
    letI := boundaryEmptyChartedSpace W h
    W.Carrier ≃ₘ⟮W.model, 𝓡 3⟯ W.Carrier := by
  haveI : BoundarylessManifold W.model W.Carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty h
  exact DifferentialGeometry.Manifold.interiorAtlasDiffeomorph W.model ∞

theorem boundaryEmptyDiffeomorph_apply (x : W.Carrier) :
    boundaryEmptyDiffeomorph W h x = x := rfl

theorem boundaryEmptyDiffeomorph_symm_apply (x : W.Carrier) :
    letI := boundaryEmptyChartedSpace W h
    (boundaryEmptyDiffeomorph W h).symm x = x := rfl

def boundaryEmptyOrientation :
    letI := boundaryEmptyChartedSpace W h
    haveI := boundaryEmptyIsManifold W h
    ManifoldOrientation (𝓡 3) W.Carrier 3 :=
  letI := boundaryEmptyChartedSpace W h
  haveI := boundaryEmptyIsManifold W h
  DifferentialGeometry.Topology.Manifold.manifoldOrientationPullback (𝓡 3) W.model
    finrank_euclideanSpace_fin (boundaryEmptyDiffeomorph W h).symm
    (boundaryEmptyDiffeomorph W h).symm.contMDiff
    (fun x => by
      exact ((boundaryEmptyDiffeomorph W h).symm.mfderivToContinuousLinearEquiv
        (by simp) x).bijective) W.orientation

theorem boundaryEmptyDiffeomorph_symm_preservesOrientation :
    letI := boundaryEmptyChartedSpace W h
    haveI := boundaryEmptyIsManifold W h
    (boundaryEmptyDiffeomorph W h).symm.preservesOrientation (boundaryEmptyOrientation W h)
      W.orientation := by
  let _ := boundaryEmptyChartedSpace W h
  have _ := boundaryEmptyIsManifold W h
  intro x
  have hx := DifferentialGeometry.Topology.Manifold.orientation_map_manifoldOrientationPullback
    (𝓡 3) W.model finrank_euclideanSpace_fin (boundaryEmptyDiffeomorph W h).symm
    (boundaryEmptyDiffeomorph W h).symm.contMDiff
    (fun x => ((boundaryEmptyDiffeomorph W h).symm.mfderivToContinuousLinearEquiv
      (by simp) x).bijective) W.orientation x
  refine Eq.trans ?_ hx
  exact congrArg (fun L => Orientation.map (Fin 3) L ((boundaryEmptyOrientation W h).orientation x))
    (LinearEquiv.ext fun v => rfl)

def boundaryEmptyClosedModel [ConnectedSpace W.Carrier] : ConnectedClosedOrientedManifold.{u} 3 :=
  letI := boundaryEmptyChartedSpace W h
  { Carrier := W.Carrier
    smooth := boundaryEmptyIsManifold W h
    orientation := boundaryEmptyOrientation W h }

def boundaryEmptyClosedDiffeomorph [ConnectedSpace W.Carrier] :
    W.Carrier ≃ₘ⟮W.model, 𝓡 3⟯ (boundaryEmptyClosedModel W h).Carrier :=
  boundaryEmptyDiffeomorph W h

theorem boundaryEmptyClosedDiffeomorph_apply [ConnectedSpace W.Carrier] (x : W.Carrier) :
    boundaryEmptyClosedDiffeomorph W h x = x := rfl

theorem boundaryEmptyClosedDiffeomorph_preservesOrientation [ConnectedSpace W.Carrier] :
    (boundaryEmptyClosedDiffeomorph W h).preservesOrientation W.orientation
      (boundaryEmptyClosedModel W h).orientation := by
  let _ := boundaryEmptyChartedSpace W h
  have _ := boundaryEmptyIsManifold W h
  change (boundaryEmptyDiffeomorph W h).preservesOrientation W.orientation
    (boundaryEmptyOrientation W h)
  have h' := Diffeomorph.preservesOrientation_symm
    (boundaryEmptyDiffeomorph_symm_preservesOrientation W h)
  have he : (boundaryEmptyDiffeomorph W h).symm.symm = boundaryEmptyDiffeomorph W h := by
    ext x
    rfl
  rw [he] at h'
  exact h'

theorem exists_closedModel_of_boundary_eq_empty (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (h : W.model.boundary W.Carrier = ∅) :
    ∃ (Q : ConnectedClosedOrientedManifold.{u} 3) (e : W.Carrier ≃ₘ⟮W.model, 𝓡 3⟯ Q.Carrier),
      e.preservesOrientation W.orientation Q.orientation :=
  ⟨boundaryEmptyClosedModel W h, boundaryEmptyClosedDiffeomorph W h,
    boundaryEmptyClosedDiffeomorph_preservesOrientation W h⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
