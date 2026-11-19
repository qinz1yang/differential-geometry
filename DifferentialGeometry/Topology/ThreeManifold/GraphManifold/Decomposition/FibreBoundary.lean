module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
public import DifferentialGeometry.Topology.Fibration.Boundary
public import DifferentialGeometry.Analysis.Calculus.LipschitzFamily
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Analysis.Real.PlatonicReciprocals
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Fibration
  DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleFibration

variable {C : CompactCarrier.{u}} {U : TopologicalSpace.Opens C.Carrier}
    (F : CircleFibration C U)

theorem boundaryPoint_iff_projection (x : U) :
    C.model.IsBoundaryPoint x.val ↔
      (SurfaceModel.model F.base.kind).IsBoundaryPoint (F.projection x) :=
  (C.model.isBoundaryPoint_iff_isBoundaryPoint_val (u := U) (x := x)).symm.trans
    (isBoundaryPoint_iff_isBoundaryPoint_projection (IE := C.model)
      (IB := SurfaceModel.model F.base.kind) (IF := 𝓡 1)
      (E := U) (B := F.base.Carrier) (π := F.projection)
      (V := F.neighborhood (F.projection x)) (Φ := F.trivialization (F.projection x))
      (F.projection_trivialization (F.projection x)) (F.mem_neighborhood (F.projection x)))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleFibration
