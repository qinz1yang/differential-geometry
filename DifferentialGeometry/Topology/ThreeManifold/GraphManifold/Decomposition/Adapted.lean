module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Corners
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Faces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

structure SafeNeighbourhoods (Rw : Rows W E) where
  shared : Rw.SharedFace → TopologicalSpace.Opens W.Carrier
  shared_safe : SharedSafe Rw shared
  cornerBase : Rw.edge.EdgeEnd → TopologicalSpace.Opens Rw.circle.Base
  cornerBase_sub : ∀ e, (cornerBase e : Set Rw.circle.Base) ⊆ Rw.labelledTubes.base e
  rimBase_mem : ∀ e, Rw.junctions.rimBase e.1 ∈ cornerBase e
  corner_closure_disjoint : Pairwise fun e e' =>
    Disjoint (closure (Rw.circle.tube (cornerBase e))) (closure (Rw.circle.tube (cornerBase e')))
  corner_off_external : ∀ e i,
    Disjoint (closure (Rw.circle.tube (cornerBase e))) (E.collar i).target
  corner_off_shared : ∀ e σ,
    Disjoint (closure (Rw.circle.tube (cornerBase e))) (closure (shared σ : Set W.Carrier))

def SafeNeighbourhoods.corner {Rw : Rows W E} (safe : SafeNeighbourhoods Rw)
    (e : Rw.edge.EdgeEnd) : Set W.Carrier :=
  Rw.circle.tube (safe.cornerBase e)

structure AdaptedEdgeRimData (Pr : Prepared W E)
    (safe : SafeNeighbourhoods Pr.rows) where
  edges : EdgeLayer W
  circ : CircleRegion W
  components : EdgeComponentsLink Pr.rows.edge Pr.rows.edgeModels edges
  circle : CircleRestrictionLink Pr.rows.circle circ
  rims : RimChartLayer W edges circ
  labelled : LabelledCornerCompatibility Pr edges circ rims
  components_eq : labelled.edgeLink = components
  circle_eq : labelled.circleLink = circle
  product : ∀ h b, RimProductAt (rims.rimChart h b) (edges.handle h) b
  rim_closure_in_safe : ∀ h b,
    closure (rims.rimChart h b).target ⊆ safe.corner (labelled.edgeLink.endOfHandle h b)
  rounding_in_safe :
    Subtype.val '' (circ.proj ⁻¹' symmDiff {c | circ.rounding c ≤ 0} circ.cornerBase) ⊆
      ⋃ e, safe.corner e

theorem AdaptedEdgeRimData.rim_in_safe {Pr : Prepared W E}
    {safe : SafeNeighbourhoods Pr.rows} (A : AdaptedEdgeRimData Pr safe)
    (h : Fin A.edges.handleCount) (b : Bool) :
    (A.rims.rimChart h b).target ⊆ safe.corner (A.labelled.edgeLink.endOfHandle h b) :=
  subset_closure.trans (A.rim_closure_in_safe h b)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
