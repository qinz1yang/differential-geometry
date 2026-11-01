import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Adapted
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFaceFunctionsWithCorners

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

structure AdaptedEdgeRimWithLocalCorners (Pr : PreparedGraphManifoldRows W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) where
  edges : EdgeLayer W
  circ : CircleRegion W
  components : EdgeComponentsLink Pr.rows.edge Pr.rows.edgeModels edges
  circle : CircleRestrictionLink Pr.rows.circle circ
  rims : RimChartLayer W edges circ
  labelled : CornerCompatibility Pr edges circ rims
  components_eq : labelled.edgeLink = components
  circle_eq : labelled.circleLink = circle
  product : ∀ h b, RimProductAt (rims.rimChart h b) (edges.handle h) b
  rim_closure_in_safe : ∀ h b,
    closure (rims.rimChart h b).target ⊆ safe.corner (labelled.edgeLink.endOfHandle h b)
  rounding_in_safe :
    Subtype.val '' (circ.proj ⁻¹' symmDiff {c | circ.rounding c ≤ 0} circ.cornerBase) ⊆
      ⋃ e, safe.corner e

theorem AdaptedEdgeRimWithLocalCorners.rim_in_safe {Pr : PreparedGraphManifoldRows W E}
    {safe : ProducerSafeNeighbourhoods Pr.rows} (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (h : Fin A.edges.handleCount) (b : Bool) :
    (A.rims.rimChart h b).target ⊆ safe.corner (A.labelled.edgeLink.endOfHandle h b) :=
  subset_closure.trans (A.rim_closure_in_safe h b)

def AdaptedEdgeRimData.toAdaptedEdgeRim {Pr : Prepared W E} {safe : ProducerSafeNeighbourhoods Pr.rows}
    (A : AdaptedEdgeRimData Pr safe) : AdaptedEdgeRimWithLocalCorners Pr.toGraphManifoldRows safe where
  edges := A.edges
  circ := A.circ
  components := A.components
  circle := A.circle
  rims := A.rims
  labelled := A.labelled.toCornerCompatibility
  components_eq := A.components_eq
  circle_eq := A.circle_eq
  product := A.product
  rim_closure_in_safe := A.rim_closure_in_safe
  rounding_in_safe := A.rounding_in_safe

@[simp] theorem AdaptedEdgeRimData.to_edges {Pr : Prepared W E}
    {safe : ProducerSafeNeighbourhoods Pr.rows} (A : AdaptedEdgeRimData Pr safe) :
    A.toAdaptedEdgeRim.edges = A.edges :=
  rfl

@[simp] theorem AdaptedEdgeRimData.to_circ {Pr : Prepared W E}
    {safe : ProducerSafeNeighbourhoods Pr.rows} (A : AdaptedEdgeRimData Pr safe) :
    A.toAdaptedEdgeRim.circ = A.circ :=
  rfl

theorem AdaptedEdgeRimData.to_rims {Pr : Prepared W E}
    {safe : ProducerSafeNeighbourhoods Pr.rows} (A : AdaptedEdgeRimData Pr safe) :
    A.toAdaptedEdgeRim.rims = A.rims :=
  rfl

theorem AdaptedEdgeRimData.to_labelled {Pr : Prepared W E}
    {safe : ProducerSafeNeighbourhoods Pr.rows} (A : AdaptedEdgeRimData Pr safe) :
    A.toAdaptedEdgeRim.labelled = A.labelled.toCornerCompatibility :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
