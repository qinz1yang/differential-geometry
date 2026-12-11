module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.AdaptedEdgeRim
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialEdgeRegistry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Adapted
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialPreparedRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SublevelPieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialFaceLayer
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeRimSurjective
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainWitness
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleSlimRatioSets

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
local instance radialEdgeLinkCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance
local instance radialEdgeLink_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def radialEdgeLayer : EdgeLayer carrier where
  handleCount := 0
  handle i := i.elim0
  edgeCircleCount := 1
  edgeCircle _ := radialEdgeCircle

theorem radialEdgeCircle_proj (q : radialEdgeSet) :
    ∃ hx : edgeToCarrier q ∈ RadialEdgeBundle.radialEdgeBundle.source,
      RadialEdgeBundle.radialEdgeBundle.proj ⟨edgeToCarrier q, hx⟩ = radialEdgeProjection q :=
  ⟨(sub_nonpos.mp q.property).trans_lt (by norm_num : -(3 / 4 : ℝ) < 0), RadialEdgeBundle.edgeLongitude_core q⟩

theorem radialEdgeCircle_disk (c : Circle) :
    edgeToCarrier '' {q | radialEdgeProjection q = c} = RadialEdgeBundle.radialEdgeBundle.disk c := by
  ext p
  constructor
  · rintro ⟨q, hc, rfl⟩
    obtain ⟨hs, he⟩ := radialEdgeCircle_proj q
    exact ⟨⟨edgeToCarrier q, hs⟩, ⟨he.trans hc, sub_nonpos.mp q.property⟩, rfl⟩
  · rintro ⟨q, ⟨hc, hh⟩, rfl⟩
    have hq : q.val ∈ range edgeToCarrier := by
      rw [edgeToCarrier_range]
      exact hh
    obtain ⟨r, hr⟩ := hq
    exact ⟨r, (RadialEdgeBundle.edgeLongitude_core r).symm.trans ((congrArg RadialEdgeBundle.edgeLongitude hr).trans hc), hr⟩

theorem radialEdgeCircle_rim (c : Circle) :
    edgeToCarrier '' {q | radialEdgeProjection q = c ∧ (𝓡∂ 3).IsBoundaryPoint q} =
      RadialEdgeBundle.radialEdgeBundle.rim c := by
  ext p
  constructor
  · rintro ⟨q, ⟨hc, hb⟩, rfl⟩
    obtain ⟨hs, he⟩ := radialEdgeCircle_proj q
    exact ⟨⟨edgeToCarrier q, hs⟩, ⟨he.trans hc, radialEdge_boundary_iff.mp hb⟩, rfl⟩
  · rintro ⟨q, ⟨hc, hh⟩, rfl⟩
    have hq : q.val ∈ range edgeToCarrier := by
      rw [edgeToCarrier_range]
      exact hh.le
    obtain ⟨r, hr⟩ := hq
    refine ⟨r, ⟨(RadialEdgeBundle.edgeLongitude_core r).symm.trans ((congrArg RadialEdgeBundle.edgeLongitude hr).trans hc), ?_⟩, hr⟩
    apply radialEdge_boundary_iff.mpr
    change height (edgeToCarrier r) = -(3 / 4 : ℝ)
    exact (congrArg height hr).trans hh

def radialEdgeComponentsLink :
    EdgeComponentsLink RadialEdgeBundle.radialEdgeBundle radialEdgeComponentModels radialEdgeLayer where
  handleEquiv := Equiv.refl (Fin 0)
  circleEquiv := Equiv.refl (Fin 1)
  handle_whole i := i.elim0
  circle_whole _ := by rw [radialWholeComponent]; exact edgeToCarrier_range
  handle_proj i := i.elim0
  handle_disk i := i.elim0
  handle_rim i := i.elim0
  circle_proj _ := radialEdgeCircle_proj
  circle_disk _ := radialEdgeCircle_disk
  circle_rim _ := radialEdgeCircle_rim

def radialRims : RimChartLayer carrier radialEdgeLayer radialCircleRegion where
  handleCorner h := Fin.elim0 h
  handleCorner_bijective := by
    constructor
    · intro a
      exact Fin.elim0 a.1
    · intro k
      exact Fin.elim0 k
  rimChart h := Fin.elim0 h
  rim_source h := Fin.elim0 h
  rim_proj h := Fin.elim0 h
  rim_label h := Fin.elim0 h
  rim_disjoint h := Fin.elim0 h

def radialGlobalFaceLink : GlobalFaceLinkWithCorners radialPrepared.globalFaces radialCircleRegion
    radialCircleRestriction where
  range_subset := fun _ _ => mem_univ _
  faceIndex := Equiv.refl (Fin 2)
  defining_eq _ _ := rfl

def radialLabelledCompatibility : CornerCompatibility radialPrepared radialEdgeLayer
    radialCircleRegion radialRims where
  edgeLink := radialEdgeComponentsLink
  circleLink := radialCircleRestriction
  globalFaces := radialGlobalFaceLink
  endOfCorner := by
    change Fin 0 ≃ radialRows.edge.EdgeEnd
    exact Equiv.equivOfIsEmpty _ _
  corner_center k := Fin.elim0 k
  handleEnd_eq_endOfCorner h := Fin.elim0 h
  first_label h := Fin.elim0 h
  second_label h := Fin.elim0 h
  height_eq h := Fin.elim0 h
  horizontal_eq h := Fin.elim0 h
  target_full h := Fin.elim0 h
  target_in_raw_tube h := Fin.elim0 h

theorem radial_rim_product : ∀ h b,
    RimProductAt (radialRims.rimChart h b) (radialEdgeLayer.handle h) b :=
  fun h => Fin.elim0 h

def radialAdapted : AdaptedEdgeRimWithLocalCorners radialPrepared radialSafe where
  edges := radialEdgeLayer
  circ := radialCircleRegion
  components := radialEdgeComponentsLink
  circle := radialCircleRestriction
  rims := radialRims
  labelled := radialLabelledCompatibility
  components_eq := rfl
  circle_eq := rfl
  product := radial_rim_product
  rim_closure_in_safe h := Fin.elim0 h
  rounding_in_safe := by
    change Subtype.val '' (radialCircleProjection ⁻¹'
      symmDiff {b | radialCircleRounding b ≤ 0} radialCircleCornerBase) ⊆ _
    have h : symmDiff {b | radialCircleRounding b ≤ 0} radialCircleCornerBase = ∅ := by
      rw [radialCircleRounding_sublevel, symmDiff_self]
      rfl
    rw [h, preimage_empty, image_empty]
    exact empty_subset _

def radialHandleEnds : HandleEndLayer carrier radialVertices radialEdgeLayer radialFaces where
  handleEnd := fun h => Fin.elim0 h
  handleFace := fun h => Fin.elim0 h
  handleFace_owner := fun h => Fin.elim0 h
  handleFace_kind := fun h => Fin.elim0 h
  handleEnd_face := fun h => Fin.elim0 h
  endDisk_disjoint := fun h => Fin.elim0 h

theorem radial_rimRegionLayer : RimRegionLayer carrier radialVertices radialEdgeLayer
    radialCircleRegion radialHandleEnds radialRims where
  rim_vertex := fun h => Fin.elim0 h
  rim_handle := fun h => Fin.elim0 h
  rim_region := fun h => Fin.elim0 h

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
