module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}

abbrev Rows.CircleFace (Rw : Rows W E) : Type u :=
  CircleFaceLabel Rw.slim.ResidualFace Rw.edge.EdgeBaseComponent

def Rows.baseTrace (Rw : Rows W E) (f : Rw.CircleFace) : Set Rw.circle.Base :=
  {c | c ∈ Rw.circle.cbase ∧ Rw.circle.fibre c ⊆ circleFaceSet Rw.slim Rw.edge f}

structure GlobalFaceFunctions (Rw : Rows W E) where
  base : TopologicalSpace.Opens Rw.circle.Base
  cbase_subset : Rw.circle.cbase ⊆ base
  Face : Type u
  finite : Finite Face
  actualFace : Face ≃ Rw.CircleFace
  fn : Face → Rw.circle.Base → ℝ
  smooth : ∀ f, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fn f) base
  zero_regular : ∀ f, ∀ c ∈ base, fn f c = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fn f) c ≠ 0
  base_eq : Rw.circle.cbase = {c | c ∈ base ∧ ∀ f, fn f c ≤ 0}
  face_eq : ∀ f, {c | c ∈ Rw.circle.cbase ∧ fn f c = 0} = Rw.baseTrace (actualFace f)
  depth_le_two : ∀ c ∈ base, Set.ncard {f | fn f c = 0} ≤ 2
  double_independent : ∀ c ∈ base, ∀ f f', f ≠ f' → fn f c = 0 → fn f' c = 0 →
    Surjective fun w : TangentSpace (𝓡 2) c =>
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fn f) c w, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fn f') c w)
  double_registered : ∀ c ∈ base, ∀ f f', f ≠ f' → fn f c = 0 → fn f' c = 0 →
    ∃ e : Rw.edge.EdgeEnd, c = Rw.junctions.rimBase e.1 ∧
      ((actualFace f = .vertical e.component ∧
          actualFace f' = .horizontal (Rw.junctions.horizontal e)) ∨
        (actualFace f = .horizontal (Rw.junctions.horizontal e) ∧
          actualFace f' = .vertical e.component)) ∧
      ∀ f'', f'' ≠ f → f'' ≠ f' → fn f'' c < 0
  canonical_near_corner : ∀ (e : Rw.edge.EdgeEnd) c, c ∈ Rw.labelledTubes.base e →
    fn (actualFace.symm (.vertical e.component)) c = -(Rw.labelledTubes.chart e c).1 ∧
      fn (actualFace.symm (.horizontal (Rw.junctions.horizontal e))) c =
        -(Rw.labelledTubes.chart e c).2

structure Prepared (W : CompactCarrier.{u}) {n : ℕ} (E : Geometrization.GraphPresentation.BoundaryTori W n) where
  rows : Rows W E
  globalFaces : GlobalFaceFunctions rows

structure CircleRestrictionLink (R : CircleBundle W) (circ : CircleRegion W) where
  region_eq : circ.region = R.region
  ι : circ.Base → R.Base
  ι_isOpenEmbedding : Topology.IsOpenEmbedding ι
  ι_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ ι
  ι_mfderiv : ∀ c, Bijective (mfderiv (𝓡 2) (𝓡 2) ι c)
  domain_eq : (circ.domain : Set W.Carrier) =
    Subtype.val '' {x : R.domain | R.proj x ∈ range ι}
  proj_eq : ∀ x : circ.domain, ∃ hx : (x : W.Carrier) ∈ R.domain,
    R.proj ⟨x, hx⟩ = ι (circ.proj x)

structure GlobalFaceLink {Rw : Rows W E} (GF : GlobalFaceFunctions Rw)
    (circ : CircleRegion W) (L : CircleRestrictionLink Rw.circle circ) where
  range_subset : range L.ι ⊆ GF.base
  faceIndex : Fin circ.definingCount ≃ GF.Face
  defining_eq : ∀ i c, circ.defining i c = GF.fn (faceIndex i) (L.ι c)

def GlobalFaceLink.faceOfDefining {Rw : Rows W E} {GF : GlobalFaceFunctions Rw}
    {circ : CircleRegion W} {L : CircleRestrictionLink Rw.circle circ}
    (G : GlobalFaceLink GF circ L) (i : Fin circ.definingCount) : Rw.CircleFace :=
  GF.actualFace (G.faceIndex i)

structure LabelledCornerCompatibility (Pr : Prepared W E) (H : EdgeLayer W)
    (circ : CircleRegion W) (K : RimChartLayer W H circ) where
  edgeLink : EdgeComponentsLink Pr.rows.edge Pr.rows.edgeModels H
  circleLink : CircleRestrictionLink Pr.rows.circle circ
  globalFaces : GlobalFaceLink Pr.globalFaces circ circleLink
  endOfCorner : Fin circ.cornerCount ≃ Pr.rows.edge.EdgeEnd
  corner_center : ∀ k,
    circleLink.ι (circ.cornerChart k (0, 0)) = Pr.rows.junctions.rimBase (endOfCorner k).1
  endpoint_label : ∀ h b, edgeLink.endOfHandle h b = endOfCorner (K.handleCorner h b)
  first_label : ∀ h b, globalFaces.faceOfDefining (circ.cornerFirst (K.handleCorner h b)) =
    .vertical (edgeLink.componentOfHandle h)
  second_label : ∀ h b, globalFaces.faceOfDefining (circ.cornerSecond (K.handleCorner h b)) =
    .horizontal (Pr.rows.junctions.horizontal (edgeLink.endOfHandle h b))
  height_eq : ∀ h b p, p ∈ (K.rimChart h b).source →
    ∃ hx : K.rimChart h b p ∈ Pr.rows.edge.source,
      Pr.rows.edge.height ⟨K.rimChart h b p, hx⟩ - Pr.rows.edge.level =
        circ.cornerScale (K.handleCorner h b) * p.2.1
  horizontal_eq : ∀ h b p, p ∈ (K.rimChart h b).source →
    Pr.rows.slim.residualFn (Pr.rows.junctions.horizontal (edgeLink.endOfHandle h b))
      (K.rimChart h b p) = circ.cornerScale (K.handleCorner h b) * p.2.2
  target_full : ∀ h b, (K.rimChart h b).target =
    Subtype.val '' (circ.proj ⁻¹' (circ.cornerChart (K.handleCorner h b)).target)
  target_in_raw_tube : ∀ h b,
    (K.rimChart h b).target ⊆ Pr.rows.labelledTubes.tube (edgeLink.endOfHandle h b)

def LabelledCornerCompatibility.handleEndOwner {Pr : Prepared W E} {H : EdgeLayer W}
    {circ : CircleRegion W} {K : RimChartLayer W H circ}
    (L : LabelledCornerCompatibility Pr H circ K) (h : Fin H.handleCount) (b : Bool) :
    Pr.rows.slim.RowIndex :=
  Pr.rows.slim.residualOwner (Pr.rows.junctions.horizontal (L.edgeLink.endOfHandle h b))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
