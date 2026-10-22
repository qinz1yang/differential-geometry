import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0Corners

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem CircleBundle.proj_surjective_GGFF (R : CircleBundle W) : Surjective R.proj := fun c =>
  ⟨((R.trivialization c).symm (⟨c, R.mem_neighborhood c⟩, 1)).val, by
    rw [← R.projection_trivialization c ((R.trivialization c).symm (⟨c, R.mem_neighborhood c⟩, 1)),
      Diffeomorph.apply_symm_apply]⟩

theorem FC39RowsV2.rimBase_mem_cbase_GGFF (Rw : FC39RowsV2 W E) (e : Rw.edge.EdgeEnd) :
    Rw.junctions.rimBase e.1 ∈ Rw.circle.cbase := by
  obtain ⟨x, hx⟩ := Rw.circle.proj_surjective_GGFF (Rw.junctions.rimBase e.1)
  have hmem : Rw.circle.proj x ∈ Rw.labelledTubes.base e := by
    rw [hx]
    exact Rw.labelledTubes.rimBase_mem e
  have hreg := (Rw.labelledTubes.region_side hmem).2
  rw [hx, Rw.labelledTubes.chart_center e] at hreg
  obtain ⟨y, hy, hyx⟩ := hreg ⟨le_rfl, le_rfl⟩
  rw [← hx, ← Subtype.ext hyx]
  exact hy

structure GlobalFaceFunctionsV2 (Rw : FC39RowsV2 W E) where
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
  canonical_near_corner : ∀ e : Rw.edge.EdgeEnd,
    ∃ V : TopologicalSpace.Opens Rw.circle.Base,
      Rw.junctions.rimBase e.1 ∈ V ∧
      (V : Set Rw.circle.Base) ⊆
        (base : Set Rw.circle.Base) ∩ (Rw.labelledTubes.base e : Set Rw.circle.Base) ∧
      ∀ c ∈ V,
        fn (actualFace.symm (.vertical e.component)) c = -(Rw.labelledTubes.chart e c).1 ∧
          fn (actualFace.symm (.horizontal (Rw.junctions.horizontal e))) c =
            -(Rw.labelledTubes.chart e c).2

def GlobalFaceFunctions.toV2 {Rw : FC39RowsV2 W E} (GF : GlobalFaceFunctions Rw) :
    GlobalFaceFunctionsV2 Rw where
  base := GF.base
  cbase_subset := GF.cbase_subset
  Face := GF.Face
  finite := GF.finite
  actualFace := GF.actualFace
  fn := GF.fn
  smooth := GF.smooth
  zero_regular := GF.zero_regular
  base_eq := GF.base_eq
  face_eq := GF.face_eq
  depth_le_two := GF.depth_le_two
  double_independent := GF.double_independent
  double_registered := GF.double_registered
  canonical_near_corner e :=
    ⟨GF.base ⊓ Rw.labelledTubes.base e,
      ⟨GF.cbase_subset (Rw.rimBase_mem_cbase_GGFF e), Rw.labelledTubes.rimBase_mem e⟩,
      subset_rfl, fun c hc => GF.canonical_near_corner e c hc.2⟩

theorem GlobalFaceFunctions.toV2_canonical_witness {Rw : FC39RowsV2 W E}
    (GF : GlobalFaceFunctions Rw) (e : Rw.edge.EdgeEnd) :
    ∃ V : TopologicalSpace.Opens Rw.circle.Base,
      (V : Set Rw.circle.Base) = (GF.base : Set Rw.circle.Base) ∩ Rw.labelledTubes.base e ∧
      Rw.junctions.rimBase e.1 ∈ V ∧
      ∀ c ∈ V,
        GF.toV2.fn (GF.toV2.actualFace.symm (.vertical e.component)) c =
            -(Rw.labelledTubes.chart e c).1 ∧
          GF.toV2.fn (GF.toV2.actualFace.symm (.horizontal (Rw.junctions.horizontal e))) c =
            -(Rw.labelledTubes.chart e c).2 :=
  ⟨GF.base ⊓ Rw.labelledTubes.base e, rfl,
    ⟨GF.cbase_subset (Rw.rimBase_mem_cbase_GGFF e), Rw.labelledTubes.rimBase_mem e⟩,
    fun c hc => GF.canonical_near_corner e c hc.2⟩

structure FC39PreparedV2 (W : CompactCarrier.{u}) {n : ℕ} (E : BoundaryTori W n) where
  rows : FC39RowsV2 W E
  globalFaces : GlobalFaceFunctionsV2 rows

def FC39Prepared.toV2 (Pr : FC39Prepared W E) : FC39PreparedV2 W E where
  rows := Pr.rows
  globalFaces := Pr.globalFaces.toV2

@[simp] theorem FC39Prepared.toV2_rows (Pr : FC39Prepared W E) : Pr.toV2.rows = Pr.rows :=
  rfl

@[simp] theorem FC39Prepared.toV2_globalFaces (Pr : FC39Prepared W E) :
    Pr.toV2.globalFaces = Pr.globalFaces.toV2 :=
  rfl

structure GlobalFaceLinkV2 {Rw : FC39RowsV2 W E} (GF : GlobalFaceFunctionsV2 Rw)
    (circ : CircleRegion W) (L : CircleRestrictionLink Rw.circle circ) where
  range_subset : range L.ι ⊆ GF.base
  faceIndex : Fin circ.definingCount ≃ GF.Face
  defining_eq : ∀ i c, circ.defining i c = GF.fn (faceIndex i) (L.ι c)

def GlobalFaceLinkV2.faceOfDefining {Rw : FC39RowsV2 W E} {GF : GlobalFaceFunctionsV2 Rw}
    {circ : CircleRegion W} {L : CircleRestrictionLink Rw.circle circ}
    (G : GlobalFaceLinkV2 GF circ L) (i : Fin circ.definingCount) : Rw.CircleFace :=
  GF.actualFace (G.faceIndex i)

def GlobalFaceLink.toV2 {Rw : FC39RowsV2 W E} {GF : GlobalFaceFunctions Rw}
    {circ : CircleRegion W} {L : CircleRestrictionLink Rw.circle circ}
    (G : GlobalFaceLink GF circ L) : GlobalFaceLinkV2 GF.toV2 circ L where
  range_subset := G.range_subset
  faceIndex := G.faceIndex
  defining_eq := G.defining_eq

@[simp] theorem GlobalFaceLink.toV2_faceOfDefining {Rw : FC39RowsV2 W E}
    {GF : GlobalFaceFunctions Rw} {circ : CircleRegion W}
    {L : CircleRestrictionLink Rw.circle circ} (G : GlobalFaceLink GF circ L)
    (i : Fin circ.definingCount) : G.toV2.faceOfDefining i = G.faceOfDefining i :=
  rfl

structure LabelledCornerCompatibilityV2 (Pr : FC39PreparedV2 W E) (H : EdgeLayer W)
    (circ : CircleRegion W) (K : RimChartLayer W H circ) where
  edgeLink : EdgeComponentsLink Pr.rows.edge Pr.rows.edgeModels H
  circleLink : CircleRestrictionLink Pr.rows.circle circ
  globalFaces : GlobalFaceLinkV2 Pr.globalFaces circ circleLink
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

def LabelledCornerCompatibilityV2.handleEndOwner {Pr : FC39PreparedV2 W E} {H : EdgeLayer W}
    {circ : CircleRegion W} {K : RimChartLayer W H circ}
    (L : LabelledCornerCompatibilityV2 Pr H circ K) (h : Fin H.handleCount) (b : Bool) :
    Pr.rows.slim.RowIndex :=
  Pr.rows.slim.residualOwner (Pr.rows.junctions.horizontal (L.edgeLink.endOfHandle h b))

def LabelledCornerCompatibility.toV2 {Pr : FC39Prepared W E} {H : EdgeLayer W}
    {circ : CircleRegion W} {K : RimChartLayer W H circ}
    (L : LabelledCornerCompatibility Pr H circ K) : LabelledCornerCompatibilityV2 Pr.toV2 H circ K where
  edgeLink := L.edgeLink
  circleLink := L.circleLink
  globalFaces := L.globalFaces.toV2
  endOfCorner := L.endOfCorner
  corner_center := L.corner_center
  endpoint_label := L.endpoint_label
  first_label := L.first_label
  second_label := L.second_label
  height_eq := L.height_eq
  horizontal_eq := L.horizontal_eq
  target_full := L.target_full
  target_in_raw_tube := L.target_in_raw_tube

@[simp] theorem LabelledCornerCompatibility.toV2_edgeLink {Pr : FC39Prepared W E}
    {H : EdgeLayer W} {circ : CircleRegion W} {K : RimChartLayer W H circ}
    (L : LabelledCornerCompatibility Pr H circ K) : L.toV2.edgeLink = L.edgeLink :=
  rfl

@[simp] theorem LabelledCornerCompatibility.toV2_circleLink {Pr : FC39Prepared W E}
    {H : EdgeLayer W} {circ : CircleRegion W} {K : RimChartLayer W H circ}
    (L : LabelledCornerCompatibility Pr H circ K) : L.toV2.circleLink = L.circleLink :=
  rfl

theorem LabelledCornerCompatibility.toV2_handleEndOwner {Pr : FC39Prepared W E}
    {H : EdgeLayer W} {circ : CircleRegion W} {K : RimChartLayer W H circ}
    (L : LabelledCornerCompatibility Pr H circ K) (h : Fin H.handleCount) (b : Bool) :
    L.toV2.handleEndOwner h b = L.handleEndOwner h b :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
