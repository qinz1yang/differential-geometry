module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions
public import DifferentialGeometry.Topology.Opens.Empty
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Edges
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortCusps
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortRadialTopology

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortRegions

section ExternalPortSlimDefinitions

local instance carrierChartsSlim :
    ChartedSpace (EuclideanHalfSpace 3) ExternalPortCusps.carrierW.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) (productSet.{0} 2)
  exact inferInstance

def extportZeroDomains : ZeroDomains ExternalPortCusps.carrierW where
  count := 0
  piece i := i.elim0
  disjoint i := i.elim0
  ratio i := i.elim0
  near i := i.elim0
  near_interior i := i.elim0
  ratio_smooth i := i.elim0
  ratio_regular i := i.elim0
  zero_subset_near i := i.elim0
  boundary_eq i := i.elim0
  range_eq i := i.elim0
  model i := i.elim0

def slimRadii : ExternalPortBand.BandRadii where
  r0 := 1
  r1 := 3 / 2
  twist := 0
  r0_ge := by norm_num
  r0_le := by norm_num
  r1_ge := by norm_num
  r1_le := by norm_num
  ne := by norm_num

def slimPiece : PieceEmbedding ExternalPortCusps.carrierW := ExternalPortBand.bandPiece slimRadii

def slimModel : SlimModel slimPiece := .torusInterval (ExternalPortBand.bandProduct slimRadii)

theorem range_slimPiece :
    range slimPiece.map = {x | 1 ≤ ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x ≤ 3 / 2} := by
  rw [slimPiece, ExternalPortBand.range_bandPiece]
  ext x
  change (ExternalPortCusps.rad x - 1) * (ExternalPortCusps.rad x - 3 / 2) ≤ 0 ↔ _
  constructor
  · intro h
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      have : 0 < (ExternalPortCusps.rad x - 1) * (ExternalPortCusps.rad x - 3 / 2) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
    · by_contra hlt
      rw [not_le] at hlt
      have : 0 < (ExternalPortCusps.rad x - 1) * (ExternalPortCusps.rad x - 3 / 2) := mul_pos (by linarith) (by linarith)
      linarith
  · rintro ⟨h1, h2⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem slimEnd_image (b : Bool) :
    slimPiece.map '' slimModelEnd slimModel b =
      {x | ExternalPortCusps.rad x = ExternalPortBand.bandEndRadius slimRadii b} := by
  refine ((range_comp _ _).symm).trans ?_
  exact ExternalPortBand.range_bandEnd_map slimRadii b

def slimSharedFace : NeighbourFace extportZeroDomains ExternalPortCusps.extportCuspCores :=
  .inr ⟨1, ⟨ExternalPortCusps.extportCuspCores.internalModelFace 1, rfl⟩⟩

def slimEndKind (e : SlimEnd fun _ : Fin 1 => slimModel) :
    Option (NeighbourFace extportZeroDomains ExternalPortCusps.extportCuspCores) :=
  cond e.1.2 none (some slimSharedFace)

theorem slimEndKind_eq_none_iff {e : SlimEnd fun _ : Fin 1 => slimModel} :
    slimEndKind e = none ↔ e.1.2 = true := by
  unfold slimEndKind
  cases e.1.2 <;> simp

def slimEndFn : ExternalPortCusps.carrierW.Carrier → ℝ := ExternalPortCusps.carrierRadialFn (-(9 / 4)) 1

def slimEndNear : TopologicalSpace.Opens ExternalPortCusps.carrierW.Carrier :=
  ⟨{x | |ExternalPortCusps.rad x - 3 / 2| < 1 / 4},
    isOpen_lt (continuous_abs.comp (ExternalPortCusps.continuous_rad.sub continuous_const)) continuous_const⟩

theorem slimEndNear_interior :
    (slimEndNear : Set ExternalPortCusps.carrierW.Carrier) ⊆ ExternalPortCusps.carrierW.interior := by
  intro x hx
  have hx' := abs_lt.mp (show |ExternalPortCusps.rad x - 3 / 2| < 1 / 4 from hx)
  exact ExternalPortCusps.mem_carrier_interior (by linarith [hx'.1]) (by linarith [hx'.2])

theorem slimEndFn_eq (x : ExternalPortCusps.carrierW.Carrier) :
    slimEndFn x = ExternalPortCusps.rad x ^ 2 - 9 / 4 := by
  rw [slimEndFn, ExternalPortCusps.carrierRadialFn]
  ring

theorem slimEnd_level :
    {x : ExternalPortCusps.carrierW.Carrier | ExternalPortCusps.rad x = 3 / 2} =
      {x | x ∈ slimEndNear ∧ slimEndFn x = 0} := by
  ext x
  have hx := ExternalPortCusps.rad_pos x
  constructor
  · intro h
    have h' : ExternalPortCusps.rad x = 3 / 2 := h
    refine ⟨?_, ?_⟩
    · change |ExternalPortCusps.rad x - 3 / 2| < 1 / 4
      rw [h', sub_self, abs_zero]
      norm_num
    · rw [slimEndFn_eq, h']
      norm_num
  · rintro ⟨-, h⟩
    rw [slimEndFn_eq] at h
    have h3 : (ExternalPortCusps.rad x - 3 / 2) * (ExternalPortCusps.rad x + 3 / 2) = 0 := by
      rw [← sub_eq_zero.mpr (show ExternalPortCusps.rad x ^ 2 = 9 / 4 by linarith)]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right (by linarith))

theorem slimEnd_sublevel :
    range slimPiece.map ∩ slimEndNear =
      {x | x ∈ slimEndNear ∧ slimEndFn x ≤ 0} := by
  rw [range_slimPiece]
  ext x
  have hx := ExternalPortCusps.rad_pos x
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩
    refine ⟨h3, ?_⟩
    rw [slimEndFn_eq]
    nlinarith
  · rintro ⟨h3, h4⟩
    have h3' := abs_lt.mp (show |ExternalPortCusps.rad x - 3 / 2| < 1 / 4 from h3)
    rw [slimEndFn_eq] at h4
    refine ⟨⟨by linarith [h3'.1], ?_⟩, h3⟩
    nlinarith

def extportSlim : SlimPieces ExternalPortCusps.carrierW extportZeroDomains ExternalPortCusps.extportCuspCores where
  count := 1
  piece _ := slimPiece
  model _ := slimModel
  disjoint j j' h := (h (Subsingleton.elim j j')).elim
  endFace e := ExternalPortBand.bandModelFace slimRadii e.1.2
  endFace_eq _ := rfl
  endFace_exhausted j F := by
    rcases ExternalPortBand.bandModelFace_cases slimRadii F with h | h
    · exact ⟨false, trivial, h.symm⟩
    · exact ⟨true, trivial, h.symm⟩
  endKind := slimEndKind
  endFn _ := slimEndFn
  endNear _ := slimEndNear
  endNear_interior _ := slimEndNear_interior
  endFn_smooth _ := (ExternalPortCusps.contMDiff_carrierRadialFn _ _).contMDiffOn
  endFn_regular _ x _ _ := ExternalPortCusps.carrierRadialFn_regular one_ne_zero x
  endFn_level e := by
    have he : e.1.1.2 = true := (slimEndKind_eq_none_iff (e := e.1)).mp e.2
    change slimPiece.map '' slimModelEnd slimModel e.1.1.2 = _
    rw [he, slimEnd_image]
    exact slimEnd_level
  endFn_eq _ := slimEnd_sublevel

theorem extportSlim_piece (j : Fin 1) : extportSlim.piece j = slimPiece :=
  rfl

abbrev emptyEdgeBase : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) := ⊥

def extportEdgeBundle : EdgeBundle ExternalPortCusps.carrierW where
  Base := emptyEdgeBase
  source := ⊥
  source_interior x hx := (TopologicalSpace.Opens.mem_bot.mp hx).elim
  proj := ⟨fun x => (TopologicalSpace.Opens.mem_bot.mp x.2).elim,
    continuous_iff_continuousAt.mpr fun x => (TopologicalSpace.Opens.mem_bot.mp x.2).elim⟩
  proj_smooth x := (TopologicalSpace.Opens.mem_bot.mp x.2).elim
  proj_submersion x := (TopologicalSpace.Opens.mem_bot.mp x.2).elim
  height := fun x => (TopologicalSpace.Opens.mem_bot.mp x.2).elim
  height_smooth x := (TopologicalSpace.Opens.mem_bot.mp x.2).elim
  level := 0
  rank_two x := (TopologicalSpace.Opens.mem_bot.mp x.2).elim
  proper _ _ := by
    convert isCompact_empty using 2
    ext x
    constructor
    · rintro ⟨y, -, -⟩
      exact TopologicalSpace.Opens.mem_bot.mp y.2
    · intro hx
      exact hx.elim
  fibre_disk c := (TopologicalSpace.Opens.mem_bot.mp c.2).elim
  cbase := ∅
  cbase_compact := isCompact_empty
  cbase_domain c hc := by
    rw [frontier_empty] at hc
    exact hc.elim

instance isEmpty_edgeBase : IsEmpty extportEdgeBundle.Base :=
  Set.isEmpty_coe_sort.mpr rfl

instance isEmpty_edgeEnd : IsEmpty extportEdgeBundle.EdgeEnd :=
  ⟨fun e => isEmptyElim e.1⟩

instance isEmpty_edgeBaseComponent : IsEmpty extportEdgeBundle.EdgeBaseComponent :=
  ⟨fun C => by
    obtain ⟨x, -, -⟩ := C.2
    exact isEmptyElim x⟩

theorem extportEdge_edgePiece : extportEdgeBundle.edgePiece = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro x ⟨y, -, -⟩
  exact TopologicalSpace.Opens.mem_bot.mp y.2

def extportEdgeModels : EdgeComponentModels extportEdgeBundle where
  intervalCount := 0
  circleCount := 0
  componentEquiv := Equiv.equivOfIsEmpty _ _
  intervalBase i := i.elim0
  intervalBase_embedding i := i.elim0
  intervalBase_range i := i.elim0
  circleBase j := j.elim0
  circleBase_embedding j := j.elim0
  circleBase_range j := j.elim0
  endpointEquiv := Equiv.equivOfIsEmpty _ _
  endpointEquiv_apply i := i.elim0
  intervalTriv i := i.elim0
  intervalTriv_range i := i.elim0
  intervalTriv_proj i := i.elim0
  intervalTriv_disk i := i.elim0
  intervalTriv_rim i := i.elim0
  circleTriv j := j.elim0
  circleTriv_smooth j := j.elim0
  circleTriv_mfderiv j := j.elim0
  circleTriv_injective j := j.elim0
  circleTriv_range j := j.elim0
  circleTriv_proj j := j.elim0
  circleTriv_disk j := j.elim0
  circleTriv_rim j := j.elim0

end ExternalPortSlimDefinitions

theorem slimUnion :
    extportSlim.union = {x | 1 ≤ ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x ≤ 3 / 2} := by
  ext x
  simp only [SlimPieces.union, mem_iUnion]
  constructor
  · rintro ⟨j, hx⟩
    change x ∈ range slimPiece.map at hx
    rw [range_slimPiece] at hx
    exact hx
  · intro hx
    refine ⟨(0 : Fin 1), ?_⟩
    change x ∈ range slimPiece.map
    rw [range_slimPiece]
    exact hx

theorem cuspUnion :
    (⋃ i, range (extportZeroDomains.piece i).map) ∪
        ⋃ b, range (ExternalPortCusps.extportCuspCores.piece b).map =
      {x | ExternalPortCusps.rad x ≤ 1 ∨ 2 ≤ ExternalPortCusps.rad x} := by
  ext x
  simp only [mem_union, mem_iUnion, Fin.exists_fin_two, ExternalPortCusps.extportCuspCores_piece,
    ExternalPortCusps.range_cuspPiece_zero, ExternalPortCusps.range_cuspPiece_one, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨i, -⟩ | h | h)
    · exact i.elim0
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

theorem interior_cuspUnion :
    interior {x : ExternalPortCusps.carrierW.Carrier | ExternalPortCusps.rad x ≤ 1 ∨ 2 ≤ ExternalPortCusps.rad x} =
      {x | ExternalPortCusps.rad x < 1 ∨ 2 < ExternalPortCusps.rad x} := by
  apply Subset.antisymm
  · intro x hx
    have hx' : ExternalPortCusps.rad x ≤ 1 ∨ 2 ≤ ExternalPortCusps.rad x :=
      (interior_subset hx : x ∈ {x : ExternalPortCusps.carrierW.Carrier | ExternalPortCusps.rad x ≤ 1 ∨ 2 ≤ ExternalPortCusps.rad x})
    have hb := ExternalPortCusps.rad_bounds x
    by_contra hne
    simp only [Set.mem_ofPred_eq, not_or, not_lt] at hne
    rcases hx' with h | h
    · obtain ⟨r, hr1, hr2, hr3, hr4⟩ := exists_scale_above x (by linarith)
        (isOpen_interior.mem_nhds hx) (show ExternalPortCusps.rad x < 2 by linarith)
      have hy : ExternalPortCusps.rad (scalePt x r) ≤ 1 ∨ 2 ≤ ExternalPortCusps.rad (scalePt x r) :=
        (interior_subset hr4 :
          scalePt x r ∈ {x : ExternalPortCusps.carrierW.Carrier | ExternalPortCusps.rad x ≤ 1 ∨ 2 ≤ ExternalPortCusps.rad x})
      rw [rad_scalePt_of_mem x (by linarith) hr3] at hy
      rcases hy with hy | hy <;> linarith
    · obtain ⟨r, hr1, hr2, hr3, hr4⟩ := exists_scale_below x (by linarith)
        (isOpen_interior.mem_nhds hx) (show (1 : ℝ) < ExternalPortCusps.rad x by linarith)
      have hy : ExternalPortCusps.rad (scalePt x r) ≤ 1 ∨ 2 ≤ ExternalPortCusps.rad (scalePt x r) :=
        (interior_subset hr4 :
          scalePt x r ∈ {x : ExternalPortCusps.carrierW.Carrier | ExternalPortCusps.rad x ≤ 1 ∨ 2 ≤ ExternalPortCusps.rad x})
      rw [rad_scalePt_of_mem x hr3 (by linarith)] at hy
      rcases hy with hy | hy <;> linarith
  · exact interior_maximal (fun x hx => hx.imp le_of_lt le_of_lt)
      ((isOpen_lt ExternalPortCusps.continuous_rad continuous_const).union
        (isOpen_lt continuous_const ExternalPortCusps.continuous_rad))

theorem junctionRegion_eq :
    Decomposition.zeroCuspComplement extportZeroDomains ExternalPortCusps.extportCuspCores =
      {x | 1 ≤ ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x ≤ 2} := by
  rw [Decomposition.zeroCuspComplement, cuspUnion, interior_cuspUnion]
  ext x
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_or, not_lt]

theorem relInt_junctionRegion_slim :
    Topology.relInterior (Decomposition.zeroCuspComplement extportZeroDomains ExternalPortCusps.extportCuspCores) extportSlim.union =
      {x | 1 ≤ ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x < 3 / 2} := by
  rw [junctionRegion_eq, slimUnion]
  apply Subset.antisymm
  · intro x hx
    have hxs := relInt_subset _ _ hx
    refine ⟨hxs.2.1, lt_of_le_of_ne hxs.2.2 fun h => ?_⟩
    refine not_mem_relInt (fun U hU => ?_) hx
    obtain ⟨r, hr1, hr2, hr3, hr4⟩ :=
      exists_scale_above x (by linarith) hU (show ExternalPortCusps.rad x < 2 by linarith)
    have hrad := rad_scalePt_of_mem x (r := r) (by linarith) hr3
    refine ⟨scalePt x r, hr4, ?_, ?_⟩
    · change 1 ≤ ExternalPortCusps.rad (scalePt x r) ∧ ExternalPortCusps.rad (scalePt x r) ≤ 2
      rw [hrad]
      constructor <;> linarith
    · intro hy
      have hy' : ExternalPortCusps.rad (scalePt x r) ≤ 3 / 2 := hy.2
      rw [hrad] at hy'
      linarith
  · intro x hx
    have hxA : x ∈ {x : ExternalPortCusps.carrierW.Carrier | 1 ≤ ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x ≤ 2} :=
      ⟨hx.1, by linarith [hx.2]⟩
    refine mem_relInt_of_isOpen (O := {y | ExternalPortCusps.rad y < 3 / 2})
      (isOpen_lt ExternalPortCusps.continuous_rad continuous_const) ?_ hxA hx.2
    intro y hy
    exact ⟨hy.1.1, (hy.2 : ExternalPortCusps.rad y < 3 / 2).le⟩

theorem slimBoundaryRegion_eq :
    Decomposition.slimExcisedRegion extportSlim = {x | 3 / 2 ≤ ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x ≤ 2} := by
  rw [Decomposition.slimExcisedRegion, relInt_junctionRegion_slim, junctionRegion_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h3 h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, h2⟩, fun _ => h1⟩

theorem edgeBoundaryRegion_eq :
    Decomposition.edgeExcisedRegion extportSlim extportEdgeBundle = {x | 3 / 2 ≤ ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x ≤ 2} := by
  rw [Decomposition.edgeExcisedRegion, extportEdge_edgePiece, relInt_empty, sdiff_empty, slimBoundaryRegion_eq]

theorem extportSlim_endKind_some_iff {e : extportSlim.End}
    {F : NeighbourFace extportZeroDomains ExternalPortCusps.extportCuspCores} :
    extportSlim.endKind e = some F ↔ e.1.2 = false ∧ F = slimSharedFace := by
  change slimEndKind e = some F ↔ _
  unfold slimEndKind
  cases e.1.2
  · simp only [Bool.cond_false, Option.some.injEq, true_and]
    exact eq_comm
  · simp

theorem slimEndKind_none_iff {e : extportSlim.End} :
    extportSlim.endKind e = none ↔ e.1.2 = true :=
  slimEndKind_eq_none_iff (e := e)

theorem endSet (e : extportSlim.End) :
    extportSlim.endSet e = {x | ExternalPortCusps.rad x = ExternalPortBand.bandEndRadius slimRadii e.1.2} :=
  slimEnd_image e.1.2

theorem bandEndRadius_slim_false : ExternalPortBand.bandEndRadius slimRadii false = 1 :=
  rfl

theorem bandEndRadius_slim_true : ExternalPortBand.bandEndRadius slimRadii true = 3 / 2 :=
  rfl

theorem neighbourSet_shared :
    neighbourSet slimSharedFace = {x : ExternalPortCusps.carrierW.Carrier | ExternalPortCusps.rad x = 1} := by
  change (ExternalPortCusps.cuspPiece 1).map '' range (ExternalPortBand.bandEnd (ExternalPortCusps.cuspRadii 1) true) = _
  refine ((range_comp _ _).symm).trans ?_
  exact ExternalPortBand.range_bandEnd_map (ExternalPortCusps.cuspRadii 1) true

def slimNewEnd : extportSlim.NewEnd := ⟨⟨((0 : Fin 1), true), trivial⟩, rfl⟩

def newEndFace : extportSlim.ResidualFace := .inr slimNewEnd

def cusp0Face : extportSlim.ResidualFace :=
  .inl ⟨.inr ⟨0, ⟨ExternalPortCusps.extportCuspCores.internalModelFace 0, rfl⟩⟩, fun e h => by
    rw [extportSlim_endKind_some_iff] at h
    have h2 := congrArg (fun F : NeighbourFace extportZeroDomains ExternalPortCusps.extportCuspCores =>
      match F with
      | .inl _ => (2 : ℕ)
      | .inr G => G.1.val) h.2
    simp [slimSharedFace] at h2⟩

theorem residualSet_newEnd :
    extportSlim.residualSet newEndFace = {x | ExternalPortCusps.rad x = 3 / 2} :=
  endSet slimNewEnd.1

theorem residualSet_cusp0 :
    extportSlim.residualSet cusp0Face = {x | ExternalPortCusps.rad x = 2} := by
  change (ExternalPortCusps.cuspPiece 0).map '' range (ExternalPortBand.bandEnd (ExternalPortCusps.cuspRadii 0) true) = _
  refine ((range_comp _ _).symm).trans ?_
  exact ExternalPortBand.range_bandEnd_map (ExternalPortCusps.cuspRadii 0) true

theorem newEnd_eq (e : extportSlim.NewEnd) : e = slimNewEnd := by
  obtain ⟨⟨⟨j, b⟩, hj⟩, he⟩ := e
  have hb : b = true := slimEndKind_none_iff.mp he
  subst hb
  exact Subtype.ext (Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl))

theorem residualFace_cases (F : extportSlim.ResidualFace) :
    F = cusp0Face ∨ F = newEndFace := by
  rcases F with ⟨F, hF⟩ | e
  · left
    rcases F with ⟨i, G⟩ | G
    · exact i.elim0
    · obtain ⟨b, G, hG⟩ := G
      subst hG
      rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with hb | hb
      · subst hb
        rfl
      · exfalso
        subst hb
        exact hF ⟨((0 : Fin 1), false), trivial⟩ rfl
  · right
    rw [newEnd_eq e]
    rfl

theorem residualSet_cases (F : extportSlim.ResidualFace) :
    extportSlim.residualSet F = {x | ExternalPortCusps.rad x = 2} ∨
      extportSlim.residualSet F = {x | ExternalPortCusps.rad x = 3 / 2} := by
  rcases residualFace_cases F with rfl | rfl
  · exact Or.inl residualSet_cusp0
  · exact Or.inr residualSet_newEnd

theorem slimBoundary_eq :
    extportSlim.residualBoundary = {x | ExternalPortCusps.rad x = 3 / 2 ∨ ExternalPortCusps.rad x = 2} := by
  ext x
  simp only [SlimPieces.residualBoundary, mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨F, hF⟩
    rcases residualSet_cases F with h | h <;> rw [h] at hF
    · exact Or.inr hF
    · exact Or.inl hF
  · rintro (h | h)
    · exact ⟨newEndFace, by rw [residualSet_newEnd]; exact h⟩
    · exact ⟨cusp0Face, by rw [residualSet_cusp0]; exact h⟩

theorem frontier_slimBoundaryRegion_eq_slimBoundary :
    frontier (Decomposition.slimExcisedRegion extportSlim) = extportSlim.residualBoundary := by
  rw [slimBoundaryRegion_eq, slimBoundary_eq]
  have hcl : IsClosed {x : ExternalPortCusps.carrierW.Carrier | 3 / 2 ≤ ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x ≤ 2} :=
    (isClosed_le continuous_const ExternalPortCusps.continuous_rad).inter
      (isClosed_le ExternalPortCusps.continuous_rad continuous_const)
  have hint : interior {x : ExternalPortCusps.carrierW.Carrier | 3 / 2 ≤ ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x ≤ 2} =
      {x | 3 / 2 < ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x < 2} := by
    apply Subset.antisymm
    · rw [show {x : ExternalPortCusps.carrierW.Carrier | 3 / 2 ≤ ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x ≤ 2} =
          {x | 3 / 2 ≤ ExternalPortCusps.rad x} ∩ {x | ExternalPortCusps.rad x ≤ 2} from rfl, interior_inter]
      exact fun x hx => ⟨interior_le_rad (by norm_num) hx.1,
        interior_rad_le (by norm_num) hx.2⟩
    · exact interior_maximal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
        ((isOpen_lt continuous_const ExternalPortCusps.continuous_rad).inter
          (isOpen_lt ExternalPortCusps.continuous_rad continuous_const))
  rw [hcl.frontier_eq, hint]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases h : ExternalPortCusps.rad x = 3 / 2
    · exact Or.inl h
    · exact Or.inr (le_antisymm h2 (h3 (lt_of_le_of_ne h1 (Ne.symm h))))
  · rintro (h | h)
    · exact ⟨⟨h.ge, by linarith⟩, fun h' => by linarith⟩
    · exact ⟨⟨by linarith, h.le⟩, fun _ => h.ge⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortRegions
