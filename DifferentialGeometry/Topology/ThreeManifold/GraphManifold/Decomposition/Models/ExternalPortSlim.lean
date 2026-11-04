module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Edges
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortCusps

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ExternalPort

local instance carrierChartsSlim :
    ChartedSpace (EuclideanHalfSpace 3) carrierW.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) (productSet.{0} 2)
  exact inferInstance

def extportZeroDomains : ZeroDomains carrierW where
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

def slimRadii : BandRadii where
  r0 := 1
  r1 := 3 / 2
  twist := 0
  r0_ge := by norm_num
  r0_le := by norm_num
  r1_ge := by norm_num
  r1_le := by norm_num
  ne := by norm_num

def slimPiece : PieceEmbedding carrierW := bandPiece slimRadii

def slimModel : SlimModel slimPiece := .torusInterval (bandProduct slimRadii)

theorem range_slimPiece :
    range slimPiece.map = {x | 1 ≤ rad x ∧ rad x ≤ 3 / 2} := by
  rw [slimPiece, range_bandPiece]
  ext x
  change (rad x - 1) * (rad x - 3 / 2) ≤ 0 ↔ _
  constructor
  · intro h
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      have : 0 < (rad x - 1) * (rad x - 3 / 2) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
    · by_contra hlt
      rw [not_le] at hlt
      have : 0 < (rad x - 1) * (rad x - 3 / 2) := mul_pos (by linarith) (by linarith)
      linarith
  · rintro ⟨h1, h2⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem slimEnd_image (b : Bool) :
    slimPiece.map '' slimModelEnd slimModel b =
      {x | rad x = bandEndRadius slimRadii b} := by
  refine ((range_comp _ _).symm).trans ?_
  exact range_bandEnd_map slimRadii b

def slimSharedFace : NeighbourFace extportZeroDomains extportCuspCores :=
  .inr ⟨1, ⟨extportCuspCores.internalModelFace 1, rfl⟩⟩

def slimEndKind (e : SlimEnd fun _ : Fin 1 => slimModel) :
    Option (NeighbourFace extportZeroDomains extportCuspCores) :=
  cond e.1.2 none (some slimSharedFace)

theorem slimEndKind_eq_none_iff {e : SlimEnd fun _ : Fin 1 => slimModel} :
    slimEndKind e = none ↔ e.1.2 = true := by
  unfold slimEndKind
  cases e.1.2 <;> simp

def slimEndFn : carrierW.Carrier → ℝ := carrierRadialFn (-(9 / 4)) 1

def slimEndNear : TopologicalSpace.Opens carrierW.Carrier :=
  ⟨{x | |rad x - 3 / 2| < 1 / 4},
    isOpen_lt (continuous_abs.comp (continuous_rad.sub continuous_const)) continuous_const⟩

theorem slimEndNear_interior :
    (slimEndNear : Set carrierW.Carrier) ⊆ carrierW.interior := by
  intro x hx
  have hx' := abs_lt.mp (show |rad x - 3 / 2| < 1 / 4 from hx)
  exact mem_carrier_interior (by linarith [hx'.1]) (by linarith [hx'.2])

theorem slimEndFn_eq (x : carrierW.Carrier) :
    slimEndFn x = rad x ^ 2 - 9 / 4 := by
  rw [slimEndFn, carrierRadialFn]
  ring

theorem slimEnd_level :
    {x : carrierW.Carrier | rad x = 3 / 2} =
      {x | x ∈ slimEndNear ∧ slimEndFn x = 0} := by
  ext x
  have hx := rad_pos x
  constructor
  · intro h
    have h' : rad x = 3 / 2 := h
    refine ⟨?_, ?_⟩
    · change |rad x - 3 / 2| < 1 / 4
      rw [h', sub_self, abs_zero]
      norm_num
    · rw [slimEndFn_eq, h']
      norm_num
  · rintro ⟨-, h⟩
    rw [slimEndFn_eq] at h
    have h3 : (rad x - 3 / 2) * (rad x + 3 / 2) = 0 := by
      rw [← sub_eq_zero.mpr (show rad x ^ 2 = 9 / 4 by linarith)]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right (by linarith))

theorem slimEnd_sublevel :
    range slimPiece.map ∩ slimEndNear =
      {x | x ∈ slimEndNear ∧ slimEndFn x ≤ 0} := by
  rw [range_slimPiece]
  ext x
  have hx := rad_pos x
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩
    refine ⟨h3, ?_⟩
    rw [slimEndFn_eq]
    nlinarith
  · rintro ⟨h3, h4⟩
    have h3' := abs_lt.mp (show |rad x - 3 / 2| < 1 / 4 from h3)
    rw [slimEndFn_eq] at h4
    refine ⟨⟨by linarith [h3'.1], ?_⟩, h3⟩
    nlinarith

def extportSlim : SlimPieces carrierW extportZeroDomains extportCuspCores where
  count := 1
  piece _ := slimPiece
  model _ := slimModel
  disjoint j j' h := (h (Subsingleton.elim j j')).elim
  endFace e := bandModelFace slimRadii e.1.2
  endFace_eq _ := rfl
  endFace_exhausted j F := by
    rcases bandModelFace_cases slimRadii F with h | h
    · exact ⟨false, trivial, h.symm⟩
    · exact ⟨true, trivial, h.symm⟩
  endKind := slimEndKind
  endFn _ := slimEndFn
  endNear _ := slimEndNear
  endNear_interior _ := slimEndNear_interior
  endFn_smooth _ := (contMDiff_carrierRadialFn _ _).contMDiffOn
  endFn_regular _ x _ _ := carrierRadialFn_regular one_ne_zero x
  endFn_level e := by
    have he : e.1.1.2 = true := (slimEndKind_eq_none_iff (e := e.1)).mp e.2
    change slimPiece.map '' slimModelEnd slimModel e.1.1.2 = _
    rw [he, slimEnd_image]
    exact slimEnd_level
  endFn_eq _ := slimEnd_sublevel

theorem extportSlim_piece (j : Fin 1) : extportSlim.piece j = slimPiece :=
  rfl

instance isEmpty_bot {X : Type*} [TopologicalSpace X] :
    IsEmpty (⊥ : TopologicalSpace.Opens X) :=
  Set.isEmpty_coe_sort.mpr rfl

abbrev emptyEdgeBase : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) := ⊥

def extportEdgeBundle : EdgeBundle carrierW where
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

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ExternalPort
