module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortSlim
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortRadialTopology

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ExternalPort

theorem slimUnion :
    extportSlim.union = {x | 1 ≤ rad x ∧ rad x ≤ 3 / 2} := by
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
        ⋃ b, range (extportCuspCores.piece b).map =
      {x | rad x ≤ 1 ∨ 2 ≤ rad x} := by
  ext x
  simp only [mem_union, mem_iUnion, Fin.exists_fin_two, extportCuspCores_piece,
    range_cuspPiece_zero, range_cuspPiece_one, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨i, -⟩ | h | h)
    · exact i.elim0
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

theorem interior_cuspUnion :
    interior {x : carrierW.Carrier | rad x ≤ 1 ∨ 2 ≤ rad x} =
      {x | rad x < 1 ∨ 2 < rad x} := by
  apply Subset.antisymm
  · intro x hx
    have hx' : rad x ≤ 1 ∨ 2 ≤ rad x :=
      (interior_subset hx : x ∈ {x : carrierW.Carrier | rad x ≤ 1 ∨ 2 ≤ rad x})
    have hb := rad_bounds x
    by_contra hne
    simp only [Set.mem_ofPred_eq, not_or, not_lt] at hne
    rcases hx' with h | h
    · obtain ⟨r, hr1, hr2, hr3, hr4⟩ := exists_scale_above x (by linarith)
        (isOpen_interior.mem_nhds hx) (show rad x < 2 by linarith)
      have hy : rad (scalePt x r) ≤ 1 ∨ 2 ≤ rad (scalePt x r) :=
        (interior_subset hr4 :
          scalePt x r ∈ {x : carrierW.Carrier | rad x ≤ 1 ∨ 2 ≤ rad x})
      rw [rad_scalePt_of_mem x (by linarith) hr3] at hy
      rcases hy with hy | hy <;> linarith
    · obtain ⟨r, hr1, hr2, hr3, hr4⟩ := exists_scale_below x (by linarith)
        (isOpen_interior.mem_nhds hx) (show (1 : ℝ) < rad x by linarith)
      have hy : rad (scalePt x r) ≤ 1 ∨ 2 ≤ rad (scalePt x r) :=
        (interior_subset hr4 :
          scalePt x r ∈ {x : carrierW.Carrier | rad x ≤ 1 ∨ 2 ≤ rad x})
      rw [rad_scalePt_of_mem x hr3 (by linarith)] at hy
      rcases hy with hy | hy <;> linarith
  · exact interior_maximal (fun x hx => hx.imp le_of_lt le_of_lt)
      ((isOpen_lt continuous_rad continuous_const).union
        (isOpen_lt continuous_const continuous_rad))

theorem junctionRegion_eq :
    Decomposition.zeroCuspComplement extportZeroDomains extportCuspCores =
      {x | 1 ≤ rad x ∧ rad x ≤ 2} := by
  rw [Decomposition.zeroCuspComplement, cuspUnion, interior_cuspUnion]
  ext x
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_or, not_lt]

theorem relInt_junctionRegion_slim :
    Topology.relInterior (Decomposition.zeroCuspComplement extportZeroDomains extportCuspCores) extportSlim.union =
      {x | 1 ≤ rad x ∧ rad x < 3 / 2} := by
  rw [junctionRegion_eq, slimUnion]
  apply Subset.antisymm
  · intro x hx
    have hxs := relInt_subset _ _ hx
    refine ⟨hxs.2.1, lt_of_le_of_ne hxs.2.2 fun h => ?_⟩
    refine not_mem_relInt (fun U hU => ?_) hx
    obtain ⟨r, hr1, hr2, hr3, hr4⟩ :=
      exists_scale_above x (by linarith) hU (show rad x < 2 by linarith)
    have hrad := rad_scalePt_of_mem x (r := r) (by linarith) hr3
    refine ⟨scalePt x r, hr4, ?_, ?_⟩
    · change 1 ≤ rad (scalePt x r) ∧ rad (scalePt x r) ≤ 2
      rw [hrad]
      constructor <;> linarith
    · intro hy
      have hy' : rad (scalePt x r) ≤ 3 / 2 := hy.2
      rw [hrad] at hy'
      linarith
  · intro x hx
    have hxA : x ∈ {x : carrierW.Carrier | 1 ≤ rad x ∧ rad x ≤ 2} :=
      ⟨hx.1, by linarith [hx.2]⟩
    refine mem_relInt_of_isOpen (O := {y | rad y < 3 / 2})
      (isOpen_lt continuous_rad continuous_const) ?_ hxA hx.2
    intro y hy
    exact ⟨hy.1.1, (hy.2 : rad y < 3 / 2).le⟩

theorem slimBoundaryRegion_eq :
    Decomposition.slimExcisedRegion extportSlim = {x | 3 / 2 ≤ rad x ∧ rad x ≤ 2} := by
  rw [Decomposition.slimExcisedRegion, relInt_junctionRegion_slim, junctionRegion_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h3 h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, h2⟩, fun _ => h1⟩

theorem edgeBoundaryRegion_eq :
    Decomposition.edgeExcisedRegion extportSlim extportEdgeBundle = {x | 3 / 2 ≤ rad x ∧ rad x ≤ 2} := by
  rw [Decomposition.edgeExcisedRegion, extportEdge_edgePiece, relInt_empty, sdiff_empty, slimBoundaryRegion_eq]

theorem extportSlim_endKind_some_iff {e : extportSlim.End}
    {F : NeighbourFace extportZeroDomains extportCuspCores} :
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
    extportSlim.endSet e = {x | rad x = bandEndRadius slimRadii e.1.2} :=
  slimEnd_image e.1.2

theorem bandEndRadius_slim_false : bandEndRadius slimRadii false = 1 :=
  rfl

theorem bandEndRadius_slim_true : bandEndRadius slimRadii true = 3 / 2 :=
  rfl

theorem neighbourSet_shared :
    neighbourSet slimSharedFace = {x : carrierW.Carrier | rad x = 1} := by
  change (cuspPiece 1).map '' range (bandEnd (cuspRadii 1) true) = _
  refine ((range_comp _ _).symm).trans ?_
  exact range_bandEnd_map (cuspRadii 1) true

def slimNewEnd : extportSlim.NewEnd := ⟨⟨((0 : Fin 1), true), trivial⟩, rfl⟩

def newEndFace : extportSlim.ResidualFace := .inr slimNewEnd

def cusp0Face : extportSlim.ResidualFace :=
  .inl ⟨.inr ⟨0, ⟨extportCuspCores.internalModelFace 0, rfl⟩⟩, fun e h => by
    rw [extportSlim_endKind_some_iff] at h
    have h2 := congrArg (fun F : NeighbourFace extportZeroDomains extportCuspCores =>
      match F with
      | .inl _ => (2 : ℕ)
      | .inr G => G.1.val) h.2
    simp [slimSharedFace] at h2⟩

theorem residualSet_newEnd :
    extportSlim.residualSet newEndFace = {x | rad x = 3 / 2} :=
  endSet slimNewEnd.1

theorem residualSet_cusp0 :
    extportSlim.residualSet cusp0Face = {x | rad x = 2} := by
  change (cuspPiece 0).map '' range (bandEnd (cuspRadii 0) true) = _
  refine ((range_comp _ _).symm).trans ?_
  exact range_bandEnd_map (cuspRadii 0) true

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
    extportSlim.residualSet F = {x | rad x = 2} ∨
      extportSlim.residualSet F = {x | rad x = 3 / 2} := by
  rcases residualFace_cases F with rfl | rfl
  · exact Or.inl residualSet_cusp0
  · exact Or.inr residualSet_newEnd

theorem slimBoundary_eq :
    extportSlim.residualBoundary = {x | rad x = 3 / 2 ∨ rad x = 2} := by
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
  have hcl : IsClosed {x : carrierW.Carrier | 3 / 2 ≤ rad x ∧ rad x ≤ 2} :=
    (isClosed_le continuous_const continuous_rad).inter
      (isClosed_le continuous_rad continuous_const)
  have hint : interior {x : carrierW.Carrier | 3 / 2 ≤ rad x ∧ rad x ≤ 2} =
      {x | 3 / 2 < rad x ∧ rad x < 2} := by
    apply Subset.antisymm
    · rw [show {x : carrierW.Carrier | 3 / 2 ≤ rad x ∧ rad x ≤ 2} =
          {x | 3 / 2 ≤ rad x} ∩ {x | rad x ≤ 2} from rfl, interior_inter]
      exact fun x hx => ⟨interior_le_rad (by norm_num) hx.1,
        interior_rad_le (by norm_num) hx.2⟩
    · exact interior_maximal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
        ((isOpen_lt continuous_const continuous_rad).inter
          (isOpen_lt continuous_rad continuous_const))
  rw [hcl.frontier_eq, hint]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases h : rad x = 3 / 2
    · exact Or.inl h
    · exact Or.inr (le_antisymm h2 (h3 (lt_of_le_of_ne h1 (Ne.symm h))))
  · rintro (h | h)
    · exact ⟨⟨h.ge, by linarith⟩, fun h' => by linarith⟩
    · exact ⟨⟨by linarith, h.le⟩, fun _ => h.ge⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ExternalPort
