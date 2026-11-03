module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ComponentEquiv
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFacesExist
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeNeighbourhoods
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortJunctions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ExternalPort

instance isEmpty_rowsEdgeEnd : IsEmpty extportRowsW.edge.EdgeEnd :=
  isEmpty_edgeEnd

instance isEmpty_rowsEdgeBaseComponent : IsEmpty extportRowsW.edge.EdgeBaseComponent :=
  isEmpty_edgeBaseComponent

theorem componentEquiv :
    ∃ e : (Fin extportRowsW.edgeModels.intervalCount ⊕
        Fin extportRowsW.edgeModels.circleCount) ≃ extportRowsW.edge.EdgeComponent,
      ∀ s, (e s).1 = extportRowsW.edge.wholeComponent
        (extportRowsW.edgeModels.componentEquiv s) :=
  totalComponentEquiv _ _

theorem isEmpty_edgeComponent : IsEmpty extportRowsW.edge.EdgeComponent := by
  obtain ⟨e, -⟩ := componentEquiv
  refine ⟨fun C => ?_⟩
  rcases e.symm C with i | j
  · exact i.elim0
  · exact j.elim0

theorem vertexCount {V : VertexLayer carrierW} (vlink : VertexModelLink extportRowsW V) :
    V.vertexCount = 3 := by
  rw [vlink.vertexCount_eq]
  rfl

theorem vertexLayer_portLayer :
    ∃ V : VertexLayer carrierW, ∃ vlink : VertexModelLink extportRowsW V,
      ∃ O : PortLayer carrierW portsE V, PortModelLink extportRowsW vlink O ∧
        V.vertexCount = 3 ∧ O.externalOwner 0 ≠ O.externalOwner 1 ∧
        ∀ i, V.vertex (O.externalOwner i) =
          .cuspCore (extportCuspCores.piece i) (extportCuspCores.product i) := by
  obtain ⟨V, vlink, O, olink⟩ := exists_vertexLayer_portLayer extportRowsW
  refine ⟨V, vlink, O, olink, vertexCount vlink, fun h => ?_, olink.owner_vertex⟩
  have h2 := congrArg vlink.index h
  rw [olink.owner_index, olink.owner_index] at h2
  simp at h2

def sharedFace : extportRowsW.SharedFace :=
  ⟨⟨((0 : Fin 1), false), trivial⟩, rfl⟩

theorem sharedFace_eq (σ : extportRowsW.SharedFace) : σ = sharedFace := by
  obtain ⟨⟨⟨j, b⟩, hj⟩, hσ⟩ := σ
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  cases b
  · rfl
  · exfalso
    have hn := (slimEndKind_none_iff (e := ⟨((0 : Fin 1), true), hj⟩)).mpr rfl
    change (extportSlim.endKind ⟨((0 : Fin 1), true), hj⟩).isSome = true at hσ
    rw [hn] at hσ
    exact Bool.false_ne_true hσ

theorem sharedNeighbour :
    extportRowsW.sharedNeighbour sharedFace =
      .inr ⟨1, ⟨extportCuspCores.internalModelFace 1, rfl⟩⟩ :=
  rfl

theorem sharedSet : extportRowsW.sharedSet sharedFace = {x | rad x = 1} :=
  (endSet sharedFace.1).trans rfl

theorem exists_rad_eq {r : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 3) :
    ∃ x : carrierW.Carrier, rad x = r :=
  ⟨scalePt (portsE.torusMap 0 (1, 1)) r, rad_scalePt_of_mem _ h1 h2⟩

theorem sharedSet_nonempty : (extportRowsW.sharedSet sharedFace).Nonempty := by
  rw [sharedSet]
  exact exists_rad_eq (by norm_num) (by norm_num)

theorem collar_target_nonempty (i : Fin 2) : (portsE.collar i).target.Nonempty :=
  ⟨portsE.torusMap i (1, 1), (portsE.collar i).map_source (by
    rw [portsE.source_eq]; change (0 : ℝ) < 1; norm_num)⟩

theorem shared_off_collar_sameCusp :
    (extportRowsW.sharedSet sharedFace).Nonempty ∧
      (closure (portsE.collar 1).target).Nonempty ∧
      Disjoint (extportRowsW.sharedSet sharedFace) (closure (portsE.collar 1).target) :=
  ⟨sharedSet_nonempty, (collar_target_nonempty 1).mono subset_closure,
    extportRowsW.sharedSet_disjoint_closure_collar sharedFace 1⟩

theorem shared_off_collar_otherCusp :
    (extportRowsW.sharedSet sharedFace).Nonempty ∧
      (closure (portsE.collar 0).target).Nonempty ∧
      Disjoint (extportRowsW.sharedSet sharedFace) (closure (portsE.collar 0).target) :=
  ⟨sharedSet_nonempty, (collar_target_nonempty 0).mono subset_closure,
    extportRowsW.sharedSet_disjoint_closure_collar sharedFace 0⟩

theorem shared_cusp_cases :
    (∃ G, extportRowsW.sharedNeighbour sharedFace = .inr ⟨1, G⟩) ∧
      ∀ G, extportRowsW.sharedNeighbour sharedFace ≠ .inr ⟨0, G⟩ := by
  refine ⟨⟨_, sharedNeighbour⟩, fun G h => ?_⟩
  rw [sharedNeighbour] at h
  have h2 := congrArg (fun F : NeighbourFace extportZeroDomains extportCuspCores =>
    match F with
    | .inl _ => (2 : ℕ)
    | .inr G => G.1.val) h
  simp at h2

theorem exists_safe : Nonempty (SafeNeighbourhoods extportRowsW) :=
  exists_safeNeighbourhoods extportRowsW

theorem safe_shared_off_ports (safe : SafeNeighbourhoods extportRowsW) (i : Fin 2) :
    (safe.shared sharedFace : Set carrierW.Carrier).Nonempty ∧
      (portsE.collar i).target.Nonempty ∧
      Disjoint (closure (safe.shared sharedFace : Set carrierW.Carrier))
        (portsE.collar i).target :=
  ⟨sharedSet_nonempty.mono (safe.shared_safe.face_subset sharedFace),
    collar_target_nonempty i, safe.shared_safe.off_external sharedFace i⟩

theorem safe_corner_empty (safe : SafeNeighbourhoods extportRowsW) :
    ⋃ e, safe.corner e = ∅ :=
  iUnion_eq_empty.mpr fun e => isEmptyElim e

theorem sharedShape : extportRowsW.sharedShape sharedFace = .torus :=
  rfl

section SeamFaceCounts

variable {V : VertexLayer carrierW} {vlink : VertexModelLink extportRowsW V}
  {O : PortLayer carrierW portsE V} {circ : CircleRegion carrierW}
  {S : SeamLayer carrierW V circ} {F : FaceLayer carrierW portsE V S O}
  {N : extportRowsW.SharedFace → TopologicalSpace.Opens carrierW.Carrier}

theorem torusSeamCount (sf : SeamFacesLink extportRowsW V vlink O S F N) :
    S.torusSeamCount = 1 := by
  have h := Nat.card_congr sf.torusEquiv
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  rw [h]
  have : Unique {σ : extportRowsW.SharedFace // extportRowsW.sharedShape σ = .torus} :=
    ⟨⟨⟨sharedFace, sharedShape⟩⟩, fun τ => Subtype.ext (sharedFace_eq τ.1)⟩
  exact Nat.card_unique

theorem sphereSeamCount (sf : SeamFacesLink extportRowsW V vlink O S F N) :
    S.sphereSeamCount = 0 := by
  have h := Nat.card_congr sf.sphereEquiv
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  rw [h]
  have : IsEmpty {σ : extportRowsW.SharedFace //
      extportRowsW.sharedShape σ = .sphere} := ⟨fun τ => by
    have h2 := τ.2
    rw [sharedFace_eq τ.1, sharedShape] at h2
    exact FaceShape.noConfusion h2⟩
  exact Nat.card_of_isEmpty

theorem bandModelFace_injective (B : BandRadii) : Injective (bandModelFace B) := by
  intro b b' h
  have h1 : bandEnd B b (1, 1) ∈ range (bandEnd B b') := by
    change bandEnd B b (1, 1) ∈ (bandModelFace B b').1
    rw [← h]
    exact mem_range_self _
  obtain ⟨t, ht⟩ := h1
  have h2 := congrArg (bandCoord B) ht
  rw [bandCoord_bandEnd, bandCoord_bandEnd] at h2
  cases b <;> cases b' <;> simp_all

def bandFaceEquiv (B : BandRadii) : Bool ≃ ModelBoundaryFace (bandPiece B) :=
  Equiv.ofBijective (bandModelFace B) ⟨bandModelFace_injective B, fun G => by
    rcases bandModelFace_cases B G with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩⟩

theorem nat_card_bandFace (B : BandRadii) :
    Nat.card (ModelBoundaryFace (bandPiece B)) = 2 := by
  rw [← Nat.card_congr (bandFaceEquiv B), Nat.card_eq_fintype_card, Fintype.card_bool]

theorem nat_card_rowFace (a : extportRowsW.slim.RowIndex) :
    Nat.card (ModelBoundaryFace (extportRowsW.rowPiece a)) = 2 := by
  rcases a with i | b | j
  · exact i.elim0
  · exact nat_card_bandFace (cuspRadii b)
  · exact nat_card_bandFace slimRadii

theorem faceCount (sf : SeamFacesLink extportRowsW V vlink O S F N) : F.faceCount = 6 := by
  have hv : ∀ v : Fin V.vertexCount, Nat.card (ModelBoundaryFace (V.vertex v).piece) = 2 :=
    fun v => by
      rw [vlink.vertex_piece v]
      exact nat_card_rowFace _
  have : ∀ v : Fin V.vertexCount, Finite (ModelBoundaryFace (V.vertex v).piece) := fun v =>
    Nat.finite_of_card_ne_zero (by rw [hv v]; norm_num)
  have h := Nat.card_congr sf.faceEquiv
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_sigma] at h
  rw [h]
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [vertexCount vlink]

end SeamFaceCounts

theorem seams_faces {V : VertexLayer carrierW} (vlink : VertexModelLink extportRowsW V)
    {O : PortLayer carrierW portsE V} (olink : PortModelLink extportRowsW vlink O)
    (circ : CircleRegion carrierW)
    (N : extportRowsW.SharedFace → TopologicalSpace.Opens carrierW.Carrier)
    (hN : SharedSafe extportRowsW N) :
    ∃ S : SeamLayer carrierW V circ, ∃ F : FaceLayer carrierW portsE V S O,
      Nonempty (SeamFacesLink extportRowsW V vlink O S F N) ∧
      S.torusSeamCount = 1 ∧ S.sphereSeamCount = 0 ∧ F.faceCount = 6 ∧
      (∀ i, ∃ f, F.faceKind f = .external i ∧ F.face f = range (portsE.torusMap i)) ∧
      ∀ (c : Fin S.torusSeamCount) (b : Bool), ∃ f, F.faceKind f = .torusSeam c b := by
  obtain ⟨S, F, ⟨sf⟩⟩ := exists_seams_faces extportRowsW V vlink circ O olink N hN
  refine ⟨S, F, ⟨sf⟩, torusSeamCount sf, sphereSeamCount sf, faceCount sf, ?_, ?_⟩
  · intro i
    obtain ⟨f, hf⟩ := F.external_face i
    exact ⟨f, hf, (F.face_external f i hf).1⟩
  · intro c b
    obtain ⟨f, -, hf⟩ := F.torusSeam_face c b (sf.torusOwner c b) (sf.torusSide_eq c b)
    exact ⟨f, hf⟩

def circleFaceFn : Fin 2 → extportRowsW.CircleFace :=
  ![.horizontal newEndFace, .horizontal cusp0Face]

def circleFaceIdx : extportRowsW.CircleFace → Fin 2
  | .horizontal (.inl _) => 1
  | .horizontal (.inr _) => 0
  | .vertical c => isEmptyElim c

def circleFaceEquiv : Fin 2 ≃ extportRowsW.CircleFace where
  toFun := circleFaceFn
  invFun := circleFaceIdx
  left_inv i := by
    fin_cases i <;> rfl
  right_inv f := by
    rcases f with F | c
    · rcases residualFace_cases F with rfl | rfl <;> rfl
    · exact isEmptyElim c

theorem circleFaceEquiv_zero : circleFaceEquiv 0 = .horizontal newEndFace :=
  rfl

theorem circleFaceEquiv_one : circleFaceEquiv 1 = .horizontal cusp0Face :=
  rfl

theorem circleFace_cases (f : extportRowsW.CircleFace) :
    f = .horizontal newEndFace ∨ f = .horizontal cusp0Face := by
  rw [← circleFaceEquiv.apply_symm_apply f]
  generalize circleFaceEquiv.symm f = i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem nat_card_circleFace : Nat.card extportRowsW.CircleFace = 2 := by
  rw [← Nat.card_congr circleFaceEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem baseTrace_horizontal {F : extportSlim.ResidualFace} {ρ : ℝ}
    (hF : extportSlim.residualSet F = {x | rad x = ρ}) (h1 : 3 / 2 ≤ ρ) (h2 : ρ ≤ 2) :
    extportRowsW.baseTrace (.horizontal F) = {c | ‖c.val‖ = ρ} := by
  ext c
  constructor
  · intro hc
    have hc' : extportCircle.fibre c ⊆ extportSlim.residualSet F := hc.2
    rw [hF] at hc'
    exact fibre_subset_rad_eq_iff.mp hc'
  · intro h
    have h' : ‖c.val‖ = ρ := h
    refine ⟨?_, ?_⟩
    · change 3 / 2 ≤ ‖c.val‖ ∧ ‖c.val‖ ≤ 2
      rw [h']
      exact ⟨h1, h2⟩
    · change extportCircle.fibre c ⊆ extportSlim.residualSet F
      rw [hF]
      exact fibre_subset_rad_eq_iff.mpr h'

theorem baseTrace_newEnd :
    extportRowsW.baseTrace (.horizontal newEndFace) = {c | ‖c.val‖ = 3 / 2} :=
  baseTrace_horizontal residualSet_newEnd le_rfl (by norm_num)

theorem baseTrace_cusp0 :
    extportRowsW.baseTrace (.horizontal cusp0Face) = {c | ‖c.val‖ = 2} :=
  baseTrace_horizontal residualSet_cusp0 (by norm_num) le_rfl

theorem frontier_cbase :
    frontier extportRowsW.circle.cbase = {c | ‖c.val‖ = 3 / 2} ∪ {c | ‖c.val‖ = 2} := by
  rw [extportRowsW.frontier_cbase_eq_iUnion_baseTrace, ← baseTrace_newEnd,
    ← baseTrace_cusp0]
  ext c
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨f, hf⟩
    rcases circleFace_cases f with rfl | rfl
    · exact Or.inl hf
    · exact Or.inr hf
  · rintro (h | h)
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩

theorem baseTrace_atlas_one_label {c : extportRowsW.circle.Base}
    (hc : c ∈ frontier extportRowsW.circle.cbase) :
    ∃ U : TopologicalSpace.Opens extportRowsW.circle.Base, c ∈ U ∧
      ∃ L : Finset extportRowsW.CircleFace, (∀ f, f ∈ L ↔ c ∈ extportRowsW.baseTrace f) ∧
        L.card = 1 := by
  obtain ⟨U, hcU, L, -, hL, -⟩ := extportRowsW.labelled_baseTrace_atlas hc
  refine ⟨U, hcU, L, hL, ?_⟩
  rw [frontier_cbase] at hc
  rw [Finset.card_eq_one]
  rcases hc with h | h
  · refine ⟨.horizontal newEndFace, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun f hf => ?_⟩⟩
    · rw [hL, baseTrace_newEnd]
      exact h
    · rw [hL] at hf
      rcases circleFace_cases f with rfl | rfl
      · rfl
      · rw [baseTrace_cusp0] at hf
        change ‖c.val‖ = 2 at hf
        change ‖c.val‖ = 3 / 2 at h
        rw [h] at hf
        norm_num at hf
  · refine ⟨.horizontal cusp0Face, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun f hf => ?_⟩⟩
    · rw [hL, baseTrace_cusp0]
      exact h
    · rw [hL] at hf
      rcases circleFace_cases f with rfl | rfl
      · rw [baseTrace_newEnd] at hf
        change ‖c.val‖ = 3 / 2 at hf
        change ‖c.val‖ = 2 at h
        rw [h] at hf
        norm_num at hf
      · rfl

theorem exists_globalFaces : Nonempty (GlobalFaceFunctionsWithLocalCorners extportRowsW) :=
  exists_globalFaceFunctions extportRowsW

theorem globalFaces_card (GF : GlobalFaceFunctionsWithLocalCorners extportRowsW) : Nat.card GF.Face = 2 :=
  (Nat.card_congr GF.actualFace).trans nat_card_circleFace

theorem globalFaces_no_double_zero (GF : GlobalFaceFunctionsWithLocalCorners extportRowsW)
    {c : extportRowsW.circle.Base} (hc : c ∈ GF.base) {f f' : GF.Face} (hne : f ≠ f')
    (h0 : GF.fn f c = 0) (h0' : GF.fn f' c = 0) : False := by
  obtain ⟨e, -⟩ := GF.double_registered c hc f f' hne h0 h0'
  exact isEmptyElim e

theorem globalFaces_zero (GF : GlobalFaceFunctionsWithLocalCorners extportRowsW) (i : Fin 2) :
    {c | c ∈ extportRowsW.circle.cbase ∧
        GF.fn (GF.actualFace.symm (circleFaceEquiv i)) c = 0} =
      {c | ‖c.val‖ = ![3 / 2, 2] i} := by
  rw [GF.face_eq, Equiv.apply_symm_apply]
  fin_cases i
  · exact baseTrace_newEnd
  · exact baseTrace_cusp0

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ExternalPort
