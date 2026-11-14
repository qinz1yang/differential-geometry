module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortCircle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortRegions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ExternalPort

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem cover :
    (⋃ a, allPieces extportSlim extportEdgeBundle extportCircle a) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
  have hb := rad_bounds x
  by_cases h1 : rad x ≤ 1
  · refine ⟨.inl (.inr (.inl 1)), ?_⟩
    change x ∈ range (cuspPiece 1).map
    rw [range_cuspPiece_one]
    exact h1
  by_cases h2 : rad x ≤ 3 / 2
  · refine ⟨.inl (.inr (.inr (0 : Fin 1))), ?_⟩
    change x ∈ range slimPiece.map
    rw [range_slimPiece]
    exact ⟨by linarith, h2⟩
  by_cases h3 : rad x ≤ 2
  · refine ⟨.inr false, ?_⟩
    change x ∈ extportCircle.region
    rw [extportCircle_region]
    exact ⟨by linarith, h3⟩
  · refine ⟨.inl (.inr (.inl 0)), ?_⟩
    change x ∈ range (cuspPiece 0).map
    rw [range_cuspPiece_zero]
    change 2 ≤ rad x
    linarith

def pieceIv : extportSlim.RowIndex ⊕ Bool → ℝ × ℝ
  | .inl (.inl _) => (7, 8)
  | .inl (.inr (.inl b)) => if b = 0 then (2, 4) else (0, 1)
  | .inl (.inr (.inr _)) => (1, 3 / 2)
  | .inr true => (5, 6)
  | .inr false => (3 / 2, 2)

theorem interior_allPieces (a : extportSlim.RowIndex ⊕ Bool) :
    interior (allPieces extportSlim extportEdgeBundle extportCircle a) ⊆
      {x | (pieceIv a).1 < rad x ∧ rad x < (pieceIv a).2} := by
  intro x hx
  have hb := rad_bounds x
  rcases a with (i | b | j) | c
  · exact i.elim0
  · rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
    · change x ∈ interior (range (cuspPiece 0).map) at hx
      rw [range_cuspPiece_zero] at hx
      have h := interior_le_rad (by norm_num) hx
      exact ⟨h, by change rad x < 4; linarith⟩
    · change x ∈ interior (range (cuspPiece 1).map) at hx
      rw [range_cuspPiece_one] at hx
      have h := interior_rad_le (by norm_num) hx
      exact ⟨by change (0 : ℝ) < rad x; linarith, h⟩
  · change x ∈ interior (range slimPiece.map) at hx
    rw [range_slimPiece,
      show {x : carrierW.Carrier | 1 ≤ rad x ∧ rad x ≤ 3 / 2} =
        {x | 1 ≤ rad x} ∩ {x | rad x ≤ 3 / 2} from rfl, interior_inter] at hx
    exact ⟨interior_le_rad (c := 1) (by norm_num) hx.1,
      interior_rad_le (c := 3 / 2) (by norm_num) hx.2⟩
  · cases c
    · change x ∈ interior extportCircle.region at hx
      rw [extportCircle_region,
        show {x : carrierW.Carrier | 3 / 2 ≤ rad x ∧ rad x ≤ 2} =
          {x | 3 / 2 ≤ rad x} ∩ {x | rad x ≤ 2} from rfl, interior_inter] at hx
      exact ⟨interior_le_rad (c := 3 / 2) (by norm_num) hx.1,
        interior_rad_le (c := 2) (by norm_num) hx.2⟩
    · change x ∈ interior extportEdgeBundle.edgePiece at hx
      rw [extportEdge_edgePiece, interior_empty] at hx
      exact hx.elim

theorem pieceIv_sep (a a' : extportSlim.RowIndex ⊕ Bool) (hne : a ≠ a') :
    (pieceIv a).2 ≤ (pieceIv a').1 ∨ (pieceIv a').2 ≤ (pieceIv a).1 := by
  rcases a with (i | b | j) | c
  · exact i.elim0
  · rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
    rcases a' with (i' | b' | j') | c'
    all_goals first
      | exact i'.elim0
      | (rcases Fin.exists_fin_two.mp ⟨b', rfl⟩ with rfl | rfl <;>
          first | exact absurd rfl hne | norm_num [pieceIv])
      | (cases c' <;> norm_num [pieceIv])
      | norm_num [pieceIv]
  · rcases a' with (i' | b' | j') | c'
    · exact i'.elim0
    · rcases Fin.exists_fin_two.mp ⟨b', rfl⟩ with rfl | rfl <;> norm_num [pieceIv]
    · exact absurd (by rw [Subsingleton.elim (α := Fin 1) j j']) hne
    · cases c' <;> norm_num [pieceIv]
  · rcases a' with (i' | b' | j') | c'
    · exact i'.elim0
    · cases c <;> rcases Fin.exists_fin_two.mp ⟨b', rfl⟩ with rfl | rfl <;>
        norm_num [pieceIv]
    · cases c <;> norm_num [pieceIv]
    · cases c <;> cases c' <;> first | exact absurd rfl hne | norm_num [pieceIv]

theorem interiors_disjoint :
    Pairwise fun a a' : extportSlim.RowIndex ⊕ Bool =>
      Disjoint (interior (allPieces extportSlim extportEdgeBundle extportCircle a))
        (interior (allPieces extportSlim extportEdgeBundle extportCircle a')) := by
  intro a a' hne
  refine Set.disjoint_left.mpr fun x hx hx' => ?_
  have h1 := interior_allPieces a hx
  have h2 := interior_allPieces a' hx'
  rcases pieceIv_sep a a' hne with h | h
  · linarith [h1.2, h2.1]
  · linarith [h1.1, h2.2]

def baseRadialFn (a σ : ℝ) (c : circleBaseOpens) : ℝ := a + σ * ‖c.val‖ ^ 2

theorem contMDiff_baseRadialFn (a σ : ℝ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (baseRadialFn a σ) := by
  have h : ContDiff ℝ ∞ (fun p : E2 => a + σ * ‖p‖ ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  exact h.contMDiff.comp contMDiff_subtype_val

theorem hasMFDerivAt_baseRadialFn (a σ : ℝ) (c : circleBaseOpens) :
    HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (baseRadialFn a σ) c
      ((σ • (2 • (innerSL ℝ c.val).comp (ContinuousLinearMap.id ℝ E2))).comp
        (ContinuousLinearMap.id ℝ E2)) := by
  have hF : HasFDerivAt (fun p : E2 => a + σ * ‖p‖ ^ 2)
      (σ • (2 • (innerSL ℝ c.val).comp (ContinuousLinearMap.id ℝ E2))) c.val :=
    ((hasFDerivAt_id c.val).norm_sq.const_mul σ).const_add a
  have hM : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun p : E2 => a + σ * ‖p‖ ^ 2) c.val
      (σ • (2 • (innerSL ℝ c.val).comp (ContinuousLinearMap.id ℝ E2))) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hF
  exact hM.comp c (hasMFDerivAt_subtype_val (I := 𝓡 2) circleBaseOpens c)

theorem mfderiv_baseRadialFn_self (a σ : ℝ) (c : circleBaseOpens) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (baseRadialFn a σ) c c.val = σ * (2 * ‖c.val‖ ^ 2) := by
  rw [(hasMFDerivAt_baseRadialFn a σ c).mfderiv]
  change σ * ((2 : ℕ) • inner ℝ c.val c.val) = _
  rw [real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat]
  rfl

def faceFn :
    CircleFaceLabel extportSlim.ResidualFace extportEdgeBundle.EdgeBaseComponent →
      circleBaseOpens → ℝ
  | .horizontal (.inl _) => baseRadialFn (-4) 1
  | .horizontal (.inr _) => baseRadialFn (9 / 4) (-1)
  | .vertical c => isEmptyElim c

theorem frontier_circleCbase {c : circleBaseOpens}
    (hc : c ∈ frontier circleCbase) : ‖c.val‖ = 3 / 2 ∨ ‖c.val‖ = 2 := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {z | 3 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
  let f : circleBaseOpens → EuclideanSpace ℝ (Fin 2) := fun x => x.val
  have hf : IsOpenMap f := circleBaseOpens.2.isOpenMap_subtype_val
  have hpre : f ⁻¹' frontier A = frontier (f ⁻¹' A) :=
    hf.preimage_frontier_eq_frontier_preimage continuous_subtype_val A
  have hc' : c.val ∈ frontier A := by
    have h : c ∈ frontier (f ⁻¹' A) := hc
    rw [← hpre] at h
    exact h
  rw [frontier_radialAnnulus (E := EuclideanSpace ℝ (Fin 2)) (a := 3 / 2) (b := 2)
    (by norm_num) (by norm_num)] at hc'
  simpa [A] using hc'

theorem fibre_subset_rad_eq_iff {c : circleBaseOpens} {ρ : ℝ} :
    extportCircle.fibre c ⊆ {x | rad x = ρ} ↔ ‖c.val‖ = ρ := by
  constructor
  · intro h
    have h1 := h (circlePoint_mem_fibre c 1)
    change rad (circlePoint c 1) = ρ at h1
    rwa [rad_circlePoint] at h1
  · intro h x hx
    change rad x = ρ
    rw [rad_of_mem_fibre hx, h]

theorem exists_local_face_of_radial_defining_function (c : circleBaseOpens) (F : extportSlim.ResidualFace) (ρ a σ : ℝ)
    (U : TopologicalSpace.Opens circleBaseOpens) (hc : ‖c.val‖ = ρ)
    (hρ : 0 < ρ) (hσ : σ ≠ 0) (hφ : faceFn (.horizontal F) = baseRadialFn a σ)
    (hF : extportSlim.residualSet F = {x | rad x = ρ}) (hzero : a + σ * ρ ^ 2 = 0)
    (hU : circleCbase ∩ U = {c' | c' ∈ U ∧ baseRadialFn a σ c' ≤ 0}) :
    ∃ (L : Finset (CircleFaceLabel extportSlim.ResidualFace
        extportEdgeBundle.EdgeBaseComponent))
      (φ : CircleFaceLabel extportSlim.ResidualFace extportEdgeBundle.EdgeBaseComponent →
        circleBaseOpens → ℝ),
      1 ≤ L.card ∧ L.card ≤ 2 ∧
      (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
        {c' | c' ∈ U ∧ c' ∈ circleCbase ∧ φ f c' = 0} =
          {c' | c' ∈ U ∧ c' ∈ circleCbase ∧
            extportCircle.fibre c' ⊆ circleFaceSet extportSlim extportEdgeBundle f}) ∧
      (Surjective fun w : TangentSpace (𝓡 2) c =>
        fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
      circleCbase ∩ U = {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} := by
  have hsq : ∀ c' : circleBaseOpens, baseRadialFn a σ c' = 0 ↔ ‖c'.val‖ = ρ := by
    intro c'
    constructor
    · intro h0
      have h1 : σ * (‖c'.val‖ ^ 2 - ρ ^ 2) = 0 := by
        rw [baseRadialFn] at h0
        linarith
      exact Analysis.Parabolic.TensorSpectral.eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) hρ.le
        (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hσ))
    · intro h
      rw [baseRadialFn, h, hzero]
  refine ⟨{.horizontal F}, faceFn, by simp, by simp, ?_, ?_, ?_⟩
  · intro f hf
    rw [Finset.mem_singleton] at hf
    subst hf
    rw [hφ]
    refine ⟨(contMDiff_baseRadialFn a σ).contMDiffOn, (hsq c).mpr hc, ?_⟩
    ext c'
    simp only [Set.mem_ofPred_eq]
    change _ ↔ c' ∈ U ∧ c' ∈ circleCbase ∧
      extportCircle.fibre c' ⊆ extportSlim.residualSet F
    rw [hF, fibre_subset_rad_eq_iff, hsq]
  · intro g
    set f₀ : ({.horizontal F} : Finset (CircleFaceLabel extportSlim.ResidualFace
      extportEdgeBundle.EdgeBaseComponent)) := ⟨.horizontal F, Finset.mem_singleton_self _⟩
    have hD : σ * (2 * ‖c.val‖ ^ 2) ≠ 0 :=
      mul_ne_zero hσ (mul_ne_zero two_ne_zero (pow_ne_zero 2 (by rw [hc]; exact hρ.ne')))
    let r : ℝ := g f₀
    refine ⟨(r / (σ * (2 * ‖c.val‖ ^ 2))) • c.val, ?_⟩
    funext ⟨f, hf⟩
    have hf' : f = .horizontal F := Finset.mem_singleton.mp hf
    subst hf'
    change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (faceFn (.horizontal F)) c
      ((r / (σ * (2 * ‖c.val‖ ^ 2))) • c.val) = r
    rw [hφ, (hasMFDerivAt_baseRadialFn a σ c).mfderiv]
    change σ * ((2 : ℕ) • inner ℝ c.val ((r / (σ * (2 * ‖c.val‖ ^ 2))) • c.val)) = r
    rw [inner_smul_right, real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat]
    have hn : ‖c.val‖ ≠ 0 := by rw [hc]; exact hρ.ne'
    field_simp
  · rw [hU]
    ext c'
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, hφ]

theorem local_faces : ∀ c ∈ frontier extportCircle.cbase,
    ∃ U : TopologicalSpace.Opens extportCircle.Base, c ∈ U ∧
      ∃ (L : Finset (CircleFaceLabel extportSlim.ResidualFace
          extportEdgeBundle.EdgeBaseComponent))
        (φ : CircleFaceLabel extportSlim.ResidualFace extportEdgeBundle.EdgeBaseComponent →
          extportCircle.Base → ℝ),
        1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
          {c' | c' ∈ U ∧ c' ∈ extportCircle.cbase ∧ φ f c' = 0} =
            {c' | c' ∈ U ∧ c' ∈ extportCircle.cbase ∧
              extportCircle.fibre c' ⊆
                circleFaceSet extportSlim extportEdgeBundle f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
        extportCircle.cbase ∩ U = {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} := by
  intro c hc
  have hcont : Continuous fun c' : circleBaseOpens => ‖c'.val‖ :=
    continuous_norm.comp continuous_subtype_val
  rcases frontier_circleCbase hc with h | h
  · refine ⟨⟨{c' | ‖c'.val‖ < 7 / 4}, isOpen_lt hcont continuous_const⟩,
      (show ‖c.val‖ < 7 / 4 by rw [h]; norm_num), ?_⟩
    refine exists_local_face_of_radial_defining_function c newEndFace (3 / 2) (9 / 4) (-1) _
      h (by norm_num) (by norm_num) rfl
      residualSet_newEnd (by norm_num) ?_
    ext c'
    simp only [mem_inter_iff, Set.mem_ofPred_eq, baseRadialFn]
    change (3 / 2 ≤ ‖c'.val‖ ∧ ‖c'.val‖ ≤ 2) ∧ ‖c'.val‖ < 7 / 4 ↔
      ‖c'.val‖ < 7 / 4 ∧ 9 / 4 + -1 * ‖c'.val‖ ^ 2 ≤ 0
    have h0 := norm_nonneg c'.val
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      exact ⟨h3, by nlinarith⟩
    · rintro ⟨h3, h4⟩
      refine ⟨⟨?_, by linarith⟩, h3⟩
      by_contra hlt
      rw [not_le] at hlt
      nlinarith
  · refine ⟨⟨{c' | 7 / 4 < ‖c'.val‖}, isOpen_lt continuous_const hcont⟩,
      (show 7 / 4 < ‖c.val‖ by rw [h]; norm_num), ?_⟩
    refine exists_local_face_of_radial_defining_function c cusp0Face 2 (-4) 1 _
      h (by norm_num) (by norm_num) rfl
      residualSet_cusp0 (by norm_num) ?_
    ext c'
    simp only [mem_inter_iff, Set.mem_ofPred_eq, baseRadialFn]
    change (3 / 2 ≤ ‖c'.val‖ ∧ ‖c'.val‖ ≤ 2) ∧ 7 / 4 < ‖c'.val‖ ↔
      7 / 4 < ‖c'.val‖ ∧ -4 + 1 * ‖c'.val‖ ^ 2 ≤ 0
    have h0 := norm_nonneg c'.val
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩
      exact ⟨h3, by nlinarith⟩
    · rintro ⟨h3, h4⟩
      refine ⟨⟨by linarith, ?_⟩, h3⟩
      by_contra hlt
      rw [not_le] at hlt
      nlinarith

theorem extportEdge_vertical : extportEdgeBundle.vertical = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro x ⟨y, -, -⟩
  exact TopologicalSpace.Opens.mem_bot.mp y.2

theorem shared_eq : ∀ e F, extportSlim.endKind e = some F →
    extportSlim.endSet e = neighbourSet F := by
  intro e F h
  obtain ⟨he, rfl⟩ := (extportSlim_endKind_some_iff (e := e) (F := F)).mp h
  rw [endSet, he, bandEndRadius_slim_false, neighbourSet_shared]

theorem shared_removed : ∀ σ : SharedFace extportSlim,
    extportSlim.endSet σ.1 ⊆
      Topology.relInterior (Decomposition.zeroCuspComplement extportZeroDomains extportCuspCores) extportSlim.union := by
  intro σ
  have he : σ.1.1.2 = false := by
    obtain ⟨F, hF⟩ := Option.isSome_iff_exists.mp σ.2
    exact ((extportSlim_endKind_some_iff (e := σ.1) (F := F)).mp hF).1
  rw [endSet, he, bandEndRadius_slim_false, relInt_junctionRegion_slim]
  intro x hx
  change rad x = 1 at hx
  exact ⟨hx.ge, by rw [hx]; norm_num⟩

theorem region_boundary :
    extportCircle.region ∩ extportSlim.residualBoundary =
      extportSlim.residualBoundary \
        Topology.relInterior extportSlim.residualBoundary extportEdgeBundle.horizontalDisks := by
  have hH : extportEdgeBundle.horizontalDisks = ∅ :=
    Set.iUnion_eq_empty.mpr fun e => isEmptyElim e
  rw [hH, relInt_empty, sdiff_empty, extportCircle_region, slimBoundary_eq]
  ext x
  simp only [mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h <;> constructor <;> linarith

theorem slim :
    extportSlim.union ∩ Decomposition.slimExcisedRegion extportSlim =
      ⋃ e : extportSlim.NewEnd, extportSlim.endSet e.1 := by
  have hnew : ∀ e : extportSlim.NewEnd,
      extportSlim.endSet e.1 = {x | rad x = 3 / 2} := by
    intro e
    rw [endSet, (slimEndKind_none_iff (e := e.1)).mp e.2]
    rfl
  rw [slimUnion, slimBoundaryRegion_eq]
  ext x
  simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨slimNewEnd, ?_⟩
    rw [hnew]
    change rad x = 3 / 2
    linarith
  · rintro ⟨e, he⟩
    rw [hnew] at he
    change rad x = 3 / 2 at he
    constructor <;> constructor <;> linarith

def extportJunctions :
    Junctions carrierW portsE extportZeroDomains extportCuspCores
      extportSlim extportEdgeBundle extportCircle where
  cover := cover
  interiors_disjoint := interiors_disjoint
  shared_eq := shared_eq
  zero_cusp_disjoint i := i.elim0
  horizontal := isEmptyElim
  horizontal_disk e := isEmptyElim e
  edge_faces F := by
    rw [extportEdge_edgePiece, empty_inter]
    exact (Set.iUnion_eq_empty.mpr fun e => isEmptyElim e).symm
  rimBase := isEmptyElim
  rimBase_smooth x _ := isEmptyElim x
  rim_fibre c _ := isEmptyElim c
  edge_region := by rw [extportEdge_edgePiece, empty_inter, extportEdge_vertical]
  local_faces := local_faces
  region_eq := by rw [edgeBoundaryRegion_eq, extportCircle_region]
  frontier_slimExcisedRegion_eq_residualBoundary := frontier_slimBoundaryRegion_eq_slimBoundary
  region_boundary := region_boundary
  slim_union_inter_slimExcisedRegion_eq_iUnion_endSet := slim
  shared_removed := shared_removed

def extportTubes : LabelledCornerTubes extportJunctions where
  base e := isEmptyElim e
  rimBase_mem e := isEmptyElim e
  chart e := isEmptyElim e
  chart_source e := isEmptyElim e
  chart_center e := isEmptyElim e
  tube_source e := isEmptyElim e
  tube_near e := isEmptyElim e
  height_eq e := isEmptyElim e
  face_eq e := isEmptyElim e
  descended e := isEmptyElim e
  descended_smooth e := isEmptyElim e
  descended_regular e := isEmptyElim e
  descended_eq e := isEmptyElim e
  vertex_side {e} := isEmptyElim e
  edge_side {e} := isEmptyElim e
  region_side {e} := isEmptyElim e

def extportRowsW : Rows carrierW portsE where
  zero := extportZeroDomains
  cusp := extportCuspCores
  slim := extportSlim
  edge := extportEdgeBundle
  edgeModels := extportEdgeModels
  circle := extportCircle
  junctions := extportJunctions
  labelledTubes := extportTubes

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ExternalPort
