module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ComponentEquiv
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFacesExist
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeNeighbourhoods
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortCircle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortRegions
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Existence
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainWitness
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleSlimRatioSets

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortIncidence

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem cover :
    (⋃ a, allPieces ExternalPortRegions.extportSlim ExternalPortRegions.extportEdgeBundle extportCircle a) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
  have hb := ExternalPortCusps.rad_bounds x
  by_cases h1 : ExternalPortCusps.rad x ≤ 1
  · refine ⟨.inl (.inr (.inl 1)), ?_⟩
    change x ∈ range (ExternalPortCusps.cuspPiece 1).map
    rw [ExternalPortCusps.range_cuspPiece_one]
    exact h1
  by_cases h2 : ExternalPortCusps.rad x ≤ 3 / 2
  · refine ⟨.inl (.inr (.inr (0 : Fin 1))), ?_⟩
    change x ∈ range ExternalPortRegions.slimPiece.map
    rw [ExternalPortRegions.range_slimPiece]
    exact ⟨by linarith, h2⟩
  by_cases h3 : ExternalPortCusps.rad x ≤ 2
  · refine ⟨.inr false, ?_⟩
    change x ∈ extportCircle.region
    rw [extportCircle_region]
    exact ⟨by linarith, h3⟩
  · refine ⟨.inl (.inr (.inl 0)), ?_⟩
    change x ∈ range (ExternalPortCusps.cuspPiece 0).map
    rw [ExternalPortCusps.range_cuspPiece_zero]
    change 2 ≤ ExternalPortCusps.rad x
    linarith

def pieceIv : ExternalPortRegions.extportSlim.RowIndex ⊕ Bool → ℝ × ℝ
  | .inl (.inl _) => (7, 8)
  | .inl (.inr (.inl b)) => if b = 0 then (2, 4) else (0, 1)
  | .inl (.inr (.inr _)) => (1, 3 / 2)
  | .inr true => (5, 6)
  | .inr false => (3 / 2, 2)

theorem interior_allPieces (a : ExternalPortRegions.extportSlim.RowIndex ⊕ Bool) :
    interior (allPieces ExternalPortRegions.extportSlim ExternalPortRegions.extportEdgeBundle extportCircle a) ⊆
      {x | (pieceIv a).1 < ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x < (pieceIv a).2} := by
  intro x hx
  have hb := ExternalPortCusps.rad_bounds x
  rcases a with (i | b | j) | c
  · exact i.elim0
  · rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
    · change x ∈ interior (range (ExternalPortCusps.cuspPiece 0).map) at hx
      rw [ExternalPortCusps.range_cuspPiece_zero] at hx
      have h := interior_le_rad (by norm_num) hx
      exact ⟨h, by change ExternalPortCusps.rad x < 4; linarith⟩
    · change x ∈ interior (range (ExternalPortCusps.cuspPiece 1).map) at hx
      rw [ExternalPortCusps.range_cuspPiece_one] at hx
      have h := interior_rad_le (by norm_num) hx
      exact ⟨by change (0 : ℝ) < ExternalPortCusps.rad x; linarith, h⟩
  · change x ∈ interior (range ExternalPortRegions.slimPiece.map) at hx
    rw [ExternalPortRegions.range_slimPiece,
      show {x : ExternalPortCusps.carrierW.Carrier | 1 ≤ ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x ≤ 3 / 2} =
        {x | 1 ≤ ExternalPortCusps.rad x} ∩ {x | ExternalPortCusps.rad x ≤ 3 / 2} from rfl, interior_inter] at hx
    exact ⟨interior_le_rad (c := 1) (by norm_num) hx.1,
      interior_rad_le (c := 3 / 2) (by norm_num) hx.2⟩
  · cases c
    · change x ∈ interior extportCircle.region at hx
      rw [extportCircle_region,
        show {x : ExternalPortCusps.carrierW.Carrier | 3 / 2 ≤ ExternalPortCusps.rad x ∧ ExternalPortCusps.rad x ≤ 2} =
          {x | 3 / 2 ≤ ExternalPortCusps.rad x} ∩ {x | ExternalPortCusps.rad x ≤ 2} from rfl, interior_inter] at hx
      exact ⟨interior_le_rad (c := 3 / 2) (by norm_num) hx.1,
        interior_rad_le (c := 2) (by norm_num) hx.2⟩
    · change x ∈ interior ExternalPortRegions.extportEdgeBundle.edgePiece at hx
      rw [ExternalPortRegions.extportEdge_edgePiece, interior_empty] at hx
      exact hx.elim

theorem pieceIv_sep (a a' : ExternalPortRegions.extportSlim.RowIndex ⊕ Bool) (hne : a ≠ a') :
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
    Pairwise fun a a' : ExternalPortRegions.extportSlim.RowIndex ⊕ Bool =>
      Disjoint (interior (allPieces ExternalPortRegions.extportSlim ExternalPortRegions.extportEdgeBundle extportCircle a))
        (interior (allPieces ExternalPortRegions.extportSlim ExternalPortRegions.extportEdgeBundle extportCircle a')) := by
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
    CircleFaceLabel ExternalPortRegions.extportSlim.ResidualFace ExternalPortRegions.extportEdgeBundle.EdgeBaseComponent →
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
    extportCircle.fibre c ⊆ {x | ExternalPortCusps.rad x = ρ} ↔ ‖c.val‖ = ρ := by
  constructor
  · intro h
    have h1 := h (circlePoint_mem_fibre c 1)
    change ExternalPortCusps.rad (circlePoint c 1) = ρ at h1
    rwa [rad_circlePoint] at h1
  · intro h x hx
    change ExternalPortCusps.rad x = ρ
    rw [rad_of_mem_fibre hx, h]

theorem exists_local_face_of_radial_defining_function (c : circleBaseOpens) (F : ExternalPortRegions.extportSlim.ResidualFace) (ρ a σ : ℝ)
    (U : TopologicalSpace.Opens circleBaseOpens) (hc : ‖c.val‖ = ρ)
    (hρ : 0 < ρ) (hσ : σ ≠ 0) (hφ : faceFn (.horizontal F) = baseRadialFn a σ)
    (hF : ExternalPortRegions.extportSlim.residualSet F = {x | ExternalPortCusps.rad x = ρ}) (hzero : a + σ * ρ ^ 2 = 0)
    (hU : circleCbase ∩ U = {c' | c' ∈ U ∧ baseRadialFn a σ c' ≤ 0}) :
    ∃ (L : Finset (CircleFaceLabel ExternalPortRegions.extportSlim.ResidualFace
        ExternalPortRegions.extportEdgeBundle.EdgeBaseComponent))
      (φ : CircleFaceLabel ExternalPortRegions.extportSlim.ResidualFace ExternalPortRegions.extportEdgeBundle.EdgeBaseComponent →
        circleBaseOpens → ℝ),
      1 ≤ L.card ∧ L.card ≤ 2 ∧
      (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
        {c' | c' ∈ U ∧ c' ∈ circleCbase ∧ φ f c' = 0} =
          {c' | c' ∈ U ∧ c' ∈ circleCbase ∧
            extportCircle.fibre c' ⊆ circleFaceSet ExternalPortRegions.extportSlim ExternalPortRegions.extportEdgeBundle f}) ∧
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
      exact Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) hρ.le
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
      extportCircle.fibre c' ⊆ ExternalPortRegions.extportSlim.residualSet F
    rw [hF, fibre_subset_rad_eq_iff, hsq]
  · intro g
    set f₀ : ({.horizontal F} : Finset (CircleFaceLabel ExternalPortRegions.extportSlim.ResidualFace
      ExternalPortRegions.extportEdgeBundle.EdgeBaseComponent)) := ⟨.horizontal F, Finset.mem_singleton_self _⟩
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
      ∃ (L : Finset (CircleFaceLabel ExternalPortRegions.extportSlim.ResidualFace
          ExternalPortRegions.extportEdgeBundle.EdgeBaseComponent))
        (φ : CircleFaceLabel ExternalPortRegions.extportSlim.ResidualFace ExternalPortRegions.extportEdgeBundle.EdgeBaseComponent →
          extportCircle.Base → ℝ),
        1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
          {c' | c' ∈ U ∧ c' ∈ extportCircle.cbase ∧ φ f c' = 0} =
            {c' | c' ∈ U ∧ c' ∈ extportCircle.cbase ∧
              extportCircle.fibre c' ⊆
                circleFaceSet ExternalPortRegions.extportSlim ExternalPortRegions.extportEdgeBundle f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
        extportCircle.cbase ∩ U = {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} := by
  intro c hc
  have hcont : Continuous fun c' : circleBaseOpens => ‖c'.val‖ :=
    continuous_norm.comp continuous_subtype_val
  rcases frontier_circleCbase hc with h | h
  · refine ⟨⟨{c' | ‖c'.val‖ < 7 / 4}, isOpen_lt hcont continuous_const⟩,
      (show ‖c.val‖ < 7 / 4 by rw [h]; norm_num), ?_⟩
    refine exists_local_face_of_radial_defining_function c ExternalPortRegions.newEndFace (3 / 2) (9 / 4) (-1) _
      h (by norm_num) (by norm_num) rfl
      ExternalPortRegions.residualSet_newEnd (by norm_num) ?_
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
    refine exists_local_face_of_radial_defining_function c ExternalPortRegions.cusp0Face 2 (-4) 1 _
      h (by norm_num) (by norm_num) rfl
      ExternalPortRegions.residualSet_cusp0 (by norm_num) ?_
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

theorem extportEdge_vertical : ExternalPortRegions.extportEdgeBundle.vertical = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro x ⟨y, -, -⟩
  exact TopologicalSpace.Opens.mem_bot.mp y.2

theorem shared_eq : ∀ e F, ExternalPortRegions.extportSlim.endKind e = some F →
    ExternalPortRegions.extportSlim.endSet e = neighbourSet F := by
  intro e F h
  obtain ⟨he, rfl⟩ := (ExternalPortRegions.extportSlim_endKind_some_iff (e := e) (F := F)).mp h
  rw [ExternalPortRegions.endSet, he, ExternalPortRegions.bandEndRadius_slim_false, ExternalPortRegions.neighbourSet_shared]

theorem shared_removed : ∀ σ : SharedFace ExternalPortRegions.extportSlim,
    ExternalPortRegions.extportSlim.endSet σ.1 ⊆
      Topology.relInterior (Decomposition.zeroCuspComplement ExternalPortRegions.extportZeroDomains ExternalPortCusps.extportCuspCores) ExternalPortRegions.extportSlim.union := by
  intro σ
  have he : σ.1.1.2 = false := by
    obtain ⟨F, hF⟩ := Option.isSome_iff_exists.mp σ.2
    exact ((ExternalPortRegions.extportSlim_endKind_some_iff (e := σ.1) (F := F)).mp hF).1
  rw [ExternalPortRegions.endSet, he, ExternalPortRegions.bandEndRadius_slim_false, ExternalPortRegions.relInt_junctionRegion_slim]
  intro x hx
  change ExternalPortCusps.rad x = 1 at hx
  exact ⟨hx.ge, by rw [hx]; norm_num⟩

theorem region_boundary :
    extportCircle.region ∩ ExternalPortRegions.extportSlim.residualBoundary =
      ExternalPortRegions.extportSlim.residualBoundary \
        Topology.relInterior ExternalPortRegions.extportSlim.residualBoundary ExternalPortRegions.extportEdgeBundle.horizontalDisks := by
  have hH : ExternalPortRegions.extportEdgeBundle.horizontalDisks = ∅ :=
    Set.iUnion_eq_empty.mpr fun e => isEmptyElim e
  rw [hH, relInt_empty, sdiff_empty, extportCircle_region, ExternalPortRegions.slimBoundary_eq]
  ext x
  simp only [mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h <;> constructor <;> linarith

theorem slim :
    ExternalPortRegions.extportSlim.union ∩ Decomposition.slimExcisedRegion ExternalPortRegions.extportSlim =
      ⋃ e : ExternalPortRegions.extportSlim.NewEnd, ExternalPortRegions.extportSlim.endSet e.1 := by
  have hnew : ∀ e : ExternalPortRegions.extportSlim.NewEnd,
      ExternalPortRegions.extportSlim.endSet e.1 = {x | ExternalPortCusps.rad x = 3 / 2} := by
    intro e
    rw [ExternalPortRegions.endSet, (ExternalPortRegions.slimEndKind_none_iff (e := e.1)).mp e.2]
    rfl
  rw [ExternalPortRegions.slimUnion, ExternalPortRegions.slimBoundaryRegion_eq]
  ext x
  simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨ExternalPortRegions.slimNewEnd, ?_⟩
    rw [hnew]
    change ExternalPortCusps.rad x = 3 / 2
    linarith
  · rintro ⟨e, he⟩
    rw [hnew] at he
    change ExternalPortCusps.rad x = 3 / 2 at he
    constructor <;> constructor <;> linarith

def extportJunctions :
    Junctions ExternalPortCusps.carrierW ExternalPortCusps.portsE ExternalPortRegions.extportZeroDomains ExternalPortCusps.extportCuspCores
      ExternalPortRegions.extportSlim ExternalPortRegions.extportEdgeBundle extportCircle where
  cover := cover
  interiors_disjoint := interiors_disjoint
  shared_eq := shared_eq
  zero_cusp_disjoint i := i.elim0
  horizontal := isEmptyElim
  horizontal_disk e := isEmptyElim e
  edge_faces F := by
    rw [ExternalPortRegions.extportEdge_edgePiece, empty_inter]
    exact (Set.iUnion_eq_empty.mpr fun e => isEmptyElim e).symm
  rimBase := isEmptyElim
  rimBase_smooth x _ := isEmptyElim x
  rim_fibre c _ := isEmptyElim c
  edge_region := by rw [ExternalPortRegions.extportEdge_edgePiece, empty_inter, extportEdge_vertical]
  local_faces := local_faces
  region_eq := by rw [ExternalPortRegions.edgeBoundaryRegion_eq, extportCircle_region]
  frontier_slimExcisedRegion_eq_residualBoundary := ExternalPortRegions.frontier_slimBoundaryRegion_eq_slimBoundary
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

def extportRowsW : Rows ExternalPortCusps.carrierW ExternalPortCusps.portsE where
  zero := ExternalPortRegions.extportZeroDomains
  cusp := ExternalPortCusps.extportCuspCores
  slim := ExternalPortRegions.extportSlim
  edge := ExternalPortRegions.extportEdgeBundle
  edgeModels := ExternalPortRegions.extportEdgeModels
  circle := extportCircle
  junctions := extportJunctions
  labelledTubes := extportTubes

instance isEmpty_rowsEdgeEnd : IsEmpty extportRowsW.edge.EdgeEnd :=
  ExternalPortRegions.isEmpty_edgeEnd

instance isEmpty_rowsEdgeBaseComponent : IsEmpty extportRowsW.edge.EdgeBaseComponent :=
  ExternalPortRegions.isEmpty_edgeBaseComponent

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

theorem vertexCount {V : VertexLayer ExternalPortCusps.carrierW} (vlink : VertexModelLink extportRowsW V) :
    V.vertexCount = 3 := by
  rw [vlink.vertexCount_eq]
  rfl

theorem vertexLayer_portLayer :
    ∃ V : VertexLayer ExternalPortCusps.carrierW, ∃ vlink : VertexModelLink extportRowsW V,
      ∃ O : PortLayer ExternalPortCusps.carrierW ExternalPortCusps.portsE V, PortModelLink extportRowsW vlink O ∧
        V.vertexCount = 3 ∧ O.externalOwner 0 ≠ O.externalOwner 1 ∧
        ∀ i, V.vertex (O.externalOwner i) =
          .cuspCore (ExternalPortCusps.extportCuspCores.piece i) (ExternalPortCusps.extportCuspCores.product i) := by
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
    have hn := (ExternalPortRegions.slimEndKind_none_iff (e := ⟨((0 : Fin 1), true), hj⟩)).mpr rfl
    change (ExternalPortRegions.extportSlim.endKind ⟨((0 : Fin 1), true), hj⟩).isSome = true at hσ
    rw [hn] at hσ
    exact Bool.false_ne_true hσ

theorem sharedNeighbour :
    extportRowsW.sharedNeighbour sharedFace =
      .inr ⟨1, ⟨ExternalPortCusps.extportCuspCores.internalModelFace 1, rfl⟩⟩ :=
  rfl

theorem sharedSet : extportRowsW.sharedSet sharedFace = {x | ExternalPortCusps.rad x = 1} :=
  (ExternalPortRegions.endSet sharedFace.1).trans rfl

theorem exists_rad_eq {r : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 3) :
    ∃ x : ExternalPortCusps.carrierW.Carrier, ExternalPortCusps.rad x = r :=
  ⟨scalePt (ExternalPortCusps.portsE.torusMap 0 (1, 1)) r, rad_scalePt_of_mem _ h1 h2⟩

theorem sharedSet_nonempty : (extportRowsW.sharedSet sharedFace).Nonempty := by
  rw [sharedSet]
  exact exists_rad_eq (by norm_num) (by norm_num)

theorem collar_target_nonempty (i : Fin 2) : (ExternalPortCusps.portsE.collar i).target.Nonempty :=
  ⟨ExternalPortCusps.portsE.torusMap i (1, 1), (ExternalPortCusps.portsE.collar i).map_source (by
    rw [ExternalPortCusps.portsE.source_eq]; change (0 : ℝ) < 1; norm_num)⟩

theorem shared_off_collar_sameCusp :
    (extportRowsW.sharedSet sharedFace).Nonempty ∧
      (closure (ExternalPortCusps.portsE.collar 1).target).Nonempty ∧
      Disjoint (extportRowsW.sharedSet sharedFace) (closure (ExternalPortCusps.portsE.collar 1).target) :=
  ⟨sharedSet_nonempty, (collar_target_nonempty 1).mono subset_closure,
    extportRowsW.sharedSet_disjoint_closure_collar sharedFace 1⟩

theorem shared_off_collar_otherCusp :
    (extportRowsW.sharedSet sharedFace).Nonempty ∧
      (closure (ExternalPortCusps.portsE.collar 0).target).Nonempty ∧
      Disjoint (extportRowsW.sharedSet sharedFace) (closure (ExternalPortCusps.portsE.collar 0).target) :=
  ⟨sharedSet_nonempty, (collar_target_nonempty 0).mono subset_closure,
    extportRowsW.sharedSet_disjoint_closure_collar sharedFace 0⟩

theorem shared_cusp_cases :
    (∃ G, extportRowsW.sharedNeighbour sharedFace = .inr ⟨1, G⟩) ∧
      ∀ G, extportRowsW.sharedNeighbour sharedFace ≠ .inr ⟨0, G⟩ := by
  refine ⟨⟨_, sharedNeighbour⟩, fun G h => ?_⟩
  rw [sharedNeighbour] at h
  have h2 := congrArg (fun F : NeighbourFace ExternalPortRegions.extportZeroDomains ExternalPortCusps.extportCuspCores =>
    match F with
    | .inl _ => (2 : ℕ)
    | .inr G => G.1.val) h
  simp at h2

theorem exists_safe : Nonempty (SafeNeighbourhoods extportRowsW) :=
  exists_safeNeighbourhoods extportRowsW

theorem safe_shared_off_ports (safe : SafeNeighbourhoods extportRowsW) (i : Fin 2) :
    (safe.shared sharedFace : Set ExternalPortCusps.carrierW.Carrier).Nonempty ∧
      (ExternalPortCusps.portsE.collar i).target.Nonempty ∧
      Disjoint (closure (safe.shared sharedFace : Set ExternalPortCusps.carrierW.Carrier))
        (ExternalPortCusps.portsE.collar i).target :=
  ⟨sharedSet_nonempty.mono (safe.shared_safe.face_subset sharedFace),
    collar_target_nonempty i, safe.shared_safe.off_external sharedFace i⟩

theorem safe_corner_empty (safe : SafeNeighbourhoods extportRowsW) :
    ⋃ e, safe.corner e = ∅ :=
  iUnion_eq_empty.mpr fun e => isEmptyElim e

theorem sharedShape : extportRowsW.sharedShape sharedFace = .torus :=
  rfl

section SeamFaceCounts

variable {V : VertexLayer ExternalPortCusps.carrierW} {vlink : VertexModelLink extportRowsW V}
  {O : PortLayer ExternalPortCusps.carrierW ExternalPortCusps.portsE V} {circ : CircleRegion ExternalPortCusps.carrierW}
  {S : SeamLayer ExternalPortCusps.carrierW V circ} {F : FaceLayer ExternalPortCusps.carrierW ExternalPortCusps.portsE V S O}
  {N : extportRowsW.SharedFace → TopologicalSpace.Opens ExternalPortCusps.carrierW.Carrier}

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

theorem bandModelFace_injective (B : ExternalPortBand.BandRadii) : Injective (ExternalPortBand.bandModelFace B) := by
  intro b b' h
  have h1 : ExternalPortBand.bandEnd B b (1, 1) ∈ range (ExternalPortBand.bandEnd B b') := by
    change ExternalPortBand.bandEnd B b (1, 1) ∈ (ExternalPortBand.bandModelFace B b').1
    rw [← h]
    exact mem_range_self _
  obtain ⟨t, ht⟩ := h1
  have h2 := congrArg (ExternalPortBand.bandCoord B) ht
  rw [ExternalPortBand.bandCoord_bandEnd, ExternalPortBand.bandCoord_bandEnd] at h2
  cases b <;> cases b' <;> simp_all

def bandFaceEquiv (B : ExternalPortBand.BandRadii) : Bool ≃ ModelBoundaryFace (ExternalPortBand.bandPiece B) :=
  Equiv.ofBijective (ExternalPortBand.bandModelFace B) ⟨bandModelFace_injective B, fun G => by
    rcases ExternalPortBand.bandModelFace_cases B G with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩⟩

theorem nat_card_bandFace (B : ExternalPortBand.BandRadii) :
    Nat.card (ModelBoundaryFace (ExternalPortBand.bandPiece B)) = 2 := by
  rw [← Nat.card_congr (bandFaceEquiv B), Nat.card_eq_fintype_card, Fintype.card_bool]

theorem nat_card_rowFace (a : extportRowsW.slim.RowIndex) :
    Nat.card (ModelBoundaryFace (extportRowsW.rowPiece a)) = 2 := by
  rcases a with i | b | j
  · exact i.elim0
  · exact nat_card_bandFace (ExternalPortCusps.cuspRadii b)
  · exact nat_card_bandFace ExternalPortRegions.slimRadii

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

theorem seams_faces {V : VertexLayer ExternalPortCusps.carrierW} (vlink : VertexModelLink extportRowsW V)
    {O : PortLayer ExternalPortCusps.carrierW ExternalPortCusps.portsE V} (olink : PortModelLink extportRowsW vlink O)
    (circ : CircleRegion ExternalPortCusps.carrierW)
    (N : extportRowsW.SharedFace → TopologicalSpace.Opens ExternalPortCusps.carrierW.Carrier)
    (hN : SharedSafe extportRowsW N) :
    ∃ S : SeamLayer ExternalPortCusps.carrierW V circ, ∃ F : FaceLayer ExternalPortCusps.carrierW ExternalPortCusps.portsE V S O,
      Nonempty (SeamFacesLink extportRowsW V vlink O S F N) ∧
      S.torusSeamCount = 1 ∧ S.sphereSeamCount = 0 ∧ F.faceCount = 6 ∧
      (∀ i, ∃ f, F.faceKind f = .external i ∧ F.face f = range (ExternalPortCusps.portsE.torusMap i)) ∧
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
  ![.horizontal ExternalPortRegions.newEndFace, .horizontal ExternalPortRegions.cusp0Face]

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
    · rcases ExternalPortRegions.residualFace_cases F with rfl | rfl <;> rfl
    · exact isEmptyElim c

theorem circleFaceEquiv_zero : circleFaceEquiv 0 = .horizontal ExternalPortRegions.newEndFace :=
  rfl

theorem circleFaceEquiv_one : circleFaceEquiv 1 = .horizontal ExternalPortRegions.cusp0Face :=
  rfl

theorem circleFace_cases (f : extportRowsW.CircleFace) :
    f = .horizontal ExternalPortRegions.newEndFace ∨ f = .horizontal ExternalPortRegions.cusp0Face := by
  rw [← circleFaceEquiv.apply_symm_apply f]
  generalize circleFaceEquiv.symm f = i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem nat_card_circleFace : Nat.card extportRowsW.CircleFace = 2 := by
  rw [← Nat.card_congr circleFaceEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem baseTrace_horizontal {F : ExternalPortRegions.extportSlim.ResidualFace} {ρ : ℝ}
    (hF : ExternalPortRegions.extportSlim.residualSet F = {x | ExternalPortCusps.rad x = ρ}) (h1 : 3 / 2 ≤ ρ) (h2 : ρ ≤ 2) :
    extportRowsW.baseTrace (.horizontal F) = {c | ‖c.val‖ = ρ} := by
  ext c
  constructor
  · intro hc
    have hc' : extportCircle.fibre c ⊆ ExternalPortRegions.extportSlim.residualSet F := hc.2
    rw [hF] at hc'
    exact fibre_subset_rad_eq_iff.mp hc'
  · intro h
    have h' : ‖c.val‖ = ρ := h
    refine ⟨?_, ?_⟩
    · change 3 / 2 ≤ ‖c.val‖ ∧ ‖c.val‖ ≤ 2
      rw [h']
      exact ⟨h1, h2⟩
    · change extportCircle.fibre c ⊆ ExternalPortRegions.extportSlim.residualSet F
      rw [hF]
      exact fibre_subset_rad_eq_iff.mpr h'

theorem baseTrace_newEnd :
    extportRowsW.baseTrace (.horizontal ExternalPortRegions.newEndFace) = {c | ‖c.val‖ = 3 / 2} :=
  baseTrace_horizontal ExternalPortRegions.residualSet_newEnd le_rfl (by norm_num)

theorem baseTrace_cusp0 :
    extportRowsW.baseTrace (.horizontal ExternalPortRegions.cusp0Face) = {c | ‖c.val‖ = 2} :=
  baseTrace_horizontal ExternalPortRegions.residualSet_cusp0 (by norm_num) le_rfl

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
  · refine ⟨.horizontal ExternalPortRegions.newEndFace, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun f hf => ?_⟩⟩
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
  · refine ⟨.horizontal ExternalPortRegions.cusp0Face, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun f hf => ?_⟩⟩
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

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortIncidence
