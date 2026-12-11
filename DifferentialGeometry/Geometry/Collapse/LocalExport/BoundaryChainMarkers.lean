module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainSmooth
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCutoffTwo
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortChartFamilyBindings
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageSmallMarkers
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorSlotsProjection

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Analysis.Calculus.Cutoff
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def markerCutoffW : S.MarkerIdx → W.Carrier → ℝ
  | .inl j => S.circleCutoffW j
  | .inr (.inl j) => S.slimCutoffW j
  | .inr (.inr j) => S.edgeCutoffW j

theorem circleCutoffW_mem_Icc (j : S.CircleIdx) (p : W.Carrier) :
    S.circleCutoffW j p ∈ Icc (0 : ℝ) 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  by_cases hq : ∃ q : W.pieceInterior ⊤, q.val = p
  · obtain ⟨q, rfl⟩ := hq
    rw [S.circleCutoffW_val]
    exact S.family.circle.cutoff_mem_Icc j.1 ((Set.Finite.mem_toFinset _).mp j.2) q
  · rw [S.circleCutoffW_of_notMem j hq]
    exact ⟨le_rfl, zero_le_one⟩

theorem markerCLM_boundaryOriginalMap (m : S.MarkerIdx) (p : W.Carrier) :
    S.markerCLM m (S.boundaryOriginalMap p) =
      S.rho (S.markerCentre m) * S.markerCutoffW m p := by
  rcases m with j | j | j
  · exact (S.circleBlock_boundaryOriginalMap j p).2
  · exact (S.slimBlock_boundaryOriginalMap j p).2
  · exact (S.edgeBlock_boundaryOriginalMap j p).2

theorem markerCutoffW_nonneg (hΔ : 0 < Δ) (m : S.MarkerIdx) (p : W.Carrier) :
    0 ≤ S.markerCutoffW m p := by
  rcases m with j | j | j
  · exact (S.circleCutoffW_mem_Icc j p).1
  · exact (S.slimCutoffW_mem_Icc j p).1
  · exact (S.edgeCutoffW_mem_Icc hΔ j p).1

theorem marker_scale_comparable (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (m : S.MarkerIdx) (p : W.Carrier) (hpos : 0 < S.markerCutoffW m p) :
    3 / 4 * S.rho (S.markerCentre m) ≤ S.rho p ∧
      S.rho p ≤ 5 / 4 * S.rho (S.markerCentre m) := by
  rcases m with j | j | j
  · exact S.circle_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb j p hpos
  · exact (S.slim_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb j p hpos).imp_right And.left
  · exact (S.edge_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb j p hpos).imp_right And.left

theorem markerCutoffW_eq_one_of_core7 (hΔ : 0 < Δ) (m : S.MarkerIdx)
    {q : W.pieceInterior ⊤} (hq : q ∈ S.markerCore7 m) :
    S.markerCutoffW m q.val = 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  rcases m with j | j | j
  · obtain ⟨hd, hη⟩ := hq
    change S.circleCutoffW j q.val = 1
    rw [S.circleCutoffW_val]
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hd' := inv_mul_dist_lt_of_mem_ball (X := W.pieceInterior ⊤)
      (ρ := fun x : W.pieceInterior ⊤ => S.rho x) (S.rho_pos j.1) (mem_ball.mpr hd)
    have hη' : ‖S.circleCoordW j q.val‖ ≤ 7 := by
      rw [← S.circleEta_eq_circleCoordW]
      exact hη
    rw [S.circleCoordW_val] at hη'
    simp only [CircleFamilyOn.coord, hj, ↓reduceDIte] at hη'
    exact S.family.circle.cutoff_eq_one j.1 hj q hd' (hη'.trans (by norm_num))
  · obtain ⟨hd, hη⟩ := hq
    change S.slimCutoffW j q.val = 1
    rw [S.slimCutoffW_val]
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    rw [S.family.slim.cutoff_eq_centre_cutoff_of_mem hj]
    refine (S.family.slim.centre j.1 hj).cutoff_eq_one_of_abs_coord_le ?_ ?_
    · rw [mem_ball]
      convert hd using 2
      norm_num
    · rw [← S.slimEta_eq_coord j q]
      have : (7 : ℝ) * (100000 * Δ) ≤ 8 * 10 ^ 5 * Δ := by nlinarith
      linarith
  · obtain ⟨hd, hη, ht⟩ := hq
    change S.edgeCutoffW j q.val = 1
    have hdom : q.val ∈ S.edgeDomW j := ⟨q, mem_ball.mpr hd, rfl⟩
    have hc : ‖S.edgeCoordW j q.val‖ < 8 * Δ := by
      rw [S.norm_edgeCoordW_val]
      linarith
    rw [S.edgeCutoffW_identity hΔ j q.val hdom hc, S.edgeHeightW_val]
    have ht' : S.edgeHeightRaw q / Δ ≤ 8 := by
      rw [div_le_iff₀ hΔ]
      linarith
    rw [cfsRamp_eq_zero (fun _ ht => edgeTransition_eq_zero ht) (by norm_num) ht', sub_zero]

theorem interior_of_markerCutoffW_pos (m : S.MarkerIdx) {p : W.Carrier}
    (hpos : 0 < S.markerCutoffW m p) : ∃ q : W.pieceInterior ⊤, q.val = p := by
  by_contra hp
  rcases m with j | j | j
  · exact absurd hpos (by
      change ¬ 0 < S.circleCutoffW j p
      rw [S.circleCutoffW_of_notMem j hp]; exact lt_irrefl 0)
  · exact absurd hpos (by
      change ¬ 0 < S.slimCutoffW j p
      rw [S.slimCutoffW_of_notMem j hp]; exact lt_irrefl 0)
  · exact absurd hpos (by
      change ¬ 0 < S.edgeCutoffW j p
      rw [S.edgeCutoffW_of_notMem j hp]; exact lt_irrefl 0)

theorem markerTag_mem_stageTags (m : S.MarkerIdx) :
    S.markerTag m ∈ S.stageTags (S.markerStage m) := by
  rcases m with j | j | j
  · exact Finset.mem_univ _
  · exact S.slimTag_mem_stageTags 2 j
  · exact mem_stageTags_one.mpr rfl

end BoundarySupplyCore

section Stage

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM}

theorem markerCLM_stageProj (st : Fin 3) (m : S.MarkerIdx)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.markerCLM m ((actualSlots S).stageProj st y) =
      if S.markerTag m ∈ S.stageTags st then S.markerCLM m y else 0 := by
  have hiff : (Sum.inl (S.markerTag m) : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∈
      (actualSlots S).stageTagsAug st ↔
        S.markerTag m ∈ S.stageTags st :=
    Finset.inl_mem_disjSum
  by_cases h : S.markerTag m ∈ S.stageTags st
  · rw [ite_eq_left h]
    simp only [BoundarySupplyCore.markerCLM, blockMarkerCLM_apply,
      BoundaryInteriorSlots.stageProj, DifferentialGeometry.Geometry.Metric.blockRestrict_apply, hiff.mpr h, ite_true]
  · rw [ite_eq_right h]
    have h' := mt hiff.mp h
    simp only [BoundarySupplyCore.markerCLM, blockMarkerCLM_apply,
      BoundaryInteriorSlots.stageProj, DifferentialGeometry.Geometry.Metric.blockRestrict_apply, h', ite_false]
    rfl

theorem stage_marker_retained (st : Fin 3) (m : S.MarkerIdx) :
    (LinearMap.ker (S.markerCLM m :
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ))ᗮ ≤
        (actualSlots S).stageQ st ∨
      (LinearMap.ker (S.markerCLM m :
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ))ᗮ ≤
        ((actualSlots S).stageQ st)ᗮ :=
  blockMarker_retained _ _

theorem stage_marker_support (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (st : Fin 3) (m : S.MarkerIdx) (q : W.Carrier)
    (hq : 0 < S.markerCLM m (((actualSlots S).stageQ st).starProjection
      (S.boundaryOriginalMap q))) :
    3 * S.rho (S.markerCentre m) / 4 ≤ S.rho q ∧
      S.rho q ≤ 5 * S.rho (S.markerCentre m) / 4 := by
  rw [BoundaryInteriorSlots.starProjection_stageQ, markerCLM_stageProj] at hq
  split_ifs at hq with h
  · rw [S.markerCLM_boundaryOriginalMap] at hq
    have hR := S.rho_pos (S.markerCentre m)
    have hζ : 0 < S.markerCutoffW m q := by
      by_contra hn
      have : S.rho (S.markerCentre m) * S.markerCutoffW m q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hR.le (not_lt.mp hn)
      linarith
    have := S.marker_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb m q hζ
    constructor <;> linarith [this.1, this.2]
  · exact absurd hq (lt_irrefl 0)

theorem stage_marker_full (hΔ : 0 < Δ) (st : Fin 3) (q : W.Carrier)
    (hq : ((actualSlots S).stageQ st).starProjection (S.boundaryOriginalMap q) ∈
      (actualSlots S).stageCloud st) :
    ∃ m : S.MarkerIdx, S.markerCLM m (((actualSlots S).stageQ st).starProjection
      (S.boundaryOriginalMap q)) = S.rho (S.markerCentre m) := by
  rw [BoundaryInteriorSlots.starProjection_stageQ] at hq ⊢
  obtain ⟨q', hq', hx⟩ := hq
  rw [actualSlots_stageCore, Set.mem_iUnion₂] at hq'
  obtain ⟨m, hm, hqm⟩ := hq'
  refine ⟨m, ?_⟩
  have hm' : S.markerStage m = st := hm
  have htag : S.markerTag m ∈ S.stageTags st := by
    rw [← hm']; exact S.markerTag_mem_stageTags m
  rw [← hx, markerCLM_stageProj, ite_eq_left htag, S.markerCLM_boundaryOriginalMap,
    S.markerCutoffW_eq_one_of_core7 hΔ m hqm, mul_one]

theorem interior_of_stageCloud (hΔ : 0 < Δ) (st : Fin 3) (q : W.Carrier)
    (hq : ((actualSlots S).stageQ st).starProjection (S.boundaryOriginalMap q) ∈
      (actualSlots S).stageCloud st) : ∃ q' : W.pieceInterior ⊤, q'.val = q := by
  obtain ⟨m, hm⟩ := stage_marker_full hΔ st q hq
  rw [BoundaryInteriorSlots.starProjection_stageQ, markerCLM_stageProj] at hm
  have hR := S.rho_pos (S.markerCentre m)
  split_ifs at hm with h
  · rw [S.markerCLM_boundaryOriginalMap] at hm
    refine S.interior_of_markerCutoffW_pos m ?_
    by_contra hn
    have : S.rho (S.markerCentre m) * S.markerCutoffW m q ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hR.le (not_lt.mp hn)
    linarith
  · linarith

end Stage

end DifferentialGeometry.Geometry.Collapse
