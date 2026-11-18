module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.EdgeNetworkProfiles
public import DifferentialGeometry.Analysis.Calculus.Cutoff.IntervalProfiles
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimMarkers
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementStrict
public import DifferentialGeometry.Geometry.Fibration.EdgeCloud

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section EdgeOn

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ} {U₁ U₂ : Set X}

theorem EdgeFamilyOn.le_of_cutoff_eq_one
    (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) (hΔ : 0 < Δ) {j x : X}
    (h : F.cutoff j x = 1) :
    j ∈ F.centres ∧ x ∈ ball j (100 * Δ * ρ j) ∧ |F.coord j x| ≤ 8 * Δ ∧
      F.smoothing x / ρ x ≤ 8 * Δ := by
  obtain ⟨hj, hball, -, -⟩ := F.mem_of_cutoff_ne_zero hΔ (by rw [h]; exact one_ne_zero)
  have hx : x ∈ ball j (100 * Δ * ρ j) := by
    have hh := (inv_mul_lt_iff₀ (hρ j)).mp hball
    rw [mem_ball]
    linarith
  rw [F.cutoff_eq_formula hj hx] at h
  have h1 := intervalPlateauProfile_mem_Icc (-9) (-8) 8 9 (F.coord j x / Δ)
  have h2 := descendingIntervalProfile_mem_Icc 8 9 (F.smoothing x / ρ x / Δ)
  obtain ⟨hf, hg⟩ := eq_one_of_mul_eq_one h1 h2 h
  have hη := abs_le_of_edgeCoordinateProfile_eq_one hf
  have ht := le_of_descendingIntervalProfile_eq_one (by norm_num) hg
  refine ⟨hj, hx, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ] at hη
    linarith
  · rw [div_le_iff₀ hΔ] at ht
    linarith

end EdgeOn

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem edgeTag_mem_stageTags_one (j : S.EdgeIdx) :
    (.inr (.inr (.inl j)) : S.IntTag) ∈ S.stageTags 1 :=
  BoundarySupplyCore.mem_stageTags_one.mpr rfl

theorem augIntProj_stageOne (x : W.pieceInterior ⊤) :
    augIntProjCLM ((actualSlots S).stageProj 1 (S.boundaryOriginalMap x.val)) =
      blockRestrict (S.stageTags 1) (S.interiorMapOn x) := by
  refine PiLp.ext fun t => ?_
  rw [augIntProjCLM_apply]
  simp only [BoundaryInteriorSlots.stageProj, BoundaryInteriorSlots.stageTagsAug,
    blockRestrict_apply, Finset.inl_mem_disjSum, actualSlots_stageTags]
  split_ifs
  · exact S.boundaryOriginalMap_inl x t
  · rfl

theorem edgeMarker_stageProj_one (j : S.EdgeIdx)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.edgeMarker j ((actualSlots S).stageProj 1 y) = S.edgeMarker j y := by
  have hmem : (Sum.inl (.inr (.inr (.inl j))) : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∈
      (actualSlots S).stageTagsAug 1 :=
    Finset.inl_mem_disjSum.mpr (S.edgeTag_mem_stageTags_one j)
  exact blockMarkerCLM_blockRestrict _ hmem y

theorem edgeVector_stageProj_one (j : S.EdgeIdx)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.edgeVector j ((actualSlots S).stageProj 1 y) = S.edgeVector j y := by
  have hmem : (Sum.inl (.inr (.inr (.inl j))) : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∈
      (actualSlots S).stageTagsAug 1 :=
    Finset.inl_mem_disjSum.mpr (S.edgeTag_mem_stageTags_one j)
  simp only [BoundarySupplyCore.edgeVector, blockVectorCLM_apply,
    BoundaryInteriorSlots.stageProj, blockRestrict_apply, hmem, ite_true]

theorem edgeMarker_stageOne (j : S.EdgeIdx) (q : W.pieceInterior ⊤) :
    S.edgeMarker j ((actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val)) =
      S.rho j.1 * (letI := inducedMetricSpace S.completion.metric
        letI := S.completion.complete
        S.family.edgeB.cutoff j.1 q) := by
  rw [S.edgeMarker_stageProj_one j, (S.edgeBlock_boundaryOriginalMap j q.val).2,
    S.edgeCutoffW_val]

theorem edgeVector_stageOne (j : S.EdgeIdx) (q : W.pieceInterior ⊤) :
    S.edgeVector j ((actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val)) =
      (S.rho j.1 * (letI := inducedMetricSpace S.completion.metric
        letI := S.completion.complete
        S.family.edgeB.cutoff j.1 q)) • planeAxis (S.edgeEta j.1 q) := by
  rw [S.edgeVector_stageProj_one j, (S.edgeBlock_boundaryOriginalMap j q.val).1,
    S.edgeCutoffW_val, S.edgeCoordW_val, S.edgeEta_eq_coord]

theorem edgeBlock_stageOne (j : S.EdgeIdx) (q : W.pieceInterior ⊤) :
    (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val)
        (Sum.inl (.inr (.inr (.inl j)))) =
      WithLp.toLp 2 ((S.rho j.1 * (letI := inducedMetricSpace S.completion.metric
          letI := S.completion.complete
          S.family.edgeB.cutoff j.1 q)) • planeAxis (S.edgeEta j.1 q),
        S.rho j.1 * (letI := inducedMetricSpace S.completion.metric
          letI := S.completion.complete
          S.family.edgeB.cutoff j.1 q)) := by
  rw [← S.edgeVector_stageOne j q, ← S.edgeMarker_stageOne j q]
  rfl

theorem edge_cutoff_eq_one (hΔ : 0 < Δ) (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| ≤ 8 * Δ) (ht : S.edgeHeightRaw q ≤ 8 * Δ) :
    (letI := inducedMetricSpace S.completion.metric
     letI := S.completion.complete
     S.family.edgeB.cutoff j.1 q) = 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  rw [S.edgeEta_eq_coord] at hη
  exact S.family.edgeB.cutoff_eq_one_of_le hΔ hj (mem_ball.mpr hd) hη ht

theorem edge_core_of_cutoff_eq_one (hΔ : 0 < Δ) (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.cutoff j.1 q) = 1) :
    (letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1) ∧
      |S.edgeEta j.1 q| ≤ 8 * Δ ∧ S.edgeHeightRaw q ≤ 8 * Δ := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨-, hx, hη, ht⟩ := S.family.edgeB.le_of_cutoff_eq_one hΔ hq
  refine ⟨mem_ball.mp hx, ?_, ht⟩
  rw [S.edgeEta_eq_coord]
  exact hη

theorem edge_dist_le_of_cutoff_ne_zero (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.cutoff j.1 q) ≠ 0) :
    letI := inducedMetricSpace S.completion.metric
    dist q j.1 ≤ 14 * Δ * S.rho j.1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have h := (LocalChartFamilyWithEdgeFamilyOn.tsupport_edgeB_cutoff_subset
    S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.toLocalChartFamilyWithEdgeFamilyOn hΛ hΔ hμ hτ hΔΛ hj).1
    (subset_tsupport _ hq)
  exact mem_closedBall.mp h

theorem edge_dist_lt_of_cutoff_ne_zero (hΔ : 0 < Δ) (j : S.EdgeIdx)
    {q : W.pieceInterior ⊤}
    (hq : (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.cutoff j.1 q) ≠ 0) :
    letI := inducedMetricSpace S.completion.metric
    dist q j.1 < 100 * Δ * S.rho j.1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨-, hball, -, -⟩ := S.family.edgeB.mem_of_cutoff_ne_zero hΔ hq
  have hh := (inv_mul_lt_iff₀ (S.rho_pos j.1)).mp hball
  linarith

theorem exists_core_of_mem_stageCloud_one {x : BoundaryAmbient S.IntTag
    (Fin S.boundaryCollar.cusp.count)} (hx : x ∈ (actualSlots S).stageCloud 1) :
    ∃ (j : S.EdgeIdx) (p : W.pieceInterior ⊤),
      (letI := inducedMetricSpace S.completion.metric; dist p j.1 < 100 * Δ * S.rho j.1) ∧
      |S.edgeEta j.1 p| ≤ 7 * Δ ∧ S.edgeHeightRaw p ≤ 7 * Δ ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val) = x := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [actualSlots_stageCore, mem_iUnion₂] at hp
  obtain ⟨m, hm, hpm⟩ := hp
  rcases m with j | j | j
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])
  · exact ⟨j, p, hpm.1, hpm.2.1, hpm.2.2, rfl⟩

theorem exists_core_of_mem_stageCloudEnlarged_one {x : BoundaryAmbient S.IntTag
    (Fin S.boundaryCollar.cusp.count)} (hx : x ∈ (actualSlots S).stageCloudEnlarged 1) :
    ∃ (j : S.EdgeIdx) (p : W.pieceInterior ⊤),
      (letI := inducedMetricSpace S.completion.metric; dist p j.1 < 100 * Δ * S.rho j.1) ∧
      |S.edgeEta j.1 p| ≤ 8 * Δ ∧ S.edgeHeightRaw p ≤ 8 * Δ ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val) = x := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [actualSlots_stageEnlargement, mem_iUnion₂] at hp
  obtain ⟨m, hm, hpm⟩ := hp
  rcases m with j | j | j
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])
  · exact ⟨j, p, hpm.1, hpm.2.1, hpm.2.2, rfl⟩

theorem stageProj_mem_stageCloudEnlarged_one (j : S.EdgeIdx) {p : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist p j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 p| ≤ 8 * Δ) (ht : S.edgeHeightRaw p ≤ 8 * Δ) :
    (actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val) ∈
      (actualSlots S).stageCloudEnlarged 1 :=
  ⟨p, mem_iUnion₂.mpr ⟨.inr (.inr j), rfl, hd, hη, ht⟩, rfl⟩

theorem stageProj_mem_stageCloud_one (j : S.EdgeIdx) {p : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist p j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 p| ≤ 7 * Δ) (ht : S.edgeHeightRaw p ≤ 7 * Δ) :
    (actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val) ∈
      (actualSlots S).stageCloud 1 :=
  ⟨p, mem_iUnion₂.mpr ⟨.inr (.inr j), rfl, hd, hη, ht⟩, rfl⟩

theorem edge_full_marker (hΔ : 0 < Δ)
    {x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hx : x ∈ (actualSlots S).stageCloudEnlarged 1) :
    ∃ j : S.EdgeIdx, S.edgeMarker j x = S.rho j.1 := by
  obtain ⟨j, p, hd, hη, ht, rfl⟩ := S.exists_core_of_mem_stageCloudEnlarged_one hx
  refine ⟨j, ?_⟩
  rw [S.edgeMarker_stageOne j p, S.edge_cutoff_eq_one hΔ j hd hη ht, mul_one]

theorem edge_marker_scale (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (j : S.EdgeIdx) (q : W.pieceInterior ⊤)
    (hpos : 0 < S.edgeMarker j
      ((actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val))) :
    3 * S.rho j.1 / 4 ≤ S.rho q.val ∧ S.rho q.val ≤ 5 * S.rho j.1 / 4 := by
  rw [S.edgeMarker_stageProj_one j, (S.edgeBlock_boundaryOriginalMap j q.val).2] at hpos
  have hrj := S.rho_pos j.1
  have hc : 0 < S.edgeCutoffW j q.val := pos_of_mul_pos_right hpos hrj.le
  obtain ⟨h1, h2, -⟩ := S.edge_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb j q.val hc
  simpa only [div_mul_eq_mul_div] using And.intro h1 h2

theorem lipschitzWith_edgeMarker (j : S.EdgeIdx) :
    LipschitzWith 1 (S.edgeMarker j) :=
  ContinuousLinearMap.lipschitzWith_of_opNorm_le (by
    rw [NNReal.coe_one]
    exact norm_blockMarkerCLM_le _)

theorem edge_scale_ratio (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) {σ L' : ℝ} (hσ : 0 ≤ σ) (hL' : 0 ≤ L')
    (hLσ : L' * σ ≤ 1 / 5) {p q : W.pieceInterior ⊤}
    (hp : (actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val) ∈
      (actualSlots S).stageCloudEnlarged 1)
    (hq : (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) ∈
      (actualSlots S).stageCloudEnlarged 1)
    (hd : dist ((actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val))
        ((actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val)) ≤
      L' * max (σ * S.rho q.val) (σ * S.rho p.val)) :
    3 / 5 * S.rho p.val ≤ S.rho q.val ∧ S.rho q.val ≤ 5 / 3 * S.rho p.val := by
  have hΔ : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ1
  obtain ⟨i, hi⟩ := S.edge_full_marker hΔ hp
  obtain ⟨j, hj⟩ := S.edge_full_marker hΔ hq
  exact scale_ratio_of_any_preimages
    (fun p : W.pieceInterior ⊤ =>
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val))
    (fun p : W.pieceInterior ⊤ => S.rho p.val) (fun j : S.EdgeIdx => S.edgeMarker j)
    (fun j : S.EdgeIdx => S.rho j.1) (fun j => S.rho_pos j.1)
    (fun j => S.lipschitzWith_edgeMarker j)
    (fun j q h => S.edge_marker_scale hΛ hΔ1 hΛΔ hV hβ1 hb j q h) hσ hL' hLσ hi hj hd

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse
