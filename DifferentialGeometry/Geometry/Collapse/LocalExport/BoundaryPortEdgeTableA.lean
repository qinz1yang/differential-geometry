module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.EdgeNetworkProfiles
public import DifferentialGeometry.Analysis.Calculus.Cutoff.IntervalProfiles
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeTransport
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimMarkers
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimTable
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementStrict
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeCloud
public import DifferentialGeometry.Geometry.Metric.L2Product

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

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

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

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

section Section

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.edgeB_section_phys
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) {j : X} (hj : j ∈ P.edgeB.centres) (u : ℝ) (hu : |u| < 17 / 2 * Δ) :
    ∃ q : X, P.edgeB.coord j q = u ∧ P.edgeB.smoothing q / ρ q < Δ / 100 ∧
      dist q j < 10 * Δ * ρ j := by
  obtain ⟨sec, -, hsec⟩ := P.edgeB_section j hj
  obtain ⟨h1, h2, h3⟩ := hsec ⟨u, abs_lt.mp hu⟩
  have hrj := hρ j
  have hrs := hρ (sec ⟨u, abs_lt.mp hu⟩)
  refine ⟨sec ⟨u, abs_lt.mp hu⟩, ?_, ?_, ?_⟩
  · rw [P.edgeB.coord_eq_coordOfMem_of_mem hj]
    exact h1
  · have hq : P.edgeB.smoothing (sec ⟨u, abs_lt.mp hu⟩) / ρ j /
        (ρ (sec ⟨u, abs_lt.mp hu⟩) / ρ j) =
        P.edgeB.smoothing (sec ⟨u, abs_lt.mp hu⟩) / ρ (sec ⟨u, abs_lt.mp hu⟩) := by
      field_simp
    rw [← hq]
    exact h2
  · have h3' : (ρ j)⁻¹ * dist (sec ⟨u, abs_lt.mp hu⟩) j < 10 * Δ := h3
    rw [inv_mul_lt_iff₀ hrj] at h3'
    linarith

end Section

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

theorem stageDomain_one (Δ : ℝ) : boundaryStageDomain Δ 1 = 20 * Δ :=
  rfl

private theorem edge_localization_coordinates_BPE {Δ r R u v c : ℝ}
    (hΔ1 : 1 ≤ Δ) (hr : 0 < r) (hR : R < 1 / 100) (hu : |u| ≤ 7 * Δ)
    (hblock : r * dist (WithLp.toLp 2 (c • planeAxis v, c))
      (WithLp.toLp 2 (planeAxis u, (1 : ℝ))) ≤ R * r) :
    c ≠ 0 ∧ |v| ≤ 8 * Δ := by
  have hd : dist (WithLp.toLp 2 (c • planeAxis v, c))
      (WithLp.toLp 2 (planeAxis u, (1 : ℝ))) < 1 / 100 := by
    have h : r * dist (WithLp.toLp 2 (c • planeAxis v, c))
        (WithLp.toLp 2 (planeAxis u, (1 : ℝ))) < r * (1 / 100) :=
      hblock.trans_lt ((mul_lt_mul_of_pos_right hR hr).trans_eq (mul_comm _ _))
    exact lt_of_mul_lt_mul_left h hr.le
  have hA : ‖planeAxis u‖ ≤ 7 * Δ := by
    rw [norm_planeAxis]
    exact hu
  obtain ⟨hc, hv⟩ := norm_coordinate_sub_lt_of_block_dist (by norm_num) (by norm_num) hA hd
  rw [← map_sub, norm_planeAxis] at hv
  refine ⟨?_, ?_⟩
  · intro h
    rw [h] at hc
    norm_num at hc
  · have h1 := abs_sub_abs_le_abs_sub v u
    have h2 : (1 + 7 * Δ) * (1 / 100) / (1 - 1 / 100) ≤ Δ := by
      rw [div_le_iff₀ (by norm_num)]
      linarith only [hΔ1]
    linarith only [h1, hv, hu, h2]

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem edge_domain_of_cutoff_ne_zero (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (j : S.EdgeIdx)
    {q : W.pieceInterior ⊤}
    (hq : (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.cutoff j.1 q) ≠ 0) :
    letI := inducedMetricSpace S.completion.metric
    dist q j.1 < boundaryStageDomain Δ 1 * S.rho j.1 := by
  have h := S.edge_dist_le_of_cutoff_ne_zero hΛ hΔ hμ hτ hΔΛ j hq
  have hrj := S.rho_pos j.1
  rw [stageDomain_one]
  have h2 : 14 * Δ * S.rho j.1 < 20 * Δ * S.rho j.1 :=
    mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (by norm_num : (14 : ℝ) < 20) hΔ) hrj
  exact lt_of_le_of_lt h h2

theorem edge_core_dist_lt (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (j : S.EdgeIdx)
    {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| ≤ 8 * Δ) (ht : S.edgeHeightRaw q ≤ 8 * Δ) :
    letI := inducedMetricSpace S.completion.metric
    dist q j.1 < boundaryStageDomain Δ 1 * S.rho j.1 :=
  S.edge_domain_of_cutoff_ne_zero hΛ hΔ hμ hτ hΔΛ j
    (by rw [S.edge_cutoff_eq_one hΔ j hd hη ht]; exact one_ne_zero)

theorem edge_preimage_core (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (j : S.EdgeIdx)
    {p q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist p j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 p| ≤ 8 * Δ) (ht : S.edgeHeightRaw p ≤ 8 * Δ)
    (hpq : (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) =
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val)) :
    letI := inducedMetricSpace S.completion.metric
    ((dist q j.1 < 100 * Δ * S.rho j.1 ∧ |S.edgeEta j.1 q| ≤ 8 * Δ ∧
        S.edgeHeightRaw q ≤ 8 * Δ) ∧
      dist q j.1 < boundaryStageDomain Δ 1 * S.rho j.1 ∧ S.edgeEta j.1 q = S.edgeEta j.1 p) ∧
      (letI := S.completion.complete; S.family.edgeB.cutoff j.1 q) = 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hrj := S.rho_pos j.1
  have hcp := S.edge_cutoff_eq_one hΔ j hd hη ht
  have hm := congrArg (S.edgeMarker j) hpq
  rw [S.edgeMarker_stageOne j q, S.edgeMarker_stageOne j p, hcp, mul_one] at hm
  have hcq : S.family.edgeB.cutoff j.1 q = 1 :=
    mul_left_cancel₀ hrj.ne' (hm.trans (mul_one _).symm)
  have hv := congrArg (S.edgeVector j) hpq
  rw [S.edgeVector_stageOne j q, S.edgeVector_stageOne j p, hcp, hcq, mul_one] at hv
  have hηq : S.edgeEta j.1 q = S.edgeEta j.1 p :=
    planeAxis_injective (smul_right_injective _ hrj.ne' hv)
  have hcore := S.edge_core_of_cutoff_eq_one hΔ j hcq
  refine ⟨⟨hcore, ?_, hηq⟩, hcq⟩
  exact S.edge_domain_of_cutoff_ne_zero hΛ hΔ hμ hτ hΔΛ j (by rw [hcq]; exact one_ne_zero)

theorem edge_localization (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (j : S.EdgeIdx)
    {p q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist p j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 p| ≤ 7 * Δ) (ht : S.edgeHeightRaw p ≤ 7 * Δ)
    (htq : S.edgeHeightRaw q ≤ 8 * Δ) {R : ℝ} (hR : R < 1 / 100)
    (hpq : ‖augIntProjCLM ((actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) -
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val))‖ ≤ R * S.rho j.1) :
    letI := inducedMetricSpace S.completion.metric
    (dist q j.1 < 100 * Δ * S.rho j.1 ∧ |S.edgeEta j.1 q| ≤ 8 * Δ ∧
        S.edgeHeightRaw q ≤ 8 * Δ) ∧
      dist q j.1 < boundaryStageDomain Δ 1 * S.rho j.1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hΔ : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ1
  have hrj := S.rho_pos j.1
  have h78 : 7 * Δ ≤ 8 * Δ :=
    mul_le_mul_of_nonneg_right (by norm_num : (7 : ℝ) ≤ 8) hΔ.le
  have hcp := S.edge_cutoff_eq_one hΔ j hd (hη.trans h78) (ht.trans h78)
  have hblk := norm_inl_sub_le_augIntProj
    ((actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val))
    ((actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val)) (.inr (.inr (.inl j)))
  rw [S.edgeBlock_stageOne j q, S.edgeBlock_stageOne j p, hcp, ← dist_eq_norm,
    WithLp.prod_dist_smul hrj, one_smul] at hblk
  obtain ⟨hcq, hηq⟩ :=
    edge_localization_coordinates_BPE hΔ1 hrj hR hη (hblk.trans hpq)
  have hdq := S.edge_dist_lt_of_cutoff_ne_zero hΔ j hcq
  exact ⟨⟨hdq, hηq, htq⟩, S.edge_domain_of_cutoff_ne_zero hΛ hΔ hμ hτ hΔΛ j hcq⟩

theorem edge_coverage (hΔ1 : 1 ≤ Δ) (j : S.EdgeIdx) {p : W.pieceInterior ⊤}
    (hη : |S.edgeEta j.1 p| ≤ 7 * Δ) {u : ℝ} (hu : |u - S.edgeEta j.1 p| ≤ 1 / 100) :
    letI := inducedMetricSpace S.completion.metric
    ∃ q : W.pieceInterior ⊤,
      (dist q j.1 < 100 * Δ * S.rho j.1 ∧ |S.edgeEta j.1 q| ≤ 8 * Δ ∧
        S.edgeHeightRaw q ≤ 8 * Δ) ∧
      dist q j.1 < boundaryStageDomain Δ 1 * S.rho j.1 ∧ S.edgeEta j.1 q = u ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) ∈
        (actualSlots S).stageCloudEnlarged 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hΔ : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ1
  have hrj := S.rho_pos j.1
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hu8 : |u| ≤ 8 * Δ := by
    have := abs_sub_abs_le_abs_sub u (S.edgeEta j.1 p)
    linarith only [this, hη, hu, hΔ1]
  obtain ⟨q, hqu, hqt, hqd⟩ :=
    S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.edgeB_section_phys hj u
      (by linarith only [hu8, hΔ])
  have hqη : S.edgeEta j.1 q = u := by rw [S.edgeEta_eq_coord]; exact hqu
  have hqt' : S.edgeHeightRaw q ≤ 8 * Δ := by
    rw [S.edgeHeightRaw_apply]
    have : Δ / 100 ≤ 8 * Δ := by linarith only [hΔ]
    exact (hqt.trans_le this).le
  have hqd' : dist q j.1 < 100 * Δ * S.rho j.1 :=
    hqd.trans (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (by norm_num : (10 : ℝ) < 100) hΔ) hrj)
  have hηq : |S.edgeEta j.1 q| ≤ 8 * Δ := by rw [hqη]; exact hu8
  refine ⟨q, ⟨hqd', hηq, hqt'⟩, ?_, hqη,
    S.stageProj_mem_stageCloudEnlarged_one j hqd' hηq hqt'⟩
  rw [stageDomain_one]
  exact hqd.trans (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (by norm_num : (10 : ℝ) < 20) hΔ) hrj)

end BoundarySupply

section GenericAxis

variable {τ : Type*} [Fintype τ]


end GenericAxis

private theorem edgeTable_scalar_seven_le_eight_BPE (d : ℝ) (hd : 0 < d) :
    7 * d ≤ 8 * d := by
  linarith only [hd]

private theorem edgeTable_scalar_mul_div_BPE (s r d : ℝ) :
    s * r / d = s / d * r := by
  ring

private theorem edgeTable_scalar_lower_scale_BPE (s r : ℝ) :
    s * r / (5 / 3) = s * (3 / 5 * r) := by
  ring

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM) (sgnf cf : S.EdgeIdx → S.IntTag → ℝ)

theorem stageCentres_one :
    S.stageCentres 1 = (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.centres) :=
  rfl

open Classical in
def edgeStageModel (a : W.pieceInterior ⊤) : ℝ → BlockSpace (fun _ : S.IntTag => ℝ²) :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if h : a ∈ S.family.edgeB.centres then
    S.edgeModelOf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩
      (sgnf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩) (cf ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩)
  else 0

theorem edgeStageModel_comp {a : W.pieceInterior ⊤}
    (ha : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.centres)) :
    ⇑(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
        S.edgeStageModel sgnf cf a =
      S.edgeModelOf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩
        (sgnf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩)
        (cf ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩) := by
  unfold edgeStageModel
  rw [dite_eq_left ha]
  rfl

open Classical in
def edgeStageOwn (a : W.pieceInterior ⊤) : BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ] ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  if h : a ∈ S.family.edgeB.centres then
    DifferentialGeometry.Geometry.Collapse.blockAxisCLM (.inr (.inr (.inl ⟨a, (Set.Finite.mem_toFinset _).mpr h⟩))) else 0

theorem edgeStageOwn_of_mem {a : W.pieceInterior ⊤}
    (ha : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.centres)) :
    S.edgeStageOwn a =
      DifferentialGeometry.Geometry.Collapse.blockAxisCLM (.inr (.inr (.inl ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩))) := by
  unfold edgeStageOwn
  rw [dite_eq_left ha]

theorem blockRestrict_interiorMapOn_apply (q : W.pieceInterior ⊤) (t : S.IntTag) :
    blockRestrict (S.stageTags 1) (S.interiorMapOn q) t =
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) (Sum.inl t) := by
  rw [← S.augIntProj_stageOne q, augIntProjCLM_apply]

theorem interiorMapOn_edge_block (i : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.cutoff i.1 q) = 1) :
    blockRestrict (S.stageTags 1) (S.interiorMapOn q) (.inr (.inr (.inl i))) =
      WithLp.toLp 2 ((S.rho i.1 * 1) • planeAxis (S.edgeEta i.1 q), S.rho i.1 * 1) := by
  rw [S.blockRestrict_interiorMapOn_apply q, S.edgeBlock_stageOne i q, hq]

theorem edgeTable_M
    (hM : ∀ i : S.EdgeIdx, ContDiff ℝ ∞ (S.edgeModelOf i (sgnf i) (cf i)) ∧
      ∀ u, ‖fderiv ℝ (S.edgeModelOf i (sgnf i) (cf i)) u‖ ≤ egpGraphConst ∧
        ‖fderiv ℝ (fderiv ℝ (S.edgeModelOf i (sgnf i) (cf i))) u‖ ≤ egpGraphConst) :
    ∀ a ∈ S.stageCentres 1,
      ContDiff ℝ 2 (⇑(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
        S.edgeStageModel sgnf cf a) ∧ ∀ u,
        ‖fderiv ℝ (⇑(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
          S.edgeStageModel sgnf cf a) u‖ ≤ egpGraphConst ∧
        ‖fderiv ℝ (fderiv ℝ (⇑(ContinuousLinearMap.id ℝ
          (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘ S.edgeStageModel sgnf cf a)) u‖ ≤
            egpGraphConst := by
  intro a ha
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.centres) := ha
  rw [S.edgeStageModel_comp sgnf cf ha']
  exact ⟨(hM _).1.of_le (by simp), (hM _).2⟩

theorem edgeStageOwn_norm_le_one_and_left_inverse (hΔ : 0 < Δ) :
    letI := inducedMetricSpace S.completion.metric
    ∀ a ∈ S.stageCentres 1, (∀ z, ‖S.edgeStageOwn a z‖ ≤ ‖z‖) ∧
      (∀ u, S.edgeStageOwn a ((⇑(ContinuousLinearMap.id ℝ
        (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘ S.edgeStageModel sgnf cf a) u) = u) ∧
      ∀ x : W.pieceInterior ⊤, (dist x a < 100 * Δ * S.rho a ∧ |S.edgeEta a x| ≤ 8 * Δ ∧
          S.edgeHeightRaw x ≤ 8 * Δ) →
        S.edgeStageOwn a ((S.rho a)⁻¹ • blockRestrict (S.stageTags 1)
          (S.interiorMapOn x)) = S.edgeEta a x := by
  intro a ha
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.centres) := ha
  rw [S.edgeStageOwn_of_mem ha', S.edgeStageModel_comp sgnf cf ha']
  refine ⟨fun z => norm_block_axis_clm_apply_le _ z, fun u => ?_, fun x hx => ?_⟩
  · rw [block_axis_clm_apply, S.edgeModelOf_own]
    simp [planeAxis_apply]
  · have hc := S.edge_cutoff_eq_one hΔ ⟨a, (Set.Finite.mem_toFinset _).mpr ha'⟩ hx.1 hx.2.1
      hx.2.2
    rw [block_axis_clm_apply, PiLp.smul_apply, S.interiorMapOn_edge_block _ hc]
    have hra := S.rho_pos a
    have hk : (S.rho a)⁻¹ * (S.rho a * S.edgeEta a x) = S.edgeEta a x := by
      rw [← mul_assoc, inv_mul_cancel₀ hra.ne', one_mul]
    simpa [planeAxis_apply] using hk

theorem edgeTable_Q :
    ∀ a ∈ S.stageCentres 1, ∀ u,
      blockRestrict (S.stageTags 1) ((⇑(ContinuousLinearMap.id ℝ
        (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘ S.edgeStageModel sgnf cf a) u) =
        (⇑(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
          S.edgeStageModel sgnf cf a) u := by
  intro a ha u
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.centres) := ha
  rw [S.edgeStageModel_comp sgnf cf ha']
  exact S.edgeModelOf_blockRestrict _ _ _ u

theorem edgeStageModel_value_derivative_close {eg : ℝ}
    (hTG : ∀ i : S.EdgeIdx, ∀ x : W.pieceInterior ⊤,
      (letI := inducedMetricSpace S.completion.metric
       dist x i.1 < 100 * Δ * S.rho i.1) →
      |S.edgeEta i.1 x| ≤ 8 * Δ → S.edgeHeightRaw x ≤ 8 * Δ →
      ‖(S.rho i.1)⁻¹ • blockRestrict (S.stageTags 1) (S.interiorMapOn x) -
        S.edgeModelOf i (sgnf i) (cf i) (S.edgeEta i.1 x)‖ < eg ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(S.rho i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (fun y => blockRestrict (S.stageTags 1) (S.interiorMapOn y)) x w -
          fderiv ℝ (S.edgeModelOf i (sgnf i) (cf i)) (S.edgeEta i.1 x)
            (mvfderiv 𝓘(ℝ, E3) (S.edgeEta i.1) x w)‖ ≤
          eg * Real.sqrt ((S.rho i.1)⁻¹ ^ 2 * S.completion.metric.inner x w w)) :
    letI := inducedMetricSpace S.completion.metric
    ∀ a ∈ S.stageCentres 1, ∀ x : W.pieceInterior ⊤,
      (dist x a < 100 * Δ * S.rho a ∧ |S.edgeEta a x| ≤ 8 * Δ ∧ S.edgeHeightRaw x ≤ 8 * Δ) →
      ‖(S.rho a)⁻¹ • blockRestrict (S.stageTags 1) (S.interiorMapOn x) -
          (⇑(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.edgeStageModel sgnf cf a) (S.edgeEta a x)‖ < eg ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(S.rho a)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (fun y => blockRestrict (S.stageTags 1) (S.interiorMapOn y)) x w -
          fderiv ℝ (⇑(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.edgeStageModel sgnf cf a) (S.edgeEta a x)
            (mvfderiv 𝓘(ℝ, E3) (S.edgeEta a) x w)‖ ≤
          eg * Real.sqrt ((S.rho a)⁻¹ ^ 2 * S.completion.metric.inner x w w) := by
  intro a ha x hx
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.centres) := ha
  simp only [S.edgeStageModel_comp sgnf cf ha']
  exact hTG ⟨a, (Set.Finite.mem_toFinset _).mpr ha'⟩ x hx.1 hx.2.1 hx.2.2

variable (jref : (actualSlots S).stageCloud 1 → S.EdgeIdx)
  (pre : (actualSlots S).stageCloud 1 → W.pieceInterior ⊤)
  (rpre : (actualSlots S).stageCloudEnlarged 1 → W.pieceInterior ⊤)

theorem edgeStage_selection_mem_and_bounds (hΛ : 0 ≤ Λ) (hΔ0 : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 100 * Δ * S.rho (jref x).1) ∧
      |S.edgeEta (jref x).1 (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x, (jref x).1 ∈ S.stageCentres 1 ∧ (dist (pre x) (jref x).1 < 100 * Δ * S.rho (jref x).1 ∧
        |S.edgeEta (jref x).1 (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ) ∧
      dist (pre x) (jref x).1 < boundaryStageDomain Δ 1 * S.rho (jref x).1 ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1 := by
  intro x
  have h := hpre x
  exact ⟨(Set.Finite.mem_toFinset _).mp (jref x).2, ⟨h.1, h.2.1, h.2.2.1⟩,
    S.edge_core_dist_lt hΛ hΔ0 hμ hτ hΔΛ (jref x) h.1
      (h.2.1.trans (edgeTable_scalar_seven_le_eight_BPE Δ hΔ0))
      (h.2.2.1.trans (edgeTable_scalar_seven_le_eight_BPE Δ hΔ0)), h.2.2.2⟩

theorem exists_edgeStage_preimage_of_close {Γ sg : ℝ} (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hR : sg / Γ < 1 / 100)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 100 * Δ * S.rho (jref x).1) ∧
      |S.edgeEta (jref x).1 (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x (hx : x ∈ (actualSlots S).stageCloud 1),
      ∀ y ∈ (actualSlots S).stageCloudEnlarged 1,
        ‖augIntProjCLM (y - x)‖ ≤ sg * S.rho (jref ⟨x, hx⟩).1 / Γ →
        ∃ q : W.pieceInterior ⊤, (dist q (jref ⟨x, hx⟩).1 < 100 * Δ * S.rho (jref ⟨x, hx⟩).1 ∧
            |S.edgeEta (jref ⟨x, hx⟩).1 q| ≤ 8 * Δ ∧ S.edgeHeightRaw q ≤ 8 * Δ) ∧
          dist q (jref ⟨x, hx⟩).1 < boundaryStageDomain Δ 1 * S.rho (jref ⟨x, hx⟩).1 ∧
          (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) = y := by
  intro x hx y hy hxy
  obtain ⟨j', q, -, -, htq, hq⟩ := S.exists_core_of_mem_stageCloudEnlarged_one hy
  have h := hpre ⟨x, hx⟩
  have hb : ‖augIntProjCLM ((actualSlots S).stageProj 1
      (S.boundaryOriginalMap q.val) - (actualSlots S).stageProj 1
      (S.boundaryOriginalMap (pre ⟨x, hx⟩).val))‖ ≤ sg / Γ * S.rho (jref ⟨x, hx⟩).1 := by
    have he : sg * S.rho (jref ⟨x, hx⟩).1 / Γ = sg / Γ * S.rho (jref ⟨x, hx⟩).1 :=
      edgeTable_scalar_mul_div_BPE _ _ _
    rw [hq, h.2.2.2, ← he]
    exact hxy
  have hloc := S.edge_localization hΛ hΔ1 hμ hτ hΔΛ (jref ⟨x, hx⟩) h.1 h.2.1 h.2.2.1 htq hR hb
  exact ⟨q, hloc.1, hloc.2, hq⟩

theorem edgeTable {Γ sg : ℝ} (hΔ1 : 1 ≤ Δ) (h2sg : 2 * sg / Γ ≤ 1 / 100)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 100 * Δ * S.rho (jref x).1) ∧
      |S.edgeEta (jref x).1 (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x (hx : x ∈ (actualSlots S).stageCloud 1), ∀ u : ℝ,
      ‖u - S.edgeEta (jref ⟨x, hx⟩).1 (pre ⟨x, hx⟩)‖ ≤ 2 * sg / Γ →
      ∃ q : W.pieceInterior ⊤, (dist q (jref ⟨x, hx⟩).1 < 100 * Δ * S.rho (jref ⟨x, hx⟩).1 ∧
          |S.edgeEta (jref ⟨x, hx⟩).1 q| ≤ 8 * Δ ∧ S.edgeHeightRaw q ≤ 8 * Δ) ∧
        dist q (jref ⟨x, hx⟩).1 < boundaryStageDomain Δ 1 * S.rho (jref ⟨x, hx⟩).1 ∧
        S.edgeEta (jref ⟨x, hx⟩).1 q = u ∧
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) ∈
          (actualSlots S).stageCloudEnlarged 1 := by
  intro x hx u hu
  have h := hpre ⟨x, hx⟩
  rw [Real.norm_eq_abs] at hu
  exact S.edge_coverage hΔ1 (jref ⟨x, hx⟩) h.2.1 (hu.trans h2sg)

theorem edgeStage_preimage_bounds_and_eta_eq (hΛ : 0 ≤ Λ) (hΔ0 : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 100 * Δ * S.rho (jref x).1) ∧
      |S.edgeEta (jref x).1 (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1) :
    letI := inducedMetricSpace S.completion.metric
    ∀ x (hx : x ∈ (actualSlots S).stageCloud 1), ∀ q : W.pieceInterior ⊤,
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) = x →
      (dist q (jref ⟨x, hx⟩).1 < 100 * Δ * S.rho (jref ⟨x, hx⟩).1 ∧
          |S.edgeEta (jref ⟨x, hx⟩).1 q| ≤ 8 * Δ ∧ S.edgeHeightRaw q ≤ 8 * Δ) ∧
        dist q (jref ⟨x, hx⟩).1 < boundaryStageDomain Δ 1 * S.rho (jref ⟨x, hx⟩).1 ∧
        S.edgeEta (jref ⟨x, hx⟩).1 q = S.edgeEta (jref ⟨x, hx⟩).1 (pre ⟨x, hx⟩) := by
  intro x hx q hq
  have h := hpre ⟨x, hx⟩
  exact (S.edge_preimage_core hΛ hΔ0 hμ hτ hΔΛ (jref ⟨x, hx⟩) h.1
    (h.2.1.trans (edgeTable_scalar_seven_le_eight_BPE Δ hΔ0))
    (h.2.2.1.trans (edgeTable_scalar_seven_le_eight_BPE Δ hΔ0)) (hq.trans h.2.2.2.symm)).1

theorem edgeStage_scale_ratio_bounds {sg : ℝ} (hsg : 0 ≤ sg) (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) :
    ∀ sel : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → W.pieceInterior ⊤,
      (∀ x ∈ (actualSlots S).stageCloudEnlarged 1,
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap (sel x).val) = x) →
      ∀ L' : ℝ, 0 ≤ L' → L' * sg ≤ 1 / 5 →
      ∀ x ∈ (actualSlots S).stageCloudEnlarged 1,
      ∀ y ∈ (actualSlots S).stageCloudEnlarged 1,
        dist y x ≤ L' * max (sg * S.rho (sel y)) (sg * S.rho (sel x)) →
        sg * S.rho (sel x) / (5 / 3) ≤ sg * S.rho (sel y) ∧
          sg * S.rho (sel y) ≤ 5 / 3 * (sg * S.rho (sel x)) := by
  intro sel hsel L' hL' hLsg x hx y hy hd
  have hpx : (actualSlots S).stageProj 1 (S.boundaryOriginalMap (sel x).val) ∈
      (actualSlots S).stageCloudEnlarged 1 := by rw [hsel x hx]; exact hx
  have hpy : (actualSlots S).stageProj 1 (S.boundaryOriginalMap (sel y).val) ∈
      (actualSlots S).stageCloudEnlarged 1 := by rw [hsel y hy]; exact hy
  have hd' : dist ((actualSlots S).stageProj 1 (S.boundaryOriginalMap (sel y).val))
      ((actualSlots S).stageProj 1 (S.boundaryOriginalMap (sel x).val)) ≤
      L' * max (sg * S.rho (sel y).val) (sg * S.rho (sel x).val) := by
    rw [hsel y hy, hsel x hx]
    exact hd
  have hr := S.edge_scale_ratio hΛ hΔ1 hΛΔ hV hβ1 hb hsg hL' hLsg hpx hpy hd'
  have h1 := mul_le_mul_of_nonneg_left hr.1 hsg
  have h2 := mul_le_mul_of_nonneg_left hr.2 hsg
  have e1 : sg * S.rho (sel x).val / (5 / 3) = sg * (3 / 5 * S.rho (sel x).val) :=
    edgeTable_scalar_lower_scale_BPE _ _
  have e2 : 5 / 3 * (sg * S.rho (sel x).val) = sg * (5 / 3 * S.rho (sel x).val) :=
    mul_left_comm _ _ _
  exact ⟨by rw [e1]; exact h1, by rw [e2]; exact h2⟩

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse
