module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainEScaleB
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCutoffTwo
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortChartFamilyBindings
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstCloudCoverage
public import DifferentialGeometry.Geometry.Metric.LipschitzScale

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

attribute [local instance] interiorCharted interiorManifold

section Generic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem norm_inl_sub_le_augIntProj (y x : BlockSpace (fun _ : ι ⊕ κ => ℝ²)) (t : ι) :
    ‖y (Sum.inl t) - x (Sum.inl t)‖ ≤ ‖augIntProjCLM (y - x)‖ := by
  have h : augIntProjCLM (y - x) t = y (Sum.inl t) - x (Sum.inl t) := by
    rw [augIntProjCLM_apply]
    rfl
  rw [← h]
  exact PiLp.norm_apply_le _ _

end Generic

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem boundaryOriginalMap_inl (x : W.pieceInterior ⊤) (t : S.IntTag) :
    S.boundaryOriginalMap x.val (Sum.inl t) = S.interiorMapOn x t := by
  change S.interiorMapW x.val t = _
  rw [S.interiorMapW_val x]

theorem augIntProj_stageTwo (x : W.pieceInterior ⊤) :
    augIntProjCLM ((actualSlots S).stageProj 2 (S.boundaryOriginalMap x.val)) =
      blockRestrict (S.stageTags 2) (S.interiorMapOn x) := by
  refine PiLp.ext fun t => ?_
  rw [augIntProjCLM_apply]
  simp only [BoundaryInteriorSlots.stageProj, BoundaryInteriorSlots.stageTagsAug,
    blockRestrict_apply, Finset.inl_mem_disjSum, actualSlots_stageTags]
  split_ifs
  · exact S.boundaryOriginalMap_inl x t
  · rfl

theorem slimMarker_stageTwo (j : S.SlimIdx) (q : W.pieceInterior ⊤) :
    S.slimMarker j ((actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val)) =
      S.rho j.1 * (letI := inducedMetricSpace S.completion.metric
        letI := S.completion.complete
        S.family.slim.cutoff j.1 q) := by
  rw [slimMarker_stageProj S 2 j, (S.slimBlock_boundaryOriginalMap j q.val).2,
    S.slimCutoffW_val]

theorem slimVector_stageTwo (j : S.SlimIdx) (q : W.pieceInterior ⊤) :
    S.slimVector j ((actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val)) =
      (S.rho j.1 * (letI := inducedMetricSpace S.completion.metric
        letI := S.completion.complete
        S.family.slim.cutoff j.1 q)) • planeAxis (S.slimEta j.1 q) := by
  rw [slimVector_stageProj S 2 j, (S.slimBlock_boundaryOriginalMap j q.val).1,
    S.slimCutoffW_val, S.slimCoordW_val, S.slimEta_eq_coord]

theorem slim_cutoff_eq_one (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| ≤ 8 * (100000 * Δ)) :
    (letI := inducedMetricSpace S.completion.metric
     letI := S.completion.complete
     S.family.slim.cutoff j.1 q) = 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  rw [S.family.slim.cutoff_eq_centre_cutoff_of_mem hj]
  rw [S.slimEta_eq_coord] at hη
  refine (S.family.slim.centre j.1 hj).cutoff_eq_one_of_abs_coord_le ?_
    (by linarith only [hη])
  rw [mem_ball]
  have h : (10 : ℝ) ^ 6 * Δ * S.rho j.1 = 1000000 * Δ * S.rho j.1 := by norm_num
  rw [h]
  exact hd

theorem slim_dist_le_of_cutoff_ne_zero (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.slim.cutoff j.1 q) ≠ 0) :
    letI := inducedMetricSpace S.completion.metric
    dist q j.1 ≤ 910000 * Δ * S.rho j.1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have h := S.family.slim.tsupport_cutoff_subset j.1 (subset_tsupport _ hq)
  rw [mem_closedBall] at h
  have he : 91 / 100 * (10 ^ 6 * Δ) * S.rho j.1 = 910000 * Δ * S.rho j.1 := by ring
  rw [he] at h
  exact h

theorem exists_core_of_mem_stageCloud_two {x : BoundaryAmbient S.IntTag
    (Fin S.boundaryCollar.cusp.count)} (hx : x ∈ (actualSlots S).stageCloud 2) :
    ∃ (j : S.SlimIdx) (p : W.pieceInterior ⊤),
      (letI := inducedMetricSpace S.completion.metric; dist p j.1 < 1000000 * Δ * S.rho j.1) ∧
      |S.slimEta j.1 p| ≤ 7 * (100000 * Δ) ∧
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val) = x := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [actualSlots_stageCore, mem_iUnion₂] at hp
  obtain ⟨m, hm, hpm⟩ := hp
  rcases m with j | j | j
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])
  · exact ⟨j, p, hpm.1, hpm.2, rfl⟩
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])

theorem exists_core_of_mem_stageCloudEnlarged_two {x : BoundaryAmbient S.IntTag
    (Fin S.boundaryCollar.cusp.count)} (hx : x ∈ (actualSlots S).stageCloudEnlarged 2) :
    ∃ (j : S.SlimIdx) (p : W.pieceInterior ⊤),
      (letI := inducedMetricSpace S.completion.metric; dist p j.1 < 1000000 * Δ * S.rho j.1) ∧
      |S.slimEta j.1 p| ≤ 8 * (100000 * Δ) ∧
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val) = x := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [actualSlots_stageEnlargement, mem_iUnion₂] at hp
  obtain ⟨m, hm, hpm⟩ := hp
  rcases m with j | j | j
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])
  · exact ⟨j, p, hpm.1, hpm.2, rfl⟩
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])

theorem stageProj_mem_stageCloudEnlarged_two (j : S.SlimIdx) {p : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist p j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 p| ≤ 8 * (100000 * Δ)) :
    (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val) ∈
      (actualSlots S).stageCloudEnlarged 2 :=
  ⟨p, mem_iUnion₂.mpr ⟨.inr (.inl j), rfl, hd, hη⟩, rfl⟩

theorem stageProj_mem_stageCloud_two (j : S.SlimIdx) {p : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist p j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 p| ≤ 7 * (100000 * Δ)) :
    (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val) ∈
      (actualSlots S).stageCloud 2 :=
  ⟨p, mem_iUnion₂.mpr ⟨.inr (.inl j), rfl, hd, hη⟩, rfl⟩

theorem slim_full_marker {x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hx : x ∈ (actualSlots S).stageCloudEnlarged 2) :
    ∃ j : S.SlimIdx, S.slimMarker j x = S.rho j.1 := by
  obtain ⟨j, p, hd, hη, rfl⟩ := S.exists_core_of_mem_stageCloudEnlarged_two hx
  refine ⟨j, ?_⟩
  rw [S.slimMarker_stageTwo j p, S.slim_cutoff_eq_one j hd hη, mul_one]

theorem slim_marker_scale (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (j : S.SlimIdx) (q : W.pieceInterior ⊤)
    (hpos : 0 < S.slimMarker j
      ((actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val))) :
    3 * S.rho j.1 / 4 ≤ S.rho q.val ∧ S.rho q.val ≤ 5 * S.rho j.1 / 4 := by
  have hV0 : 0 ≤ V := hV
  have hβ1' : 0 < β 1 := hβ1
  have hb' : 0 < b := hb
  rw [slimMarker_stageProj S 2 j, (S.slimBlock_boundaryOriginalMap j q.val).2] at hpos
  have hrj := S.rho_pos j.1
  have hc : 0 < S.slimCutoffW j q.val := pos_of_mul_pos_right hpos hrj.le
  rw [S.slimCutoffW_val] at hc
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hd0 := S.slim_dist_le_of_cutoff_ne_zero j hc.ne'
  have hΔ0 : 0 ≤ Δ := zero_le_one.trans hΔ1
  have hD : 910000 * Δ * S.rho j.1 ≤ 1000000 * Δ * S.rho j.1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hΔ0) hrj.le
  have hd : dist q j.1 ≤ 1000000 * Δ * S.rho j.1 := hd0.trans hD
  have hD0 : 0 ≤ 1000000 * Δ := mul_nonneg (by norm_num) hΔ0
  have hΛD : ((Real.toNNReal Λ : NNReal) : ℝ) * (1000000 * Δ) ≤ 1 / 4 := by
    rw [Real.coe_toNNReal _ hΛ]
    nlinarith only [hΛΔ]
  let r : W.pieceInterior ⊤ → ℝ := fun x => S.rho x.val
  have hr : ∀ x, 0 < r x := fun x => S.rho_pos x.val
  have hlip : LipschitzWith (Real.toNNReal Λ) r := S.family.lipschitz_scale
  have h := DifferentialGeometry.Geometry.Metric.ratio_bounds_of_lipschitz_of_dist_le
    hr hlip hD0 hΛD (c := j.1) (x := q) hd
  constructor
  · simpa only [r, div_mul_eq_mul_div] using h.1
  · simpa only [r, div_mul_eq_mul_div] using h.2

theorem lipschitzWith_slimMarker (j : S.SlimIdx) :
    LipschitzWith 1 (S.slimMarker j) :=
  ContinuousLinearMap.lipschitzWith_of_opNorm_le (by
    rw [NNReal.coe_one]
    exact norm_blockMarkerCLM_le _)

theorem slim_scale_ratio (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) {σ L' : ℝ} (hσ : 0 ≤ σ) (hL' : 0 ≤ L')
    (hLσ : L' * σ ≤ 1 / 5) {p q : W.pieceInterior ⊤}
    (hp : (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val) ∈
      (actualSlots S).stageCloudEnlarged 2)
    (hq : (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) ∈
      (actualSlots S).stageCloudEnlarged 2)
    (hd : dist ((actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val))
        ((actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val)) ≤
      L' * max (σ * S.rho q.val) (σ * S.rho p.val)) :
    3 / 5 * S.rho p.val ≤ S.rho q.val ∧ S.rho q.val ≤ 5 / 3 * S.rho p.val := by
  obtain ⟨i, hi⟩ := S.slim_full_marker hp
  obtain ⟨j, hj⟩ := S.slim_full_marker hq
  exact scale_ratio_of_any_preimages
    (fun p : W.pieceInterior ⊤ =>
      (actualSlots S).stageProj 2 (S.boundaryOriginalMap p.val))
    (fun p : W.pieceInterior ⊤ => S.rho p.val) (fun j : S.SlimIdx => S.slimMarker j)
    (fun j : S.SlimIdx => S.rho j.1) (fun j => S.rho_pos j.1)
    (fun j => S.lipschitzWith_slimMarker j)
    (fun j q h => S.slim_marker_scale hΛ hΔ1 hΛΔ hV hβ1 hb j q h) hσ hL' hLσ
    (p := p) (q := q) (i := i) (j := j) hi hj hd

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse

section PortCircleClausesBody

set_option autoImplicit false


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

attribute [local instance] interiorCharted interiorManifold

theorem stageDomain_zero (Δ : ℝ) : boundaryStageDomain Δ 0 = 10 :=
  rfl

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem stageCentres_zero :
    S.stageCentres 0 = (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.circle.centres) :=
  rfl

theorem stageTags_zero : S.stageTags 0 = Finset.univ :=
  rfl

open Classical in
theorem blockRestrict_stageTags_zero (z : BlockSpace (fun _ : S.IntTag => ℝ²)) :
    blockRestrict (S.stageTags 0) z = z := by
  rw [S.stageTags_zero, blockRestrict_univ]
  rfl

theorem augIntProj_stageZero (x : W.pieceInterior ⊤) :
    augIntProjCLM ((actualSlots S).stageProj 0 (S.boundaryOriginalMap x.val)) =
      S.interiorMapOn x := by
  rw [stageProj_zero S]
  refine PiLp.ext fun t => ?_
  rw [augIntProjCLM_apply]
  exact S.boundaryOriginalMap_inl x t

theorem interiorMapOn_eq_of_stageProj_zero {p q : W.pieceInterior ⊤}
    (h : (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) =
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val)) :
    S.interiorMapOn q = S.interiorMapOn p := by
  rw [← S.augIntProj_stageZero q, h, S.augIntProj_stageZero p]

theorem augIntProj_sub_stageZero (p q : W.pieceInterior ⊤) :
    augIntProjCLM ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) -
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val)) =
      S.interiorMapOn q - S.interiorMapOn p := by
  rw [map_sub, S.augIntProj_stageZero q, S.augIntProj_stageZero p]

theorem exists_core_of_mem_stageCloud_zero {x : BoundaryAmbient S.IntTag
    (Fin S.boundaryCollar.cusp.count)} (hx : x ∈ (actualSlots S).stageCloud 0) :
    ∃ (j : S.CircleIdx) (p : W.pieceInterior ⊤),
      (letI := inducedMetricSpace S.completion.metric; dist p j.1 < 200 * S.rho j.1) ∧
      ‖S.circleEta j.1 p‖ ≤ 7 ∧
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val) = x := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [actualSlots_stageCore, mem_iUnion₂] at hp
  obtain ⟨m, hm, hpm⟩ := hp
  rcases m with j | j | j
  · exact ⟨j, p, hpm.1, hpm.2, rfl⟩
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])

theorem exists_core_of_mem_stageCloudEnlarged_zero {x : BoundaryAmbient S.IntTag
    (Fin S.boundaryCollar.cusp.count)} (hx : x ∈ (actualSlots S).stageCloudEnlarged 0) :
    ∃ (j : S.CircleIdx) (p : W.pieceInterior ⊤),
      (letI := inducedMetricSpace S.completion.metric; dist p j.1 < 200 * S.rho j.1) ∧
      ‖S.circleEta j.1 p‖ ≤ 8 ∧
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val) = x := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [actualSlots_stageEnlargement, mem_iUnion₂] at hp
  obtain ⟨m, hm, hpm⟩ := hp
  rcases m with j | j | j
  · exact ⟨j, p, hpm.1, hpm.2, rfl⟩
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])

theorem stageProj_mem_stageCloud_zero (j : S.CircleIdx) {p : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist p j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 p‖ ≤ 7) :
    (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val) ∈
      (actualSlots S).stageCloud 0 :=
  ⟨p, mem_iUnion₂.mpr ⟨.inl j, rfl, hd, hη⟩, rfl⟩

theorem stageProj_mem_stageCloudEnlarged_zero (j : S.CircleIdx) {p : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist p j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 p‖ ≤ 8) :
    (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val) ∈
      (actualSlots S).stageCloudEnlarged 0 :=
  ⟨p, mem_iUnion₂.mpr ⟨.inl j, rfl, hd, hη⟩, rfl⟩

theorem circle_dist_lt_ten (j : S.CircleIdx) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ ≤ 8) :
    letI := inducedMetricSpace S.completion.metric
    dist q j.1 < boundaryStageDomain Δ 0 * S.rho j.1 := by
  rw [stageDomain_zero]
  rw [S.circleEta_eq_circleCoordW j q] at hη
  exact S.toBoundarySupplyCore.circle_dist_lt_ten j q hd hη

theorem circle_preimage_core (j : S.CircleIdx) {p q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist p j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 p‖ ≤ 8)
    (hpq : (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) =
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val)) :
    letI := inducedMetricSpace S.completion.metric
    (dist q j.1 < 200 * S.rho j.1 ∧ ‖S.circleEta j.1 q‖ ≤ 8) ∧
      dist q j.1 < boundaryStageDomain Δ 0 * S.rho j.1 ∧
      S.circleEta j.1 q = S.circleEta j.1 p := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hj : j.1 ∈ S.family.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hF := S.interiorMapOn_eq_of_stageProj_zero hpq
  rw [S.interiorMapOn_eq_cgpGlobalMap] at hF
  have hc := S.circleEta_eq_cgpCircleCoord j
  have hη' : ‖circleCoord S.family.toLocalChartFamilyWithEdgeFamilyOn j.1 hj p‖ ≤ 8 := by
    rw [← hc]
    exact hη
  obtain ⟨hqd, hqη⟩ := eq_coord_of_globalBlockMap_eq S.family.toLocalChartFamilyWithEdgeFamilyOn hj j rfl hd hη' hF
  have hqe : S.circleEta j.1 q = S.circleEta j.1 p := by
    rw [hc]
    exact hqη
  have hq8 : ‖S.circleEta j.1 q‖ ≤ 8 := by
    rw [hqe]
    exact hη
  exact ⟨⟨hqd, hq8⟩, S.circle_dist_lt_ten j hqd hq8, hqe⟩

theorem circle_localization (j : S.CircleIdx) {p q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist p j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 p‖ ≤ 7) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1 / 100)
    (hpq : ‖augIntProjCLM ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) -
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val))‖ ≤ R * S.rho j.1) :
    letI := inducedMetricSpace S.completion.metric
    (dist q j.1 < 200 * S.rho j.1 ∧ ‖S.circleEta j.1 q‖ ≤ 8) ∧
      dist q j.1 < boundaryStageDomain Δ 0 * S.rho j.1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hj : j.1 ∈ S.family.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  rw [S.augIntProj_sub_stageZero, S.interiorMapOn_eq_cgpGlobalMap, ← dist_eq_norm] at hpq
  have hc := S.circleEta_eq_cgpCircleCoord j
  have hη' : ‖circleCoord S.family.toLocalChartFamilyWithEdgeFamilyOn j.1 hj p‖ ≤ 7 := by
    rw [← hc]
    exact hη
  obtain ⟨hqd, -, -, hqη⟩ :=
    localizes_of_dist_globalBlockMap_le S.family.toLocalChartFamilyWithEdgeFamilyOn hj j rfl hd hη' hR0 hR hpq
  have hq8 : ‖S.circleEta j.1 q‖ ≤ 8 := by
    rw [hc]
    exact hqη.le
  exact ⟨⟨hqd, hq8⟩, S.circle_dist_lt_ten j hqd hq8⟩

theorem circle_coverage (j : S.CircleIdx) {p : W.pieceInterior ⊤}
    (hη : ‖S.circleEta j.1 p‖ ≤ 7) {u : ℝ²} (hu : ‖u - S.circleEta j.1 p‖ ≤ 1) :
    letI := inducedMetricSpace S.completion.metric
    ∃ q : W.pieceInterior ⊤, (dist q j.1 < 200 * S.rho j.1 ∧ ‖S.circleEta j.1 q‖ ≤ 8) ∧
      dist q j.1 < boundaryStageDomain Δ 0 * S.rho j.1 ∧ S.circleEta j.1 q = u ∧
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) ∈
        (actualSlots S).stageCloudEnlarged 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hj : j.1 ∈ S.family.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hu8 : ‖u‖ ≤ 8 := by
    have := norm_le_norm_add_norm_sub' u (S.circleEta j.1 p)
    linarith
  obtain ⟨q, hqd, hqu⟩ :=
    circleCoord_exists_eq_of_norm_lt S.family.toLocalChartFamilyWithEdgeFamilyOn hj (lt_of_le_of_lt hu8 (by norm_num))
  have hc := S.circleEta_eq_cgpCircleCoord j
  have hqe : S.circleEta j.1 q = u := by
    rw [hc]
    exact hqu
  have hq8 : ‖S.circleEta j.1 q‖ ≤ 8 := by
    rw [hqe]
    exact hu8
  exact ⟨q, ⟨hqd, hq8⟩, S.circle_dist_lt_ten j hqd hq8, hqe,
    S.stageProj_mem_stageCloudEnlarged_zero j hqd hq8⟩

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse

end PortCircleClausesBody
