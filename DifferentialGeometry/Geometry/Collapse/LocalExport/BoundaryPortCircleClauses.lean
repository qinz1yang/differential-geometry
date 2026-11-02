import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageSubmersion
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainEScaleB
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstCloudCoverage
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimMarkers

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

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
