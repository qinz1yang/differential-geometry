module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainEScaleB
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstCloudCoverage
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimMarkers
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortCircleModelFacts
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortCircleTransport
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimClausesB
public import DifferentialGeometry.Geometry.Metric.BlockMap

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

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem interiorMapOn_circle_block (j : S.CircleIdx) (q : W.pieceInterior ⊤) :
    S.interiorMapOn q (.inl j) =
      WithLp.toLp 2 ((S.rho j.1 * (letI := inducedMetricSpace S.completion.metric
          letI := S.completion.complete
          S.family.circle.cutoff j.1 q)) • S.circleEta j.1 q,
        S.rho j.1 * (letI := inducedMetricSpace S.completion.metric
          letI := S.completion.complete
          S.family.circle.cutoff j.1 q)) := by
  rw [S.circleEta_eq_circleCoordW j q, S.circleCoordW_val j q]
  rfl

theorem circleBlock_stageZero (j : S.CircleIdx) (q : W.pieceInterior ⊤) :
    (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) (Sum.inl (.inl j)) =
      WithLp.toLp 2 ((S.rho j.1 * (letI := inducedMetricSpace S.completion.metric
          letI := S.completion.complete
          S.family.circle.cutoff j.1 q)) • S.circleEta j.1 q,
        S.rho j.1 * (letI := inducedMetricSpace S.completion.metric
          letI := S.completion.complete
          S.family.circle.cutoff j.1 q)) := by
  rw [stageProj_zero S, S.boundaryOriginalMap_inl q (.inl j),
    S.interiorMapOn_circle_block j q]

theorem circleMarker_stageZero (j : S.CircleIdx) (q : W.pieceInterior ⊤) :
    S.circleMarker j ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val)) =
      S.rho j.1 * (letI := inducedMetricSpace S.completion.metric
        letI := S.completion.complete
        S.family.circle.cutoff j.1 q) := by
  rw [BoundarySupplyCore.circleMarker, blockMarkerCLM_apply, S.circleBlock_stageZero j q]
  rfl

theorem circle_cutoff_eq_one (j : S.CircleIdx) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ ≤ 8) :
    (letI := inducedMetricSpace S.completion.metric
     letI := S.completion.complete
     S.family.circle.cutoff j.1 q) = 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  rw [S.circleEta_eq_cgpCircleCoord j] at hη
  exact cutoff_eq_one_of_coord_le S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero j hd hη

theorem circle_full_marker {x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hx : x ∈ (actualSlots S).stageCloudEnlarged 0) :
    ∃ j : S.CircleIdx, S.circleMarker j x = S.rho j.1 := by
  obtain ⟨j, p, hd, hη, rfl⟩ := S.exists_core_of_mem_stageCloudEnlarged_zero hx
  refine ⟨j, ?_⟩
  rw [S.circleMarker_stageZero j p, S.circle_cutoff_eq_one j hd hη, mul_one]

theorem circle_marker_scale (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (j : S.CircleIdx) (q : W.pieceInterior ⊤)
    (hpos : 0 < S.circleMarker j
      ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val))) :
    3 * S.rho j.1 / 4 ≤ S.rho q.val ∧ S.rho q.val ≤ 5 * S.rho j.1 / 4 := by
  rw [stageProj_zero S, (S.circleBlock_boundaryOriginalMap j q.val).2] at hpos
  have hrj := S.rho_pos j.1
  have hc : 0 < S.circleCutoffW j q.val := pos_of_mul_pos_right hpos hrj.le
  obtain ⟨h1, h2⟩ := S.circle_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb j q.val hc
  constructor <;> linarith only [h1, h2]

theorem lipschitzWith_circleMarker (j : S.CircleIdx) :
    LipschitzWith 1 (S.circleMarker j) :=
  ContinuousLinearMap.lipschitzWith_of_opNorm_le (by
    rw [NNReal.coe_one]
    exact norm_blockMarkerCLM_le _)

theorem circle_scale_ratio (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) {σ L' : ℝ} (hσ : 0 ≤ σ) (hL' : 0 ≤ L')
    (hLσ : L' * σ ≤ 1 / 5) {p q : W.pieceInterior ⊤}
    (hp : (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val) ∈
      (actualSlots S).stageCloudEnlarged 0)
    (hq : (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) ∈
      (actualSlots S).stageCloudEnlarged 0)
    (hd : dist ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val))
        ((actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val)) ≤
      L' * max (σ * S.rho q.val) (σ * S.rho p.val)) :
    3 / 5 * S.rho p.val ≤ S.rho q.val ∧ S.rho q.val ≤ 5 / 3 * S.rho p.val := by
  obtain ⟨i, hi⟩ := S.circle_full_marker hp
  obtain ⟨j, hj⟩ := S.circle_full_marker hq
  exact scale_ratio_of_any_preimages
    (fun p : W.pieceInterior ⊤ =>
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val))
    (fun p : W.pieceInterior ⊤ => S.rho p.val) (fun j : S.CircleIdx => S.circleMarker j)
    (fun j : S.CircleIdx => S.rho j.1) (fun j => S.rho_pos j.1)
    (fun j => S.lipschitzWith_circleMarker j)
    (fun j q h => S.circle_marker_scale hΛ hΔ1 hΛΔ hV hβ1 hb j q h) hσ hL' hLσ hi hj hd

theorem markerCLM_circle (j : S.CircleIdx) :
    S.markerCLM (.inl j) = S.circleMarker j :=
  rfl

theorem markerTag_circle (j : S.CircleIdx) : S.markerTag (.inl j) = .inl j :=
  rfl

theorem zeroBlockCLM_stageZero (k : S.ZeroIdx) (q : W.pieceInterior ⊤) :
    S.zeroBlockCLM k ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val)) =
      S.interiorMapOn q (S.zeroTag k) := by
  rw [BoundarySupplyCore.zeroBlockCLM, blockProjCLM_apply, stageProj_zero S]
  exact S.boundaryOriginalMap_inl q _

variable (a : S.CircleIdx) (Ac : S.IntTag → ℝ² →L[ℝ] ℝ²) (cc : S.IntTag → ℝ²)
  (A1 : S.IntTag → ℝ² →L[ℝ] ℝ) (c1 : S.IntTag → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ)

set_option backward.isDefEq.lazyProjDelta false in
theorem circleModelOf_marker_fderiv (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hΔ1 : 1 ≤ Δ) {eg : ℝ} (heg0 : 0 ≤ eg) (heg : eg < 1 / 100) (j : S.CircleIdx)
    {q : W.pieceInterior ⊤}
    (hqa : letI := inducedMetricSpace S.completion.metric; dist q a.1 < 200 * S.rho a.1)
    (hqj : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hcq : (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.circle.cutoff j.1 q) = 1)
    (hηq : ‖S.circleEta j.1 q‖ ≤ 351 / 49 * 1)
    (hTG : ‖(S.rho a.1)⁻¹ • S.interiorMapOn q -
      S.circleModelOf a Ac cc A1 c1 Bτ cτ (S.circleEta a.1 q)‖ < eg) (v : ℝ²) :
    ((fderiv ℝ (S.circleModelOf a Ac cc A1 c1 Bτ cτ) (S.circleEta a.1 q) v)
      (S.markerTag (.inl j))).snd = 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hra := S.rho_pos a.1
  have hrj := S.rho_pos j.1
  have hC : Λ * 200 ≤ 1 / 200 := by nlinarith only [hΛΔ, hΛ, hΔ1]
  have hratio := ratio_ge_of_common_point (ρ := fun x : W.pieceInterior ⊤ => S.rho x)
    S.family.lipschitz_scale hΛ hra hrj hqa hqj hC hC
  have hs : 99 / 100 ≤ S.rho j.1 / S.rho a.1 := by rw [le_div_iff₀ hra]; exact hratio
  have hy : S.interiorMapOn q (.inl j) =
      WithLp.toLp 2 ((S.rho j.1 * 1) • S.circleEta j.1 q, S.rho j.1 * 1) := by
    rw [S.interiorMapOn_circle_block j q, hcq]
  have hTG' : ‖(S.rho a.1)⁻¹ • S.interiorMapOn q -
      tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1 Bτ cτ
        (S.circleEta a.1 q)‖ < eg := by
    simpa only [S.circleModelOf_eq] using hTG
  have h : blockMarkerCLM (.inl j : BlockTag S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero)
      (fderiv ℝ (tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1 Bτ cτ)
        (S.circleEta a.1 q) v) = 0 :=
    tcpPrunedModel_marker_fderiv S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1
      c1 Bτ cτ j hs heg0 heg hηq hy hTG' v
  rw [S.circleModelOf_eq, S.markerTag_circle]
  rw [blockMarkerCLM_apply] at h
  exact h

theorem circle_full_marker_point (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) {eg : ℝ}
    (heg0 : 0 ≤ eg) (heg : eg < 1 / 100) {εc σ' : ℝ} (hε : 0 < εc) (hσ : 0 ≤ σ')
    (hσε : σ' ≤ εc / 10000) (j : S.CircleIdx) {p q ry rx : W.pieceInterior ⊤}
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hpd : letI := inducedMetricSpace S.completion.metric; dist p j.1 < 200 * S.rho j.1)
    (hpη : ‖S.circleEta j.1 p‖ ≤ 7)
    (hqd : letI := inducedMetricSpace S.completion.metric; dist q a.1 < 200 * S.rho a.1)
    (hqη : ‖S.circleEta a.1 q‖ ≤ 7)
    (hqy : (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) = y)
    (hry : (actualSlots S).stageProj 0 (S.boundaryOriginalMap ry.val) = y)
    (hrx : (actualSlots S).stageProj 0 (S.boundaryOriginalMap rx.val) =
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val))
    (hmeet : (closedBall y (80 * εc⁻¹ * (σ' * S.rho ry)) ∩
      ball ((actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val))
        (8 * εc⁻¹ * (σ' * S.rho rx))).Nonempty)
    (hTG : ‖(S.rho a.1)⁻¹ • S.interiorMapOn q -
      S.circleModelOf a Ac cc A1 c1 Bτ cτ (S.circleEta a.1 q)‖ < eg) :
    S.markerCLM (.inl j) y = S.rho j.1 ∧
      ∀ v : ℝ², ((fderiv ℝ (S.circleModelOf a Ac cc A1 c1 Bτ cτ) (S.circleEta a.1 q) v)
        (S.markerTag (.inl j))).snd = 0 := by
  have hrj := S.rho_pos j.1
  have hcp := S.circle_cutoff_eq_one j hpd (hpη.trans (by norm_num))
  have hq8 := S.stageProj_mem_stageCloudEnlarged_zero a hqd (hqη.trans (by norm_num))
  have hfullp : S.circleMarker j ((actualSlots S).stageProj 0
      (S.boundaryOriginalMap p.val)) = S.rho j.1 := by
    rw [S.circleMarker_stageZero j p, hcp, mul_one]
  have hqfull : ∃ i : S.CircleIdx, S.circleMarker i y = S.rho i.1 := by
    obtain ⟨i, hi⟩ := S.circle_full_marker hq8
    exact ⟨i, by rw [hqy] at hi; exact hi⟩
  have hFD : dist ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val))
      ((actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val)) < S.rho j.1 / 50 := by
    have h : dist y ((actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val)) <
        S.rho j.1 / 50 :=
      contributor_dist_lt_fiftieth_of_full_marker
        (P := Bool)
        (f := fun k => cond k
          ((actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val)) y)
        (ρ := fun k => cond k (S.rho rx.val) (S.rho ry.val))
        (marker := fun i x => S.circleMarker i x)
        (R := fun i => S.rho i.1)
        (fun i => S.rho_pos i.1)
        (fun i => S.lipschitzWith_circleMarker i)
        (fun k => by
          cases k
          · exact hqfull
          · exact ⟨j, hfullp⟩)
        (fun i k h => by
          cases k
          · have h' : 0 < S.circleMarker i ((actualSlots S).stageProj 0
                (S.boundaryOriginalMap ry.val)) := by rw [← hry] at h; exact h
            exact S.circle_marker_scale hΛ hΔ1 hΛΔ hV hβ1 hb i ry h'
          · have h' : 0 < S.circleMarker i ((actualSlots S).stageProj 0
                (S.boundaryOriginalMap rx.val)) := by rw [← hrx] at h; exact h
            exact S.circle_marker_scale hΛ hΔ1 hΛΔ hV hβ1 hb i rx h')
        hε hσ hσε true false j hfullp hmeet
    rw [← hqy] at h
    exact h
  have hxb : (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val)
      (Sum.inl (.inl j)) =
      WithLp.toLp 2 ((S.rho j.1 * 1) • S.circleEta j.1 p, S.rho j.1 * 1) := by
    rw [S.circleBlock_stageZero j p, hcp]
  have hblk := BlockSpace.dist_lt_of_eq (S.circleBlock_stageZero j q) hxb hFD
  have hfv := fv_of_block_dist hrj le_rfl (by simpa only [mul_one] using hpη) hblk
  have hζ := hfv.1
  have hv := hfv.2
  have hcq0 : 0 < S.circleCutoffW j q.val := by
    rw [S.circleCutoffW_val j q]
    exact lt_trans (by norm_num) hζ
  have hqj := S.circle_dist_lt_of_cutoff_pos j q hcq0
  have hcq := S.circle_cutoff_eq_one j hqj
    (le_trans (le_of_lt hv) (by norm_num))
  refine ⟨?_, fun v => ?_⟩
  · rw [S.markerCLM_circle j, ← hqy, S.circleMarker_stageZero j q, hcq, mul_one]
  exact S.circleModelOf_marker_fderiv a Ac cc A1 c1 Bτ cτ hΛ hΛΔ hΔ1 heg0 heg j hqd hqj hcq
    hv.le hTG v

theorem circleModelOf_zero_eq_zero (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hΔ1 : 1 ≤ Δ) (hT : 0 < T) (he : e < 1 / 40) (k : S.ZeroIdx)
    (hρa : 80 / 3 * (S.zeroRadius k / T) < S.rho a.1) (u : ℝ²) :
    S.circleModelOf a Ac cc A1 c1 Bτ cτ u (S.zeroTag k) = 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hΛ10 : Λ * 10 ≤ 1 / 4 := by nlinarith only [hΛΔ, hΛ, hΔ1]
  have habs := zero_not_listed S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn hΛ hΛ10 hT he
    (i := a.1) k hρa
  exact tcpPrunedModel_zero_of_not_listed S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc
    A1 c1 Bτ cτ k habs u

theorem circle_zero_block_point (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (hT : 1600 * (1000000 * Δ) ≤ T) (he : e < 1 / 40) {εc σ' : ℝ} (hε : 0 < εc)
    (hσε : σ' ≤ εc / 10000) (k : S.ZeroIdx) {p q ry rx : W.pieceInterior ⊤}
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hp : (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val) ∈
      (actualSlots S).stageCloud 0)
    (hρp : 200 * S.zeroRadius k / T < S.rho p)
    (hqd : letI := inducedMetricSpace S.completion.metric; dist q a.1 < 200 * S.rho a.1)
    (hqη : ‖S.circleEta a.1 q‖ ≤ 7)
    (hqy : (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) = y)
    (hry : (actualSlots S).stageProj 0 (S.boundaryOriginalMap ry.val) = y)
    (hrx : (actualSlots S).stageProj 0 (S.boundaryOriginalMap rx.val) =
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val))
    (hmeet : (closedBall y (80 * εc⁻¹ * (σ' * S.rho ry)) ∩
      ball ((actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val))
        (8 * εc⁻¹ * (σ' * S.rho rx))).Nonempty) :
    S.zeroBlockCLM k y = 0 ∧
      ∀ v : ℝ², (fderiv ℝ (S.circleModelOf a Ac cc A1 c1 Bτ cτ) (S.circleEta a.1 q) v)
        (S.zeroTag k) = 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  subst hqy
  have hΔ : 0 < Δ := by linarith only [hΔ1]
  have hT0 : 0 < T := by linarith only [hT, hΔ]
  have hR := (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have hRk : 0 < S.zeroRadius k := hR
  have hra := S.rho_pos a.1
  have hp8 : (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val) ∈
      (actualSlots S).stageCloudEnlarged 0 :=
    actualSlots_stageCloud_subset S hΔ.le 0 hp
  have hq8 := S.stageProj_mem_stageCloudEnlarged_zero a hqd (by linarith only [hqη])
  have hrx8 : (actualSlots S).stageProj 0 (S.boundaryOriginalMap rx.val) ∈
      (actualSlots S).stageCloudEnlarged 0 := by rw [hrx]; exact hp8
  have hry8 : (actualSlots S).stageProj 0 (S.boundaryOriginalMap ry.val) ∈
      (actualSlots S).stageCloudEnlarged 0 := by rw [hry]; exact hq8
  obtain ⟨z, hz1, hz2⟩ := hmeet
  have hεi : 0 < εc⁻¹ := inv_pos.mpr hε
  have hrxp := S.rho_pos rx.val
  have hryp := S.rho_pos ry.val
  have h1 := mem_closedBall.mp hz1
  have h2 := mem_ball.mp hz2
  have hσ : 0 < σ' := by
    by_contra hneg
    replace hneg := not_lt.mp hneg
    have h3 : σ' * S.rho rx.val ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hrxp.le
    have h4 : 8 * εc⁻¹ * (σ' * S.rho rx.val) ≤ 0 := by
      have := mul_nonneg (by linarith only [hεi] : (0 : ℝ) ≤ 8 * εc⁻¹) (neg_nonneg.mpr h3)
      linarith only [this]
    linarith only [dist_nonneg (x := z) (y := (actualSlots S).stageProj 0
      (S.boundaryOriginalMap p.val)), h2, h4]
  have hd : dist ((actualSlots S).stageProj 0 (S.boundaryOriginalMap ry.val))
      ((actualSlots S).stageProj 0 (S.boundaryOriginalMap rx.val)) ≤
      88 * εc⁻¹ * max (σ' * S.rho ry.val) (σ' * S.rho rx.val) := by
    rw [hry, hrx]
    have h3 := dist_triangle_left ((actualSlots S).stageProj 0
      (S.boundaryOriginalMap q.val)) ((actualSlots S).stageProj 0
      (S.boundaryOriginalMap p.val)) z
    have hm1 : σ' * S.rho ry.val ≤ max (σ' * S.rho ry.val) (σ' * S.rho rx.val) := le_max_left _ _
    have hm2 : σ' * S.rho rx.val ≤ max (σ' * S.rho ry.val) (σ' * S.rho rx.val) := le_max_right _ _
    have h5 : 80 * εc⁻¹ * (σ' * S.rho ry.val) ≤
        80 * εc⁻¹ * max (σ' * S.rho ry.val) (σ' * S.rho rx.val) :=
      mul_le_mul_of_nonneg_left hm1 (by linarith only [hεi])
    have h6 : 8 * εc⁻¹ * (σ' * S.rho rx.val) ≤
        8 * εc⁻¹ * max (σ' * S.rho ry.val) (σ' * S.rho rx.val) :=
      mul_le_mul_of_nonneg_left hm2 (by linarith only [hεi])
    linarith only [h1, h2, h3, h5, h6]
  have hLs : 88 * εc⁻¹ * σ' ≤ 1 / 5 := by
    have h7 : εc⁻¹ * σ' ≤ 1 / 10000 := by
      rw [inv_mul_le_iff₀ hε]
      linarith only [hσε]
    linarith only [h7]
  have hm := (S.circle_scale_ratio hΛ hΔ1 hΛΔ hV hβ1 hb hσ.le (by positivity) hLs hrx8 hry8
    hd).1
  have hpr1 := (S.circle_scale_ratio hΛ hΔ1 hΛΔ hV hβ1 hb (σ := 0) (L' := 0) le_rfl le_rfl
    (by norm_num) hp8 hrx8 (by rw [hrx, dist_self]; simp)).1
  have hpr2 := (S.circle_scale_ratio hΛ hΔ1 hΛΔ hV hβ1 hb (σ := 0) (L' := 0) le_rfl le_rfl
    (by norm_num) hry8 hq8 (by rw [hry, dist_self]; simp)).1
  have hρq : 27 / 125 * S.rho p.val ≤ S.rho q.val := by
    linarith only [hm, hpr1, hpr2]
  have hρq20 : 20 * S.zeroRadius k / T < S.rho q.val := by
    have h8 : 20 * S.zeroRadius k / T < 27 / 125 * (200 * S.zeroRadius k / T) := by
      have := div_pos hRk hT0
      rw [mul_div_assoc, mul_div_assoc]
      linarith only [this]
    have h9 : 27 / 125 * (200 * S.zeroRadius k / T) < 27 / 125 * S.rho p.val :=
      mul_lt_mul_of_pos_left hρp (by norm_num)
    linarith only [h8, h9, hρq]
  refine ⟨?_, fun v => ?_⟩
  · rw [S.zeroBlockCLM_stageZero k q]
    exact S.interiorMapOn_zero_eq_zero hT0 he k hρq20
  have hqa := (scale_mem_of_dist_lt (ρ := fun x : W.pieceInterior ⊤ => S.rho x)
    S.family.lipschitz_scale hΛ hra hqd (by nlinarith only [hΛΔ, hΛ, hΔ1])).2
  change S.rho q.val ≤ 5 / 4 * S.rho a.1 at hqa
  have hρa : 80 / 3 * (S.zeroRadius k / T) < S.rho a.1 := by
    have h10 : 200 * S.zeroRadius k / T = 200 * (S.zeroRadius k / T) := by ring
    have h11 : 27 / 125 * (200 * S.zeroRadius k / T) < S.rho q.val :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hρp (by norm_num)) hρq
    linarith only [h11, hqa, h10, div_pos hRk hT0]
  exact BlockSpace.fderiv_eq_zero_of_eq_zero (S.circleModelOf a Ac cc A1 c1 Bτ cτ) _
    (fun w => S.circleModelOf_zero_eq_zero a Ac cc A1 c1 Bτ cτ hΛ hΛΔ hΔ1 hT0 he k hρa w) _ v

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse
