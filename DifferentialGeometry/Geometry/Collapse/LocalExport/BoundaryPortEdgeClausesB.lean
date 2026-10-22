import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeModelFacts
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeTableA
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimClausesB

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

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

private theorem edgeClause_seven_le_eight {d x : ℝ} (hd : 0 < d) (hx : x ≤ 7 * d) :
    x ≤ 8 * d := by
  linarith only [hd, hx]

private theorem edgeClause_lambda_bounds {d l : ℝ}
    (h : 1000000 * d * l < 1 / 100000) :
    l * (100 * d) ≤ 1 / 200 ∧ l * (20 * d) ≤ 1 / 4 := by
  constructor <;> linarith only [h]

private theorem edgeClause_small_radius {rq ra : ℝ} (ha : 0 < ra)
    (hq : rq ≤ 5 * ra / 4) : rq / 5 ≤ 99 / 100 * ra := by
  linarith only [ha, hq]

private theorem edgeClause_radius_chain {rp rx ry rq : ℝ}
    (hm : 3 / 5 * rx ≤ ry) (hp : 3 / 5 * rp ≤ rx) (hq : 3 / 5 * ry ≤ rq) :
    27 / 125 * rp ≤ rq := by
  linarith only [hm, hp, hq]

private theorem edgeClause_zero_radius {r rp rq : ℝ} (hr : 0 < r)
    (hp : 200 * r < rp) (hq : 27 / 125 * rp ≤ rq) : 20 * r < rq := by
  linarith only [hr, hp, hq]

private theorem edgeClause_zero_reference {r rp rq ra : ℝ} (hr : 0 < r)
    (hp : 200 * r < rp) (hq : 27 / 125 * rp ≤ rq) (ha : rq ≤ 5 / 4 * ra) :
    80 / 3 * r < ra := by
  linarith only [hr, hp, hq, ha]

private theorem edgeClause_zero_meeting_absurd {rz ra r : ℝ}
    (hz : rz ≤ 20 * r) (ha : 3 / 4 * ra ≤ rz) (hr : 80 / 3 * r < ra) : False := by
  linarith only [hz, ha, hr]

private theorem edgeClause_window_bounds {ec sig rx ry dy dx d : ℝ}
    (hec : 0 < ec) (hrx : 0 < rx) (hdy : dy ≤ 80 * ec⁻¹ * (sig * ry))
    (hdx : dx < 8 * ec⁻¹ * (sig * rx)) (hdx0 : 0 ≤ dx) (htri : d ≤ dy + dx) :
    0 < sig ∧ d ≤ 88 * ec⁻¹ * max (sig * ry) (sig * rx) := by
  have heci : 0 < ec⁻¹ := inv_pos.mpr hec
  constructor
  · by_contra hneg
    have hprod : sig * rx ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hrx.le
    have hrad : 8 * ec⁻¹ * (sig * rx) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) heci.le) hprod
    linarith only [hdx, hdx0, hrad]
  · have hy : 80 * ec⁻¹ * (sig * ry) ≤
        80 * ec⁻¹ * max (sig * ry) (sig * rx) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (by norm_num) heci.le)
    have hx : 8 * ec⁻¹ * (sig * rx) ≤
        8 * ec⁻¹ * max (sig * ry) (sig * rx) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg (by norm_num) heci.le)
    linarith only [hdy, hdx, htri, hy, hx]

private theorem edgeClause_window_scale {ec sig : ℝ} (hec : 0 < ec)
    (hsig : sig ≤ ec / 10000) : 88 * ec⁻¹ * sig ≤ 1 / 5 := by
  have h : ec⁻¹ * sig ≤ 1 / 10000 := by
    rw [inv_mul_le_iff₀ hec]
    linarith only [hsig]
  linarith only [h]

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem markerCLM_edge_BPE (j : S.EdgeIdx_BAUGD) :
    S.markerCLM_BAUGC (.inr (.inr j)) = S.edgeMarker_BAUGD j :=
  rfl

theorem markerTag_edge_BPE (j : S.EdgeIdx_BAUGD) :
    S.markerTag_BAUGC (.inr (.inr j)) = .inr (.inr (.inl j)) :=
  rfl

theorem edge_small_block_BPE (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (a : S.EdgeIdx_BAUGD) (sgn c : S.IntTag_BAUGA → ℝ) (m : S.MarkerIdx_BAUGC)
    (hm : S.rho (S.markerCentre_BAUGC m) ≤ 99 / 100 * S.rho a.1) (u : ℝ) :
    S.edgeModelOf_BPE a sgn c u (S.markerTag_BAUGC m) = 0 := by
  rcases m with j | j | j
  · exact S.edgeModelOf_circle_BPE a sgn c j u
  · exact S.edgeModelOf_slim_eq_zero_of_small_BPE a sgn c hΔ hΛ hΛΔ j hm u
  · exact S.edgeModelOf_edge_eq_zero_of_small_BPE a sgn c hΔ hΛ hΛΔ j hm u

theorem edge_pp_point_BPE (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (a : S.EdgeIdx_BAUGD) (sgn c : S.IntTag_BAUGA → ℝ)
    {p₀ q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist p₀ a.1 < 100 * Δ * S.rho a.1)
    (hη : |S.edgeEta_BIF a.1 p₀| ≤ 8 * Δ) (ht : S.edgeHeightRaw p₀ ≤ 8 * Δ)
    (hq : (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap q.val) =
      (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap p₀.val))
    (m : S.MarkerIdx_BAUGC) (hm : S.rho (S.markerCentre_BAUGC m) < S.rho q / 5) (u v : ℝ) :
    ((fderiv ℝ (S.edgeModelOf_BPE a sgn c) u v) (S.markerTag_BAUGC m)).snd = 0 := by
  have hΔ : 0 < Δ := zero_lt_one.trans_le hΔ1
  have hra := S.rho_pos a.1
  have hcp := S.edge_cutoff_eq_one_BPE hΔ a hd hη ht
  have hpos : 0 < S.edgeMarker_BAUGD a
      ((actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap q.val)) := by
    rw [hq, S.edgeMarker_stageOne_BPE a p₀, hcp, mul_one]
    exact hra
  have hqa := (S.edge_marker_scale_BPE hΛ hΔ1 hΛΔ hV hβ1 hb a q hpos).2
  have hsmall : S.rho (S.markerCentre_BAUGC m) ≤ 99 / 100 * S.rho a.1 := by
    have h1 : S.rho q.val / 5 ≤ 99 / 100 * S.rho a.1 := edgeClause_small_radius hra hqa
    exact (hm.trans_le h1).le
  have h0 := S.edge_small_block_BPE hΔ hΛ hΛΔ a sgn c m hsmall
  rw [fderiv_block_eq_zero_of_block_zero_BPS (S.edgeModelOf_BPE a sgn c) _ h0 u v]
  rfl

theorem edge_full_marker_point_BPE (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) {eg : ℝ}
    (heg0 : 0 ≤ eg) (heg : eg < 1 / 100) {εc σ' : ℝ} (hε : 0 < εc) (hσ : 0 ≤ σ')
    (hσε : σ' ≤ εc / 10000) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    ∀ (i : S.EdgeIdx_BAUGD) {p : W.pieceInterior ⊤}, dist p i.1 < 100 * Δ * S.rho i.1 →
      |S.edgeEta_BIF i.1 p| ≤ 7 * Δ → S.edgeHeightRaw p ≤ 7 * Δ →
      ∀ (a : S.EdgeIdx_BAUGD) (sgn c : S.IntTag_BAUGA → ℝ),
      ∀ {q ry rx : W.pieceInterior ⊤}
        {y : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)},
      dist q a.1 < 100 * Δ * S.rho a.1 → |S.edgeEta_BIF a.1 q| ≤ 7 * Δ →
      S.edgeHeightRaw q ≤ 7 * Δ →
      (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap q.val) = y →
      (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap ry.val) = y →
      (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap rx.val) =
        (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap p.val) →
      (closedBall y (80 * εc⁻¹ * (σ' * S.rho ry)) ∩
        ball ((actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap p.val))
          (8 * εc⁻¹ * (σ' * S.rho rx))).Nonempty →
      ‖(S.rho a.1)⁻¹ • blockRestrict (S.stageTagsV2_BAUGD 1) (S.interiorMapOn_BAUGA q) -
          S.edgeModelOf_BPE a sgn c (S.edgeEta_BIF a.1 q)‖ < eg →
      S.markerCLM_BAUGC (.inr (.inr i)) y = S.rho i.1 ∧
        ∀ v : ℝ, ((fderiv ℝ (S.edgeModelOf_BPE a sgn c) (S.edgeEta_BIF a.1 q) v)
          (S.markerTag_BAUGC (.inr (.inr i)))).snd = 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  intro i p hpd hpη hpt a sgn c q ry rx y hqd hqη hqt hqy hry hrx hmeet hTG
  subst hqy
  have hΔ : 0 < Δ := zero_lt_one.trans_le hΔ1
  have hri := S.rho_pos i.1
  have hra := S.rho_pos a.1
  have hcp := S.edge_cutoff_eq_one_BPE hΔ i hpd (edgeClause_seven_le_eight hΔ hpη)
    (edgeClause_seven_le_eight hΔ hpt)
  have hp8 := S.stageProj_mem_stageCloudEnlarged_one_BPE i hpd (edgeClause_seven_le_eight hΔ hpη)
    (edgeClause_seven_le_eight hΔ hpt)
  have hq8 := S.stageProj_mem_stageCloudEnlarged_one_BPE a hqd (edgeClause_seven_le_eight hΔ hqη)
    (edgeClause_seven_le_eight hΔ hqt)
  have hFD : dist ((actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap q.val))
      ((actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap p.val)) < S.rho i.1 / 50 := by
    have h : dist ((actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap ry.val))
        ((actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap rx.val)) < S.rho i.1 / 50 :=
      contributor_dist_lt_fiftieth_of_full_marker
        (P := {z : W.pieceInterior ⊤ // (actualSlotsV2_BAUGD S).stageProj 1
          (S.boundaryOriginalMap z.val) ∈ (actualSlotsV2_BAUGD S).stageCloudEnlarged 1})
        (fun z => (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap z.1.val))
        (fun z => S.rho z.1.val) (fun j : S.EdgeIdx_BAUGD => S.edgeMarker_BAUGD j)
        (fun j : S.EdgeIdx_BAUGD => S.rho j.1) (fun j => S.rho_pos j.1)
        (fun j => S.lipschitzWith_edgeMarker_BPE j) (fun z => S.edge_full_marker_BPE hΔ z.2)
        (fun j z h => S.edge_marker_scale_BPE hΛ hΔ1 hΛΔ hV hβ1 hb j z.1 h) hε hσ hσε
        ⟨rx, by rw [hrx]; exact hp8⟩ ⟨ry, by rw [hry]; exact hq8⟩ i
        (by
          change S.edgeMarker_BAUGD i ((actualSlotsV2_BAUGD S).stageProj 1
            (S.boundaryOriginalMap rx.val)) = S.rho i.1
          rw [hrx, S.edgeMarker_stageOne_BPE i p, hcp, mul_one])
        (by
          change (closedBall ((actualSlotsV2_BAUGD S).stageProj 1
              (S.boundaryOriginalMap ry.val)) (80 * εc⁻¹ * (σ' * S.rho ry.val)) ∩
            ball ((actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap rx.val))
              (8 * εc⁻¹ * (σ' * S.rho rx.val))).Nonempty
          rw [hry, hrx]
          exact hmeet)
    rw [hry, hrx] at h
    exact h
  have hxb : (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap p.val)
      (Sum.inl (.inr (.inr (.inl i)))) =
      WithLp.toLp 2 ((S.rho i.1 * 1) • planeAxis (S.edgeEta_BIF i.1 p), S.rho i.1 * 1) := by
    rw [S.edgeBlock_stageOne_BPE i p, hcp]
  have hblk := dist_block_lt_of_eq_BPS (S.edgeBlock_stageOne_BPE i q) hxb hFD
  have hfv := fv_of_block_dist_GAF hri hΔ1 (by rw [norm_planeAxis]; exact hpη) hblk
  have hζ := hfv.1
  have hv := hfv.2
  rw [norm_planeAxis] at hv
  have hcq0 : S.family.edgeB.cutoff_BAUGA i.1 q ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hqi := S.edge_dist_lt_of_cutoff_ne_zero_BPE hΔ i hcq0
  have hcq := S.edge_cutoff_eq_one_BPE hΔ i hqi (by linarith only [hv, hΔ])
    (edgeClause_seven_le_eight hΔ hqt)
  refine ⟨?_, fun v => ?_⟩
  · rw [S.markerCLM_edge_BPE i, S.edgeMarker_stageOne_BPE i q, hcq, mul_one]
  have hC : Λ * (100 * Δ) ≤ 1 / 200 := (edgeClause_lambda_bounds hΛΔ).1
  have hratio := ratio_ge_of_common_point_PLN (ρ := fun x : W.pieceInterior ⊤ => S.rho x)
    S.family.lipschitz_scale hΛ hra hri hqd hqi hC hC
  have hs : 99 / 100 ≤ S.rho i.1 / S.rho a.1 := by rw [le_div_iff₀ hra]; exact hratio
  rw [S.markerTag_edge_BPE i]
  by_cases hia : i = a
  · subst hia
    have hc : ∀ w, (S.edgeModelOf_BPE i sgn c w (.inr (.inr (.inl i)))).snd = 1 := fun w => by
      rw [S.edgeModelOf_own_BPE]
      rfl
    exact snd_fderiv_eq_zero_of_const_BPS (S.edgeModelOf_BPE i sgn c) _ 1 hc _ v
  · have hne : i.1 ≠ a.1 := fun h => hia (Subtype.ext h)
    by_cases hS : i.1 ∈ egpEdgeList_BAUGP S.family.toLocalPacketsOnB a.1
    · exact marker_fderiv_of_close_edge_BPE
        ((S.contDiff_edgeModelOf_BPE a sgn c).differentiable (by simp)) (.inr (.inr (.inl i)))
        hra hri heg0 heg hs (by linarith only [hv]) hΔ1 hTG
        (S.interiorMapOn_edge_block_BPE i hcq)
        (fun w => S.edgeModelOf_edge_listed_BPE a sgn c i hne hS w) v
    · have hc : ∀ w, (S.edgeModelOf_BPE a sgn c w (.inr (.inr (.inl i)))).snd = 0 := fun w => by
        rw [S.edgeModelOf_edge_unlisted_BPE a sgn c i hne hS w]
        rfl
      exact snd_fderiv_eq_zero_of_const_BPS (S.edgeModelOf_BPE a sgn c) _ 0 hc _ v

theorem stageOne_inl_of_mem_BPE (q : W.pieceInterior ⊤) {t : S.IntTag_BAUGA}
    (ht : t ∈ S.stageTagsV2_BAUGD 1) :
    (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap q.val) (Sum.inl t) =
      S.interiorMapOn_BAUGA q t := by
  simp only [BoundaryInteriorSlots_BIF.stageProj, BoundaryInteriorSlots_BIF.stageTagsAug,
    blockRestrict_apply, Finset.inl_mem_disjSum, actualSlotsV2_stageTags_BAUGD, ht, ite_true]
  exact S.boundaryOriginalMap_inl_BPS q t

theorem zeroBlockCLM_stageOne_BPE (k : S.ZeroIdx_BAUGC) (q : W.pieceInterior ⊤) :
    S.zeroBlockCLM_BAUGC k ((actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap q.val)) =
      S.interiorMapOn_BAUGA q (S.zeroTag_BAUGC k) := by
  rw [BoundarySupplyCore.zeroBlockCLM_BAUGC, blockProjCLM_apply_PLN]
  exact S.stageOne_inl_of_mem_BPE q (BoundarySupplyCore.mem_stageTagsV2_one_BAUGD.mpr rfl)

theorem not_zeroMeets_edge_BPE (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hT : 0 < T) (he : e < 1 / 40) (a : S.EdgeIdx_BAUGD) (k : S.ZeroIdx_BAUGC)
    (hρa : 80 / 3 * (S.zeroRadius_BAUGC k / T) < S.rho a.1) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    k.1 ∉ zeroMeetingList_BPE S.family.zero a.1 (20 * Δ) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  rintro ⟨hk, z, hz, hza⟩
  have h1 := zero_cutoff_ratio_BPS S.family.toLocalPacketsOnBFR.toLocalPacketsOnBF hT he hk hz
  have hk4 : Λ * (20 * Δ) ≤ 1 / 4 := (edgeClause_lambda_bounds hΛΔ).2
  have h2 := (scale_mem_of_dist_lt_KC (ρ := fun x : W.pieceInterior ⊤ => S.rho x)
    S.family.lipschitz_scale hΛ (S.rho_pos a.1) (mem_ball.mp hza) hk4).1
  have h3 : 20 * (S.family.zero.zero k.1 hk).radius / T =
      20 * (S.zeroRadius_BAUGC k / T) := by
    change 20 * (S.family.zero.zero k.1 hk).radius / T =
      20 * ((S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / T)
    exact mul_div_assoc _ _ _
  change S.rho z.val ≤ 20 * (S.family.zero.zero k.1 hk).radius / T at h1
  change 3 / 4 * S.rho a.1 ≤ S.rho z.val at h2
  rw [h3] at h1
  exact edgeClause_zero_meeting_absurd h1 h2 hρa

theorem edge_zero_block_point_BPE (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (hT : 1600 * (1000000 * Δ) ≤ T) (he : e < 1 / 40) {εc σ' : ℝ} (hε : 0 < εc)
    (hσε : σ' ≤ εc / 10000) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ∀ (k : S.ZeroIdx_BAUGC) {p : W.pieceInterior ⊤},
      (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap p.val) ∈
        (actualSlotsV2_BAUGD S).stageCloud 1 →
      200 * S.zeroRadius_BAUGC k / T < S.rho p →
      ∀ (a : S.EdgeIdx_BAUGD) (sgn c : S.IntTag_BAUGA → ℝ),
      ∀ {q ry rx : W.pieceInterior ⊤}
        {y : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)},
      dist q a.1 < 100 * Δ * S.rho a.1 → |S.edgeEta_BIF a.1 q| ≤ 7 * Δ →
      S.edgeHeightRaw q ≤ 7 * Δ →
      (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap q.val) = y →
      (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap ry.val) = y →
      (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap rx.val) =
        (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap p.val) →
      (closedBall y (80 * εc⁻¹ * (σ' * S.rho ry)) ∩
        ball ((actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap p.val))
          (8 * εc⁻¹ * (σ' * S.rho rx))).Nonempty →
      S.zeroBlockCLM_BAUGC k y = 0 ∧
        ∀ v : ℝ, (fderiv ℝ (S.edgeModelOf_BPE a sgn c) (S.edgeEta_BIF a.1 q) v)
          (S.zeroTag_BAUGC k) = 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  intro k p hp hρp a sgn c q ry rx y hqd hqη hqt hqy hry hrx hmeet
  subst hqy
  have hΔ : 0 < Δ := zero_lt_one.trans_le hΔ1
  have hT0 : 0 < T := by linarith only [hT, hΔ]
  have hR := (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have hRk : 0 < S.zeroRadius_BAUGC k := hR
  have hra := S.rho_pos a.1
  have hp8 : (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap p.val) ∈
      (actualSlotsV2_BAUGD S).stageCloudEnlarged 1 :=
    actualSlotsV2_stageCloud_subset_BAUGD S hΔ.le 1 hp
  have hq8 := S.stageProj_mem_stageCloudEnlarged_one_BPE a hqd (edgeClause_seven_le_eight hΔ hqη)
    (edgeClause_seven_le_eight hΔ hqt)
  have hrx8 : (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap rx.val) ∈
      (actualSlotsV2_BAUGD S).stageCloudEnlarged 1 := by rw [hrx]; exact hp8
  have hry8 : (actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap ry.val) ∈
      (actualSlotsV2_BAUGD S).stageCloudEnlarged 1 := by rw [hry]; exact hq8
  obtain ⟨z, hz1, hz2⟩ := hmeet
  have hrxp := S.rho_pos rx.val
  have h1 := mem_closedBall.mp hz1
  have h2 := mem_ball.mp hz2
  have hwindow := edgeClause_window_bounds hε hrxp h1 h2
    (dist_nonneg (x := z) (y := (actualSlotsV2_BAUGD S).stageProj 1
      (S.boundaryOriginalMap p.val)))
    (dist_triangle_left ((actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap q.val))
      ((actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap p.val)) z)
  have hσ : 0 < σ' := hwindow.1
  have hd : dist ((actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap ry.val))
      ((actualSlotsV2_BAUGD S).stageProj 1 (S.boundaryOriginalMap rx.val)) ≤
      88 * εc⁻¹ * max (σ' * S.rho ry.val) (σ' * S.rho rx.val) := by
    rw [hry, hrx]
    exact hwindow.2
  have hLs : 88 * εc⁻¹ * σ' ≤ 1 / 5 := edgeClause_window_scale hε hσε
  have hm := (S.edge_scale_ratio_BPE hΛ hΔ1 hΛΔ hV hβ1 hb hσ.le (by positivity) hLs hrx8 hry8
    hd).1
  have hpr1 := (S.edge_scale_ratio_BPE hΛ hΔ1 hΛΔ hV hβ1 hb (σ := 0) (L' := 0) le_rfl le_rfl
    (by norm_num) hp8 hrx8 (by rw [hrx, dist_self]; simp)).1
  have hpr2 := (S.edge_scale_ratio_BPE hΛ hΔ1 hΛΔ hV hβ1 hb (σ := 0) (L' := 0) le_rfl le_rfl
    (by norm_num) hry8 hq8 (by rw [hry, dist_self]; simp)).1
  have hρq : 27 / 125 * S.rho p.val ≤ S.rho q.val := edgeClause_radius_chain hm hpr1 hpr2
  have hρq20 : 20 * S.zeroRadius_BAUGC k / T < S.rho q.val := by
    rw [mul_div_assoc]
    exact edgeClause_zero_radius (div_pos hRk hT0) (by rwa [mul_div_assoc] at hρp) hρq
  refine ⟨?_, fun v => ?_⟩
  · rw [S.zeroBlockCLM_stageOne_BPE k q]
    exact S.interiorMapOn_zero_eq_zero_BPS hT0 he k hρq20
  have hqa := (scale_mem_of_dist_lt_KC (ρ := fun x : W.pieceInterior ⊤ => S.rho x)
    S.family.lipschitz_scale hΛ hra hqd ((edgeClause_lambda_bounds hΛΔ).1.trans
      (by norm_num))).2
  change S.rho q.val ≤ 5 / 4 * S.rho a.1 at hqa
  have hρa : 80 / 3 * (S.zeroRadius_BAUGC k / T) < S.rho a.1 := by
    exact edgeClause_zero_reference (div_pos hRk hT0) (by rwa [mul_div_assoc] at hρp) hρq hqa
  have habs := S.not_zeroMeets_edge_BPE hΛ hΛΔ hT0 he a k hρa
  refine fderiv_block_eq_zero_of_block_zero_BPS (S.edgeModelOf_BPE a sgn c) _ (fun w => ?_) _ v
  exact S.edgeModelOf_zero_eq_zero_BPE a sgn c k habs w

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse
