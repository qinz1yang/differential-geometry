module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupplySlots

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

def edgeCountReal : ℝ :=
  modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3
      (4 * (1 + 2 * 2000000 + 1 / 3)) /
    modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3 (1 / 3)

def edgeCount : ℕ := ⌊edgeCountReal⌋₊

def slimCountReal : ℝ :=
  modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
    modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)

def slimCount : ℕ := ⌊slimCountReal⌋₊

def cutoffOneConst : ℝ :=
  10 ^ 4 * ((edgeCount : ℝ) + 1) ^ 2 * cgpProfileBound ^ 4

def cutoffTwoConst : ℝ :=
  10 ^ 4 * ((slimCount : ℝ) + 1) ^ 2 * cgpProfileBound ^ 4

def cutoffKappa : ℝ :=
  min (1 / (1000 * ((edgeCount : ℝ) + 1) * cgpProfileBound ^ 2))
    (1 / (1000 * ((slimCount : ℝ) + 1) * cgpProfileBound ^ 2))

theorem cutoffOneConst_nonneg : 0 ≤ cutoffOneConst := by
  unfold cutoffOneConst
  positivity

theorem cutoffTwoConst_nonneg : 0 ≤ cutoffTwoConst := by
  unfold cutoffTwoConst
  positivity

theorem cutoffKappa_pos : 0 < cutoffKappa := by
  have hP : 0 < cgpProfileBound := lt_of_lt_of_le one_pos cgpProfileBound_spec.1
  unfold cutoffKappa
  exact lt_min (by positivity) (by positivity)

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem rho_comparable_of_dist_lt (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hV : 0 ≤ V)
    (hβ1 : 0 < β 1) (hb : 0 < b) {j q : W.pieceInterior ⊤}
    (hj : ENNReal.ofReal 10 < distanceToBoundary W g j) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 2000000 * Δ) (hΛr : Λ * r ≤ 1 / 4)
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j < r * S.rho j) :
    3 / 4 * S.rho j ≤ S.rho q ∧ S.rho q ≤ 5 / 4 * S.rho j := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hΔ : 0 < Δ := by linarith
  have htr := (S.transport_spec.2.1 j hj).2
  have hK0 := baseConstant_le_augmentedConstant hΔ hV hβ1 hb
  have hrj := S.rho_pos j
  have hqK : q ∈ ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * S.rho j) := by
    rw [mem_ball]
    refine hq.trans_le (mul_le_mul_of_nonneg_right ?_ hrj.le)
    linarith
  have hjK : j ∈ ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * S.rho j) :=
    mem_ball_self (mul_pos (by nlinarith) hrj)
  have hdist : riemannianEDistOf g q.val j.val = edist q j := htr q hqK j hjK
  have hedist : edist q j < ENNReal.ofReal (r * S.rho j) := edist_lt_ofReal.mpr hq
  have hlip := S.scale_spec.2.1 q.val j.val
  have h1 : ENNReal.ofReal |S.rho q.val - S.rho j.val| ≤ ENNReal.ofReal (Λ * (r * S.rho j)) := by
    refine hlip.trans ?_
    rw [hdist, ENNReal.ofReal_mul hΛ]
    exact mul_le_mul_right hedist.le _
  have h2 : |S.rho q.val - S.rho j.val| ≤ Λ * (r * S.rho j) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have h3 : Λ * (r * S.rho j) ≤ 1 / 4 * S.rho j := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hΛr hrj.le
  have h4 := abs_le.mp (h2.trans h3)
  constructor <;> linarith [h4.1, h4.2]

def edgeCutoffW (j : S.EdgeIdx) : W.Carrier → ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  Subtype.val.extend (S.family.edgeB.cutoff j.1) 0

def edgeCoordW (j : S.EdgeIdx) : W.Carrier → ℝ² :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  Subtype.val.extend (fun x => planeAxis (S.family.edgeB.coord j.1 x)) 0

def edgeHeightW : W.Carrier → ℝ :=
  Subtype.val.extend S.edgeHeightRaw 0

def edgeDomW (j : S.EdgeIdx) : Set W.Carrier :=
  letI := inducedMetricSpace S.completion.metric
  Subtype.val '' ball j.1 (100 * Δ * S.rho j.1)

theorem edgeCutoffW_val (j : S.EdgeIdx) (q : W.pieceInterior ⊤) :
    S.edgeCutoffW j q.val =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       S.family.edgeB.cutoff j.1 q) :=
  Subtype.val_injective.extend_apply _ _ q

theorem edgeCoordW_val (j : S.EdgeIdx) (q : W.pieceInterior ⊤) :
    S.edgeCoordW j q.val =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       planeAxis (S.family.edgeB.coord j.1 q)) :=
  Subtype.val_injective.extend_apply _ _ q

theorem edgeHeightW_val (q : W.pieceInterior ⊤) :
    S.edgeHeightW q.val = S.edgeHeightRaw q :=
  Subtype.val_injective.extend_apply _ _ q

theorem edgeCutoffW_of_notMem (j : S.EdgeIdx) {p : W.Carrier}
    (hp : ¬ ∃ q : W.pieceInterior ⊤, q.val = p) : S.edgeCutoffW j p = 0 := by
  unfold edgeCutoffW
  rw [Function.extend_apply' _ _ _ hp]
  rfl

theorem edgeCoordW_of_notMem (j : S.EdgeIdx) {p : W.Carrier}
    (hp : ¬ ∃ q : W.pieceInterior ⊤, q.val = p) : S.edgeCoordW j p = 0 := by
  unfold edgeCoordW
  rw [Function.extend_apply' _ _ _ hp]
  rfl

theorem edgeEta_eq_coord (j : S.EdgeIdx) (q : W.pieceInterior ⊤) :
    S.edgeEta j.1 q =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       S.family.edgeB.coord j.1 q) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  rw [S.family.edgeB.coord_eq_coordOfMem_of_mem hj]
  simp only [edgeEta, hj, ↓reduceDIte]

theorem norm_edgeCoordW_val (j : S.EdgeIdx) (q : W.pieceInterior ⊤) :
    ‖S.edgeCoordW j q.val‖ = |S.edgeEta j.1 q| := by
  rw [S.edgeCoordW_val, norm_planeAxis, S.edgeEta_eq_coord]

theorem edgeBlock_boundaryOriginalMap (j : S.EdgeIdx) (p : W.Carrier) :
    S.edgeVector j (S.boundaryOriginalMap p) =
        (S.rho j.1 * S.edgeCutoffW j p) • S.edgeCoordW j p ∧
      S.edgeMarker j (S.boundaryOriginalMap p) =
        S.rho j.1 * S.edgeCutoffW j p := by
  have hne : (.inr (.inr (.inl j)) : S.IntTag) ≠ S.scaleTag := by
    simp [scaleTag]
  have hslot : S.boundaryOriginalMap p (Sum.inl (.inr (.inr (.inl j)))) =
      Subtype.val.extend (fun x => S.interiorMapOn x (.inr (.inr (.inl j)))) 0 p := by
    change S.intSlotW (.inr (.inr (.inl j))) p = _
    simp only [intSlotW, hne, ↓reduceIte]
  by_cases hp : ∃ q : W.pieceInterior ⊤, q.val = p
  · obtain ⟨q, rfl⟩ := hp
    rw [Subtype.val_injective.extend_apply] at hslot
    rw [S.edgeCutoffW_val, S.edgeCoordW_val]
    simp only [edgeVector, edgeMarker, blockVectorCLM_apply,
      blockMarkerCLM_apply, hslot]
    exact ⟨rfl, rfl⟩
  · rw [Function.extend_apply' _ _ _ hp] at hslot
    rw [S.edgeCutoffW_of_notMem j hp, S.edgeCoordW_of_notMem j hp]
    simp only [edgeVector, edgeMarker, blockVectorCLM_apply,
      blockMarkerCLM_apply, hslot, Pi.zero_apply, mul_zero, zero_smul]
    exact ⟨rfl, rfl⟩

theorem edgeCutoffW_eq_zero (hΔ : 0 < Δ) (j : S.EdgeIdx) (p : W.Carrier)
    (hp : p ∉ S.edgeDomW j) : S.edgeCutoffW j p = 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  by_cases hq : ∃ q : W.pieceInterior ⊤, q.val = p
  · obtain ⟨q, rfl⟩ := hq
    rw [S.edgeCutoffW_val]
    refine S.family.edgeB.cutoff_eq_zero_of_notMem_ball hΔ fun hqb => hp ⟨q, hqb, rfl⟩
  · exact S.edgeCutoffW_of_notMem j hq

theorem edgeCutoffW_mem_Icc (hΔ : 0 < Δ) (j : S.EdgeIdx) (p : W.Carrier) :
    S.edgeCutoffW j p ∈ Icc (0 : ℝ) 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  by_cases hq : ∃ q : W.pieceInterior ⊤, q.val = p
  · obtain ⟨q, rfl⟩ := hq
    rw [S.edgeCutoffW_val]
    exact S.family.edgeB.cutoff_mem_Icc hΔ j.1 q
  · rw [S.edgeCutoffW_of_notMem j hq]
    exact ⟨le_rfl, zero_le_one⟩

theorem edge_count (hΔ : 0 < Δ) (p : W.Carrier) :
    (Finset.univ.filter fun j : S.EdgeIdx => 0 < S.edgeCutoffW j p).card ≤
      edgeCount := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  by_cases hq : ∃ q : W.pieceInterior ⊤, q.val = p
  swap
  · have h0 : (Finset.univ.filter fun j : S.EdgeIdx => 0 < S.edgeCutoffW j p) =
        ∅ := by
      refine Finset.filter_false_of_mem fun j _ => ?_
      rw [S.edgeCutoffW_of_notMem j hq]
      exact lt_irrefl 0
    rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨q, rfl⟩ := hq
  have hM := S.family.edgeB.multiplicity q
  set A : Set (W.pieceInterior ⊤) := S.family.edgeB.centres ∩
    {j | q ∈ ball j (2000000 * (Δ * S.rho j))} with hA
  let F := Finset.univ.filter fun j : S.EdgeIdx => 0 < S.edgeCutoffW j q.val
  have hsub : ((F.map ⟨fun j : S.EdgeIdx => j.1, Subtype.val_injective⟩ :
      Finset (W.pieceInterior ⊤)) : Set (W.pieceInterior ⊤)) ⊆ A := by
    intro x hx
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.mem_coe] at hx
    obtain ⟨j, hjF, rfl⟩ := hx
    have hpos : 0 < S.edgeCutoffW j q.val := (Finset.mem_filter.mp hjF).2
    rw [S.edgeCutoffW_val] at hpos
    obtain ⟨hj, hball, -, -⟩ := S.family.edgeB.mem_of_cutoff_ne_zero hΔ hpos.ne'
    refine ⟨hj, ?_⟩
    have hrj := S.rho_pos j.1
    have hh := (inv_mul_lt_iff₀ hrj).mp hball
    change dist q j.1 < 2000000 * (Δ * S.rho j.1)
    nlinarith
  have hfin : A.Finite := S.family.edgeB.finite_centres.subset Set.inter_subset_left
  have hcard : (F.card : ℝ) ≤ A.ncard := by
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, Finset.card_map] at this
    exact_mod_cast this
  exact Nat.le_floor (hcard.trans hM)

theorem edge_scale_comparable (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (j : S.EdgeIdx) (p : W.Carrier) (hpos : 0 < S.edgeCutoffW j p) :
    3 / 4 * S.rho j.1 ≤ S.rho p ∧ S.rho p ≤ 5 / 4 * S.rho j.1 ∧
      ‖S.edgeCoordW j p‖ ≤ 9 * Δ := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hΔ : 0 < Δ := by linarith
  by_cases hq : ∃ q : W.pieceInterior ⊤, q.val = p
  swap
  · rw [S.edgeCutoffW_of_notMem j hq] at hpos
    exact absurd hpos (lt_irrefl 0)
  obtain ⟨q, rfl⟩ := hq
  rw [S.edgeCutoffW_val] at hpos
  obtain ⟨hj, hball, hη, -⟩ := S.family.edgeB.mem_of_cutoff_ne_zero hΔ hpos.ne'
  have hrj := S.rho_pos j.1
  have hd : dist q j.1 < 100 * Δ * S.rho j.1 := by
    have hh := (inv_mul_lt_iff₀ hrj).mp hball
    linarith
  have hj10 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
    lt_trans (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by norm_num, by norm_num⟩)
      (S.family.edgeB.centres_subset hj)
  have hΛr : Λ * (100 * Δ) ≤ 1 / 4 := by nlinarith
  obtain ⟨h1, h2⟩ := S.rho_comparable_of_dist_lt hΛ hΔ1 hV hβ1 hb hj10
    (by positivity) (by nlinarith) hΛr hd
  refine ⟨h1, h2, ?_⟩
  rw [S.edgeCoordW_val, norm_planeAxis]
  exact hη.le

theorem heightBlock_boundaryOriginalMap (q : W.pieceInterior ⊤) :
    ‖S.heightVector (S.boundaryOriginalMap q.val)‖ =
        S.rho q.val * S.edgeHeightW q.val *
          (cgpEdgeH (S.edgeHeightW q.val / Δ) * cfsRamp edgeTransition (1 / 2) 1
            (∑ i : S.EdgeIdx, S.edgeCutoffW i q.val)) ∧
      S.heightMarker (S.boundaryOriginalMap q.val) =
        S.rho q.val * (cgpEdgeH (S.edgeHeightW q.val / Δ) *
          cfsRamp edgeTransition (1 / 2) 1
            (∑ i : S.EdgeIdx, S.edgeCutoffW i q.val)) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hE := S.boundaryOriginalMap_edgePrime_formula q
  have hsum : (∑ i : S.EdgeIdx, S.edgeCutoffW i q.val) =
      S.family.edgeBSum q := by
    simp only [S.edgeCutoffW_val]
    rfl
  have hz : S.family.edgeBMarker q = cgpEdgeH (S.edgeHeightW q.val / Δ) *
      cfsRamp edgeTransition (1 / 2) 1
        (∑ i : S.EdgeIdx, S.edgeCutoffW i q.val) := by
    rw [hsum, S.edgeHeightW_val]
    rfl
  have ht : S.family.edgeBHeight q = S.edgeHeightW q.val := by
    rw [S.edgeHeightW_val]
    rfl
  have hz0 : 0 ≤ S.family.edgeBMarker q := (S.family.edgeBMarker_mem_Icc q).1
  have ht0 : 0 ≤ S.edgeHeightW q.val := by
    rw [S.edgeHeightW_val, edgeHeightRaw_apply]
    exact div_nonneg (S.family.edgeB.smoothing_nonneg q) (S.rho_pos _).le
  have hrq := S.rho_pos q.val
  simp only [heightVector, heightMarker, blockVectorCLM_apply,
    blockMarkerCLM_apply, hE]
  rw [← hz]
  refine ⟨?_, rfl⟩
  change ‖(S.rho q.val * S.family.edgeBMarker q) •
    planeAxis (S.family.edgeBHeight q)‖ = _
  rw [norm_smul, norm_planeAxis, ht, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrq.le hz0),
    abs_of_nonneg ht0]
  ring

theorem edgeCutoffW_identity (hΔ : 0 < Δ) (j : S.EdgeIdx) (p : W.Carrier)
    (hp : p ∈ S.edgeDomW j) (hη : ‖S.edgeCoordW j p‖ < 8 * Δ) :
    S.edgeCutoffW j p =
      1 - cfsRamp edgeTransition 8 9 (S.edgeHeightW p / Δ) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨q, hq, rfl⟩ := hp
  rw [S.edgeCoordW_val, norm_planeAxis] at hη
  rw [S.edgeCutoffW_val, S.edgeHeightW_val]
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  rw [S.family.edgeB.cutoff_eq_formula hj hq, edgeCoordinateProfile_eq_one_sub_cfsRamp_abs,
    edgeHeightProfile_eq_one_sub_cfsRamp]
  have h0 : cfsRamp edgeTransition 8 9 |S.family.edgeB.coord j.1 q / Δ| = 0 := by
    refine cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy) (by norm_num) ?_
    rw [abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
    linarith
  rw [h0, sub_zero, one_mul]
  rfl

end BoundarySupplyCore

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem cutoffOne_binding (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (f : W.Carrier → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (hpert : ∀ p, ‖f p - S.boundaryOriginalMap p‖ ≤ 4 * cutoffKappa / 5 * S.rho p)
    (hZM : ∀ (j : S.EdgeIdx) (p : W.Carrier), S.edgeCutoffW j p = 0 →
      |S.edgeMarker j (f p)| ≤ S.rho j.1 / 32)
    {bcut : ℝ} (hbcut : cutoffOneConst ≤ bcut) :
    letI := inducedMetricSpace S.completion.metric
    ContDiffOn ℝ ∞ ((actualSlots S).cutoff 1) {z | 0 < S.scaleMarker z} ∧
      (∀ z, (actualSlots S).cutoff 1 z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : W.pieceInterior ⊤, (∃ j ∈ S.stageCentres 1, dist p j < 100 * Δ * S.rho j ∧
          |S.edgeEta j p| < 6 * Δ ∧ S.edgeHeightRaw p < 6 * Δ) →
        (actualSlots S).cutoff 1 (f p.val) = 1) ∧
      (∀ p : W.Carrier, f p ∈ tsupport ((actualSlots S).cutoff 1) →
        ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres 1,
          dist q j < 100 * Δ * S.rho j ∧ |S.edgeEta j q| < 7 * Δ ∧
            S.edgeHeightRaw q < 7 * Δ) ∧
      ∀ p : W.Carrier, ∀ t ∈ Icc (0 : ℝ) 1,
        0 < S.scaleMarker ((1 - t) • S.boundaryOriginalMap p + t • f p) ∧
        ‖fderiv ℝ ((actualSlots S).cutoff 1)
          ((1 - t) • S.boundaryOriginalMap p + t • f p)‖ ≤ bcut / S.rho p := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hΔ : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ1
  have hψ : (actualSlots S).cutoff 1 = S.cutoffOne :=
    (actualSlots_cutoff S).2.1
  have hpert' : ∀ p, ‖f p - S.boundaryOriginalMap p‖ ≤
      4 * (1 / (1000 * ((edgeCount : ℝ) + 1) * cgpProfileBound ^ 2)) / 5 * S.rho p := by
    intro p
    refine (hpert p).trans (mul_le_mul_of_nonneg_right ?_ (S.rho_pos p).le)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) (by norm_num)
  have hu : ∀ j : S.EdgeIdx, ‖S.edgeVector j‖ ≤ 1 := by
    intro j
    exact norm_blockVectorCLM_le _
  have hv : ∀ j : S.EdgeIdx, ‖S.edgeMarker j‖ ≤ 1 := by
    intro j
    exact norm_blockMarkerCLM_le _
  have hs : ‖S.scaleMarker‖ ≤ 1 := norm_blockMarkerCLM_le _
  have hx₁ : ‖S.heightVector‖ ≤ 1 := norm_blockVectorCLM_le _
  have hx₂ : ‖S.heightMarker‖ ≤ 1 := norm_blockMarkerCLM_le _
  obtain ⟨h1, h2, h3, h4, h5⟩ := bufferedEdgeCutoff_row (fun j : S.EdgeIdx => S.rho j.1)
    S.edgeVector S.edgeMarker S.scaleMarker S.heightVector
    S.heightMarker edgeTransition_contDiff
    (fun _ ht => edgeTransition_eq_zero ht) (fun _ ht => edgeTransition_eq_one ht)
    edgeTransition_mem_Icc edgeTransition_monotone cgpProfileBound_spec.1
    abs_deriv_edgeTransition_le_cgpProfileBound edgeCount hu hv hs hx₁ hx₂
    hΔ1 (fun _ => S.rho_pos _) S.rho S.rho_pos
    S.edgeDomW S.edgeCoordW S.edgeCutoffW
    (S.edgeCutoffW_mem_Icc hΔ) S.boundaryOriginalMap f
    (S.edgeCutoffW_eq_zero hΔ) S.edgeBlock_boundaryOriginalMap
    (S.edge_count hΔ)
    (fun j p hp => S.edge_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb j p hp) hpert' hZM
    S.edgeHeightW cgpEdgeH cgpEdgeH_mem_Icc (fun _ hs => cgpEdgeH_eq_of_le hs)
    S.scaleMarker_boundaryOriginalMap
    (fun p hp => by
      obtain ⟨i, q, -, rfl⟩ := hp
      exact S.heightBlock_boundaryOriginalMap q)
    (fun j p hp hη => S.edgeCutoffW_identity hΔ j p hp hη)
  rw [hψ]
  refine ⟨h1, h2, fun p hp => h3 p.val ?_, fun p hp => ?_, fun p t ht => ?_⟩
  · obtain ⟨j, hj, hd, hη, ht⟩ := hp
    have hj' : j ∈ S.family.edgeB.centres := hj
    let jj : S.EdgeIdx := ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩
    refine ⟨jj, ⟨p, hd, rfl⟩, ?_, ?_⟩
    · rw [S.norm_edgeCoordW_val jj p]
      exact hη
    · rw [S.edgeHeightW_val]
      exact ht
  · obtain ⟨jj, ⟨q, hq, rfl⟩, hη, ht⟩ := h4 p hp
    refine ⟨q, rfl, jj.1, (Set.Finite.mem_toFinset _).mp jj.2, hq, ?_, ?_⟩
    · rw [← S.norm_edgeCoordW_val jj q]
      exact hη
    · rw [← S.edgeHeightW_val]
      exact ht
  · obtain ⟨ha, hd⟩ := h5 p t ht
    refine ⟨ha, hd.trans (div_le_div_of_nonneg_right ?_ (S.rho_pos p).le)⟩
    exact hbcut

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse
