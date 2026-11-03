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

def circleCountReal : ℝ :=
  modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
    modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)

def circleCount : ℕ := ⌊circleCountReal⌋₊

def cutoffZeroConst : ℝ :=
  10 ^ 4 * ((circleCount : ℝ) + 1) ^ 2 * cgpProfileBound ^ 4

theorem cutoffZeroConst_nonneg : 0 ≤ cutoffZeroConst := by
  unfold cutoffZeroConst
  positivity

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def circleCutoffW (j : S.CircleIdx) : W.Carrier → ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  Subtype.val.extend (S.family.circle.cutoff j.1) 0

def circleCoordW (j : S.CircleIdx) : W.Carrier → ℝ² :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  Subtype.val.extend (S.family.circle.coord j.1) 0

def circleDomW (j : S.CircleIdx) : Set W.Carrier :=
  letI := inducedMetricSpace S.completion.metric
  Subtype.val '' ball j.1 (200 * S.rho j.1)

theorem circleCutoffW_val (j : S.CircleIdx) (q : W.pieceInterior ⊤) :
    S.circleCutoffW j q.val =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       S.family.circle.cutoff j.1 q) :=
  Subtype.val_injective.extend_apply _ _ q

theorem circleCoordW_val (j : S.CircleIdx) (q : W.pieceInterior ⊤) :
    S.circleCoordW j q.val =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       S.family.circle.coord j.1 q) :=
  Subtype.val_injective.extend_apply _ _ q

theorem circleCutoffW_of_notMem (j : S.CircleIdx) {p : W.Carrier}
    (hp : ¬ ∃ q : W.pieceInterior ⊤, q.val = p) : S.circleCutoffW j p = 0 := by
  unfold circleCutoffW
  rw [Function.extend_apply' _ _ _ hp]
  rfl

theorem circleCoordW_of_notMem (j : S.CircleIdx) {p : W.Carrier}
    (hp : ¬ ∃ q : W.pieceInterior ⊤, q.val = p) : S.circleCoordW j p = 0 := by
  unfold circleCoordW
  rw [Function.extend_apply' _ _ _ hp]
  rfl

theorem circleBlock_boundaryOriginalMap (j : S.CircleIdx) (p : W.Carrier) :
    S.circleVector j (S.boundaryOriginalMap p) =
        (S.rho j.1 * S.circleCutoffW j p) • S.circleCoordW j p ∧
      S.circleMarker j (S.boundaryOriginalMap p) =
        S.rho j.1 * S.circleCutoffW j p := by
  have hne : (.inl j : S.IntTag) ≠ S.scaleTag := by simp [scaleTag]
  have hslot : S.boundaryOriginalMap p (Sum.inl (.inl j)) =
      Subtype.val.extend (fun x => S.interiorMapOn x (.inl j)) 0 p := by
    change S.intSlotW (.inl j) p = _
    simp only [intSlotW, hne, ↓reduceIte]
  by_cases hp : ∃ q : W.pieceInterior ⊤, q.val = p
  · obtain ⟨q, rfl⟩ := hp
    rw [Subtype.val_injective.extend_apply] at hslot
    rw [S.circleCutoffW_val, S.circleCoordW_val]
    simp only [circleVector, circleMarker, blockVectorCLM_apply,
      blockMarkerCLM_apply, hslot]
    exact ⟨rfl, rfl⟩
  · rw [Function.extend_apply' _ _ _ hp] at hslot
    rw [S.circleCutoffW_of_notMem j hp, S.circleCoordW_of_notMem j hp]
    simp only [circleVector, circleMarker, blockVectorCLM_apply,
      blockMarkerCLM_apply, hslot, Pi.zero_apply, mul_zero, zero_smul]
    exact ⟨rfl, rfl⟩

theorem circleCutoffW_eq_zero (j : S.CircleIdx) (p : W.Carrier)
    (hp : p ∉ S.circleDomW j) : S.circleCutoffW j p = 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  by_cases hq : ∃ q : W.pieceInterior ⊤, q.val = p
  · obtain ⟨q, rfl⟩ := hq
    rw [S.circleCutoffW_val]
    by_contra h
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    exact hp ⟨q, S.family.circle.tsupport_subset_ball j.1 hj (subset_tsupport _ h), rfl⟩
  · exact S.circleCutoffW_of_notMem j hq

theorem circleCutoffW_eq_one (j : S.CircleIdx) (p : W.Carrier)
    (hp : p ∈ S.circleDomW j) (hη : ‖S.circleCoordW j p‖ < 6) :
    S.circleCutoffW j p = 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨q, hq, rfl⟩ := hp
  rw [S.circleCoordW_val] at hη
  rw [S.circleCutoffW_val]
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hd := inv_mul_dist_lt_of_mem_ball (X := W.pieceInterior ⊤)
    (ρ := fun x : W.pieceInterior ⊤ => S.rho x) (S.rho_pos j.1) hq
  have hη' := hη
  simp only [CircleFamilyOn.coord, hj, ↓reduceDIte] at hη'
  exact S.family.circle.cutoff_eq_one j.1 hj q hd (hη'.le.trans (by norm_num))

theorem circle_scale_comparable (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (j : S.CircleIdx) (p : W.Carrier) (hpos : 0 < S.circleCutoffW j p) :
    3 / 4 * S.rho j.1 ≤ S.rho p ∧ S.rho p ≤ 5 / 4 * S.rho j.1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hΔ : 0 < Δ := by linarith
  by_cases hq : ∃ q : W.pieceInterior ⊤, q.val = p
  swap
  · rw [S.circleCutoffW_of_notMem j hq] at hpos
    exact absurd hpos (lt_irrefl 0)
  obtain ⟨q, rfl⟩ := hq
  rw [S.circleCutoffW_val] at hpos
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hqb : q ∈ ball j.1 (200 * S.rho j.1) :=
    S.family.circle.tsupport_subset_ball j.1 hj (subset_tsupport _ hpos.ne')
  have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
    (S.family.circle.centres_subset hj).1
  have htr := (S.transport_spec.2.1 j.1 hj1).2
  have hK0 := baseConstant_le_augmentedConstant hΔ hV hβ1 hb
  have hrj := S.rho_pos j.1
  have hqK : q ∈ ball j.1 ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * S.rho j.1) :=
    _root_.Metric.ball_subset_ball (by nlinarith) hqb
  have hjK : j.1 ∈ ball j.1 ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * S.rho j.1) :=
    mem_ball_self (mul_pos (by nlinarith) hrj)
  have hdist : riemannianEDistOf g q.val j.1.val = edist q j.1 := htr q hqK j.1 hjK
  have hedist : edist q j.1 < ENNReal.ofReal (200 * S.rho j.1) :=
    edist_lt_ofReal.mpr (mem_ball.mp hqb)
  have hlip := S.scale_spec.2.1 q.val j.1.val
  have h1 : ENNReal.ofReal |S.rho q.val - S.rho j.1.val| ≤
      ENNReal.ofReal (Λ * (200 * S.rho j.1)) := by
    refine hlip.trans ?_
    rw [hdist, ENNReal.ofReal_mul hΛ]
    exact mul_le_mul_right hedist.le _
  have h2 : |S.rho q.val - S.rho j.1.val| ≤ Λ * (200 * S.rho j.1) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hΛ' : 200 * Λ ≤ 1 / 4 := by nlinarith
  have h3 : Λ * (200 * S.rho j.1) ≤ 1 / 4 * S.rho j.1 := by nlinarith
  have h4 := abs_le.mp (h2.trans h3)
  constructor <;> linarith [h4.1, h4.2]

theorem circle_count (p : W.Carrier) :
    (Finset.univ.filter fun j : S.CircleIdx => 0 < S.circleCutoffW j p).card ≤
      circleCount := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  by_cases hq : ∃ q : W.pieceInterior ⊤, q.val = p
  swap
  · have h0 : (Finset.univ.filter fun j : S.CircleIdx => 0 < S.circleCutoffW j p) =
        ∅ := by
      refine Finset.filter_false_of_mem fun j _ => ?_
      rw [S.circleCutoffW_of_notMem j hq]
      exact lt_irrefl 0
    rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨q, rfl⟩ := hq
  have hM := S.family.circle.multiplicity q
  set A : Set (W.pieceInterior ⊤) :=
    S.family.circle.centres ∩ {j | q ∈ tsupport (S.family.circle.cutoff j)} with hA
  let F := Finset.univ.filter fun j : S.CircleIdx => 0 < S.circleCutoffW j q.val
  have hsub : ((F.map ⟨fun j : S.CircleIdx => j.1, Subtype.val_injective⟩ :
      Finset (W.pieceInterior ⊤)) : Set (W.pieceInterior ⊤)) ⊆ A := by
    intro x hx
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.mem_coe] at hx
    obtain ⟨j, hjF, rfl⟩ := hx
    have hpos : 0 < S.circleCutoffW j q.val := (Finset.mem_filter.mp hjF).2
    rw [S.circleCutoffW_val] at hpos
    exact ⟨(Set.Finite.mem_toFinset _).mp j.2, subset_tsupport _ hpos.ne'⟩
  have hfin : A.Finite := S.family.circle.finite_centres.subset Set.inter_subset_left
  have hcard : (F.card : ℝ) ≤ A.ncard := by
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, Finset.card_map] at this
    exact_mod_cast this
  exact Nat.le_floor (hcard.trans hM)

theorem circleEta_eq_circleCoordW (j : S.CircleIdx) (q : W.pieceInterior ⊤) :
    S.circleEta j.1 q = S.circleCoordW j q.val := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  rw [S.circleCoordW_val]
  simp only [circleEta, CircleFamilyOn.coord, hj, ↓reduceDIte]

end BoundarySupplyCore

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem cutoffZero_binding (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) :
    letI := inducedMetricSpace S.completion.metric
    ContDiff ℝ ∞ ((actualSlots S).cutoff 0) ∧
      (∀ z, (actualSlots S).cutoff 0 z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : W.pieceInterior ⊤, (∃ j ∈ S.stageCentres 0, dist p j < 200 * S.rho j ∧
          ‖S.circleEta j p‖ < 6) →
        (actualSlots S).cutoff 0 (S.boundaryOriginalMap p.val) = 1) ∧
      (∀ p : W.Carrier,
        S.boundaryOriginalMap p ∈ tsupport ((actualSlots S).cutoff 0) →
        ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres 0,
          dist q j < 200 * S.rho j ∧ ‖S.circleEta j q‖ ≤ 13 / 2) ∧
      ∀ p : W.Carrier, ‖fderiv ℝ ((actualSlots S).cutoff 0) (S.boundaryOriginalMap p)‖ ≤
        cutoffZeroConst / S.rho p := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hu : ∀ j, ‖S.circleVector j‖ ≤ 1 := fun _ => norm_blockVectorCLM_le _
  have hv : ∀ j, ‖S.circleMarker j‖ ≤ 1 := fun _ => norm_blockMarkerCLM_le _
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := markerLocalitySourceCutoff_row edgeTransition_contDiff
    (fun _ ht => edgeTransition_eq_zero ht) (fun _ ht => edgeTransition_eq_one ht)
    edgeTransition_mem_Icc cgpProfileBound_spec.1 abs_deriv_edgeTransition_le_cgpProfileBound
    circleCount S.circleVector S.circleMarker hu hv
    (fun j : S.CircleIdx => S.rho j.1) (fun j => S.rho_pos _) S.rho S.rho_pos
    S.circleDomW S.circleCoordW S.circleCutoffW S.boundaryOriginalMap
    S.circleCutoffW_eq_zero (fun j p => S.circleBlock_boundaryOriginalMap j p)
    S.circle_count
    (fun j p hp => S.circle_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb j p hp)
    S.circleCutoffW_eq_one
  refine ⟨h1, h2, fun p hp => ?_, fun p hp => ?_, h6⟩
  · obtain ⟨j, hj, hd, hη⟩ := hp
    have hj' : j ∈ S.family.circle.centres := hj
    let jj : S.CircleIdx := ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩
    refine h3 p.val ⟨jj, ⟨p, hd, rfl⟩, ?_⟩
    rw [← S.circleEta_eq_circleCoordW jj p]
    exact hη
  · obtain ⟨jj, ⟨q, hq, rfl⟩, hη⟩ := h4 p hp
    refine ⟨q, rfl, jj.1, (Set.Finite.mem_toFinset _).mp jj.2, hq, ?_⟩
    rw [S.circleEta_eq_circleCoordW jj q]
    exact hη

theorem cutoffZero_binding_of_le (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) {bcut : ℝ}
    (hbcut : cutoffZeroConst ≤ bcut) :
    letI := inducedMetricSpace S.completion.metric
    ContDiff ℝ ∞ ((actualSlots S).cutoff 0) ∧
      (∀ z, (actualSlots S).cutoff 0 z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : W.pieceInterior ⊤, (∃ j ∈ S.stageCentres 0, dist p j < 200 * S.rho j ∧
          ‖S.circleEta j p‖ < 6) →
        (actualSlots S).cutoff 0 (S.boundaryOriginalMap p.val) = 1) ∧
      (∀ p : W.Carrier,
        S.boundaryOriginalMap p ∈ tsupport ((actualSlots S).cutoff 0) →
        ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres 0,
          dist q j < 200 * S.rho j ∧ ‖S.circleEta j q‖ ≤ 13 / 2) ∧
      ∀ p : W.Carrier, ‖fderiv ℝ ((actualSlots S).cutoff 0) (S.boundaryOriginalMap p)‖ ≤
        bcut / S.rho p := by
  have h := S.cutoffZero_binding hΛ hΔ1 hΛΔ hV hβ1 hb
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun p => (h.2.2.2.2 p).trans ?_⟩
  exact div_le_div_of_nonneg_right hbcut (S.rho_pos p).le

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse
