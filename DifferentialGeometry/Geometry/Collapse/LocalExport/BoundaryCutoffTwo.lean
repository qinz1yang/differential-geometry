module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCutoffOne
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCutoffZero
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainChoice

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

section SlimOn

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}

namespace SlimCentreOn

variable {β₁ Δ σs : ℝ} {K : ℕ} {j : X}

theorem cutoff_eq_one_of_abs_coord_le_BAUGP2 (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j)
    {x : X} (hx : x ∈ ball j (10 ^ 6 * Δ * ρ j)) (hc : |c.coord x| ≤ 8 * 10 ^ 5 * Δ) :
    c.cutoff x = 1 := by
  have hd : (ρ j)⁻¹ * dist x j < 10 ^ 6 * Δ := inv_mul_dist_lt_of_mem_ball (hρ j) hx
  let P := c.zeroLevelChart
  let iZ := c.instZ
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  exact P.cutoff_eq_one x hd hc

theorem abs_coord_le_of_mem_tsupport (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j)
    {x : X} (hx : x ∈ tsupport c.cutoff) : |c.coord x| ≤ 89 * 10 ^ 4 * Δ := by
  let P := c.zeroLevelChart
  let iZ := c.instZ
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  exact (P.tsupport_cutoff hx).2

end SlimCentreOn

end SlimOn

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def slimCutoffW (j : S.SlimIdx) : W.Carrier → ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  Subtype.val.extend (S.family.slim.cutoff j.1) 0

def slimCoordW (j : S.SlimIdx) : W.Carrier → ℝ² :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  Subtype.val.extend (fun x => planeAxis
    ((S.family.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)) 0

def slimDomW (j : S.SlimIdx) : Set W.Carrier :=
  letI := inducedMetricSpace S.completion.metric
  Subtype.val '' ball j.1 (1000000 * Δ * S.rho j.1)

theorem slimCutoffW_val (j : S.SlimIdx) (q : W.pieceInterior ⊤) :
    S.slimCutoffW j q.val =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       S.family.slim.cutoff j.1 q) :=
  Subtype.val_injective.extend_apply _ _ q

theorem slimCoordW_val (j : S.SlimIdx) (q : W.pieceInterior ⊤) :
    S.slimCoordW j q.val =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       planeAxis ((S.family.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord q)) :=
  Subtype.val_injective.extend_apply _ _ q

theorem slimCutoffW_of_notMem (j : S.SlimIdx) {p : W.Carrier}
    (hp : ¬ ∃ q : W.pieceInterior ⊤, q.val = p) : S.slimCutoffW j p = 0 := by
  unfold slimCutoffW
  rw [Function.extend_apply' _ _ _ hp]
  rfl

theorem slimCoordW_of_notMem (j : S.SlimIdx) {p : W.Carrier}
    (hp : ¬ ∃ q : W.pieceInterior ⊤, q.val = p) : S.slimCoordW j p = 0 := by
  unfold slimCoordW
  rw [Function.extend_apply' _ _ _ hp]
  rfl

theorem slimEta_eq_coord (j : S.SlimIdx) (q : W.pieceInterior ⊤) :
    S.slimEta j.1 q =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       (S.family.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord q) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  simp only [slimEta, hj, ↓reduceDIte]

theorem norm_slimCoordW_val (j : S.SlimIdx) (q : W.pieceInterior ⊤) :
    ‖S.slimCoordW j q.val‖ = |S.slimEta j.1 q| := by
  rw [S.slimCoordW_val, norm_planeAxis, S.slimEta_eq_coord]

theorem slimBlock_boundaryOriginalMap (j : S.SlimIdx) (p : W.Carrier) :
    S.slimVector j (S.boundaryOriginalMap p) =
        (S.rho j.1 * S.slimCutoffW j p) • S.slimCoordW j p ∧
      S.slimMarker j (S.boundaryOriginalMap p) =
        S.rho j.1 * S.slimCutoffW j p := by
  have hne : (.inr (.inl j) : S.IntTag) ≠ S.scaleTag := by
    simp [scaleTag]
  have hslot : S.boundaryOriginalMap p (Sum.inl (.inr (.inl j))) =
      Subtype.val.extend (fun x => S.interiorMapOn x (.inr (.inl j))) 0 p := by
    change S.intSlotW (.inr (.inl j)) p = _
    simp only [intSlotW, hne, ↓reduceIte]
  by_cases hp : ∃ q : W.pieceInterior ⊤, q.val = p
  · obtain ⟨q, rfl⟩ := hp
    rw [Subtype.val_injective.extend_apply] at hslot
    rw [S.slimCutoffW_val, S.slimCoordW_val]
    simp only [slimVector, slimMarker, blockVectorCLM_apply,
      blockMarkerCLM_apply, hslot]
    exact ⟨rfl, rfl⟩
  · rw [Function.extend_apply' _ _ _ hp] at hslot
    rw [S.slimCutoffW_of_notMem j hp, S.slimCoordW_of_notMem j hp]
    simp only [slimVector, slimMarker, blockVectorCLM_apply,
      blockMarkerCLM_apply, hslot, Pi.zero_apply, mul_zero, zero_smul]
    exact ⟨rfl, rfl⟩

theorem mem_ball_of_mem_tsupport_slim (hΔ : 0 < Δ) (j : S.SlimIdx)
    {q : W.pieceInterior ⊤}
    (hq : q ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      tsupport (S.family.slim.cutoff j.1))) :
    letI := inducedMetricSpace S.completion.metric
    dist q j.1 < 1000000 * Δ * S.rho j.1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have h := S.family.slim.tsupport_cutoff_subset j.1 hq
  have hrj := S.rho_pos j.1
  rw [mem_closedBall] at h
  have hlt : 91 / 100 * (10 ^ 6 * Δ) * S.rho j.1 < 1000000 * Δ * S.rho j.1 := by
    have := mul_pos hΔ hrj
    nlinarith
  exact h.trans_lt hlt

theorem slimCutoffW_eq_zero (hΔ : 0 < Δ) (j : S.SlimIdx) (p : W.Carrier)
    (hp : p ∉ S.slimDomW j) : S.slimCutoffW j p = 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  by_cases hq : ∃ q : W.pieceInterior ⊤, q.val = p
  · obtain ⟨q, rfl⟩ := hq
    rw [S.slimCutoffW_val]
    by_contra h
    exact hp ⟨q, S.mem_ball_of_mem_tsupport_slim hΔ j (subset_tsupport _ h), rfl⟩
  · exact S.slimCutoffW_of_notMem j hq

theorem slimCutoffW_mem_Icc (j : S.SlimIdx) (p : W.Carrier) :
    S.slimCutoffW j p ∈ Icc (0 : ℝ) 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  by_cases hq : ∃ q : W.pieceInterior ⊤, q.val = p
  · obtain ⟨q, rfl⟩ := hq
    rw [S.slimCutoffW_val]
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    rw [S.family.slim.cutoff_eq_centre_cutoff_of_mem hj]
    exact (S.family.slim.centre j.1 hj).cutoff_mem_Icc q
  · rw [S.slimCutoffW_of_notMem j hq]
    exact ⟨le_rfl, zero_le_one⟩

theorem slim_count (hΔ : 0 < Δ) (p : W.Carrier) :
    (Finset.univ.filter fun j : S.SlimIdx => 0 < S.slimCutoffW j p).card ≤
      slimCount := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  by_cases hq : ∃ q : W.pieceInterior ⊤, q.val = p
  swap
  · have h0 : (Finset.univ.filter fun j : S.SlimIdx => 0 < S.slimCutoffW j p) =
        ∅ := by
      refine Finset.filter_false_of_mem fun j _ => ?_
      rw [S.slimCutoffW_of_notMem j hq]
      exact lt_irrefl 0
    rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨q, rfl⟩ := hq
  have hM := S.family.slim.multiplicity q
  set A : Set (W.pieceInterior ⊤) := S.family.slim.centres ∩
    {j | q ∈ ball j (2000000 * (Δ * S.rho j))} with hA
  let F := Finset.univ.filter fun j : S.SlimIdx => 0 < S.slimCutoffW j q.val
  have hsub : ((F.map ⟨fun j : S.SlimIdx => j.1, Subtype.val_injective⟩ :
      Finset (W.pieceInterior ⊤)) : Set (W.pieceInterior ⊤)) ⊆ A := by
    intro x hx
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.mem_coe] at hx
    obtain ⟨j, hjF, rfl⟩ := hx
    have hpos : 0 < S.slimCutoffW j q.val := (Finset.mem_filter.mp hjF).2
    rw [S.slimCutoffW_val] at hpos
    have hd := S.mem_ball_of_mem_tsupport_slim hΔ j (subset_tsupport _ hpos.ne')
    refine ⟨(Set.Finite.mem_toFinset _).mp j.2, ?_⟩
    have hrj := S.rho_pos j.1
    change dist q j.1 < 2000000 * (Δ * S.rho j.1)
    have := mul_pos hΔ hrj
    nlinarith
  have hfin : A.Finite := S.family.slim.finite_centres.subset Set.inter_subset_left
  have hcard : (F.card : ℝ) ≤ A.ncard := by
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, Finset.card_map] at this
    exact_mod_cast this
  exact Nat.le_floor (hcard.trans hM)

theorem slim_scale_comparable (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (j : S.SlimIdx) (p : W.Carrier) (hpos : 0 < S.slimCutoffW j p) :
    3 / 4 * S.rho j.1 ≤ S.rho p ∧ S.rho p ≤ 5 / 4 * S.rho j.1 ∧
      ‖S.slimCoordW j p‖ ≤ 9 * (10 ^ 5 * Δ) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hΔ : 0 < Δ := by linarith
  by_cases hq : ∃ q : W.pieceInterior ⊤, q.val = p
  swap
  · rw [S.slimCutoffW_of_notMem j hq] at hpos
    exact absurd hpos (lt_irrefl 0)
  obtain ⟨q, rfl⟩ := hq
  rw [S.slimCutoffW_val] at hpos
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hts : q ∈ tsupport (S.family.slim.cutoff j.1) := subset_tsupport _ hpos.ne'
  have hd := S.mem_ball_of_mem_tsupport_slim hΔ j hts
  have hj10 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
    (S.family.slim.centres_subset hj).1
  have hΛr : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith
  obtain ⟨h1, h2⟩ := S.rho_comparable_of_dist_lt hΛ hΔ1 hV hβ1 hb hj10
    (by positivity) (by nlinarith) hΛr hd
  refine ⟨h1, h2, ?_⟩
  rw [S.family.slim.cutoff_eq_centre_cutoff_of_mem hj] at hts
  have hc := (S.family.slim.centre j.1 hj).abs_coord_le_of_mem_tsupport hts
  rw [S.slimCoordW_val, norm_planeAxis]
  linarith

theorem slimCutoffW_eq_one (hΔ : 0 < Δ) (j : S.SlimIdx) (p : W.Carrier)
    (hp : p ∈ S.slimDomW j) (hη : ‖S.slimCoordW j p‖ < 6 * (10 ^ 5 * Δ)) :
    S.slimCutoffW j p = 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨q, hq, rfl⟩ := hp
  rw [S.slimCoordW_val, norm_planeAxis] at hη
  rw [S.slimCutoffW_val]
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  rw [S.family.slim.cutoff_eq_centre_cutoff_of_mem hj]
  refine (S.family.slim.centre j.1 hj).cutoff_eq_one_of_abs_coord_le_BAUGP2 ?_ (by linarith)
  convert hq using 2
  norm_num

end BoundarySupplyCore

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem cutoffTwo_binding (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ)
    (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (f : W.Carrier → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (hpert : ∀ p, ‖f p - S.boundaryOriginalMap p‖ ≤ 4 * cutoffKappa / 5 * S.rho p)
    (hZM : ∀ (j : S.SlimIdx) (p : W.Carrier), S.slimCutoffW j p = 0 →
      |S.slimMarker j (f p)| ≤ S.rho j.1 / 32)
    {bcut : ℝ} (hbcut : cutoffTwoConst ≤ bcut) :
    letI := inducedMetricSpace S.completion.metric
    ContDiff ℝ ∞ ((actualSlots S).cutoff 2) ∧
      (∀ z, (actualSlots S).cutoff 2 z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : W.pieceInterior ⊤, (∃ j ∈ S.stageCentres 2,
          dist p j < 1000000 * Δ * S.rho j ∧ |S.slimEta j p| < 6 * (10 ^ 5 * Δ)) →
        (actualSlots S).cutoff 2 (f p.val) = 1) ∧
      (∀ p : W.Carrier, f p ∈ tsupport ((actualSlots S).cutoff 2) →
        ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres 2,
          dist q j < 1000000 * Δ * S.rho j ∧ |S.slimEta j q| < 7 * (10 ^ 5 * Δ)) ∧
      ∀ p : W.Carrier, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ ((actualSlots S).cutoff 2)
          ((1 - t) • S.boundaryOriginalMap p + t • f p)‖ ≤ bcut / S.rho p := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hΔ : 0 < Δ := zero_lt_one.trans_le hΔ1
  have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by linarith only [hΔ1]
  have hψ : (actualSlots S).cutoff 2 = S.cutoffTwo :=
    (actualSlots_cutoff S).2.2
  have hpert' : ∀ p, ‖f p - S.boundaryOriginalMap p‖ ≤
      4 * (1 / (1000 * ((slimCount : ℝ) + 1) * cgpProfileBound ^ 2)) / 5 * S.rho p := by
    intro p
    refine (hpert p).trans (mul_le_mul_of_nonneg_right ?_ (S.rho_pos p).le)
    have := min_le_right (1 / (1000 * ((edgeCount : ℝ) + 1) * cgpProfileBound ^ 2))
      (1 / (1000 * ((slimCount : ℝ) + 1) * cgpProfileBound ^ 2))
    unfold cutoffKappa
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left this (by norm_num)) (by norm_num)
  obtain ⟨h1, h2, h3, h4, h5⟩ := uniformAxisCutoff_plateau_support_derivative_bound edgeTransition_contDiff
    (fun _ ht => edgeTransition_eq_zero ht) (fun _ ht => edgeTransition_eq_one ht)
    edgeTransition_mem_Icc cgpProfileBound_spec.1 abs_deriv_edgeTransition_le_cgpProfileBound
    slimCount S.slimVector S.slimMarker (fun _ => norm_blockVectorCLM_le _)
    (fun _ => norm_blockMarkerCLM_le _) hℓ (fun j : S.SlimIdx => S.rho j.1)
    (fun _ => S.rho_pos _) S.rho S.rho_pos S.slimDomW S.slimCoordW
    S.slimCutoffW S.slimCutoffW_mem_Icc S.boundaryOriginalMap f
    (S.slimCutoffW_eq_zero hΔ) S.slimBlock_boundaryOriginalMap
    (S.slim_count hΔ)
    (fun j p hp => S.slim_scale_comparable hΛ hΔ1 hΛΔ hV hβ1 hb j p hp)
    (fun j p hp hη => S.slimCutoffW_eq_one hΔ j p hp hη) hpert' hZM
  rw [hψ]
  refine ⟨h1, h2, fun p hp => h3 p.val ?_, fun p hp => ?_, fun p t ht => ?_⟩
  · obtain ⟨j, hj, hd, hη⟩ := hp
    have hj' : j ∈ S.family.slim.centres := hj
    let jj : S.SlimIdx := ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩
    refine ⟨jj, ⟨p, hd, rfl⟩, ?_⟩
    rw [S.norm_slimCoordW_val jj p]
    exact hη
  · obtain ⟨jj, ⟨q, hq, rfl⟩, hη⟩ := h4 p hp
    refine ⟨q, rfl, jj.1, (Set.Finite.mem_toFinset _).mp jj.2, hq, ?_⟩
    rw [← S.norm_slimCoordW_val jj q]
    exact hη
  · exact (h5 p t ht).trans (div_le_div_of_nonneg_right hbcut (S.rho_pos p).le)

end BoundarySupply

theorem boundaryChain_choice_cutoffs (Kj : ℕ) {cadj L₀ : ℝ} (hcadj : 0 < cadj)
    (hL : 0 ≤ L₀) :
    ∃ (Ξ c Sg eg : Fin 3 → ℝ),
      (∀ cw : Fin 3 → ℝ, (∀ j, 0 ≤ cw j) →
        ((∀ j, 0 < Ξ j ∧ 0 < Sg j ∧ 128 * (Ξ j)⁻¹ * Sg j ≤ 1 / 5 ∧ 0 ≤ eg j ∧
            Sg j ≤ Ξ j / 10000 ∧ 0 ≤ cw j) ∧
          5 / 3 * Ξ 0 * Sg 0 < c 0 ∧ c 0 ≤ 1 / 512 ∧
          (5 / 3 * Ξ 0 * Sg 0 * max cutoffZeroConst
              (max cutoffOneConst cutoffTwoConst) * L₀ + Ξ 0 * L₀ + eg 0) < c 0 ∧
          c 0 ≤ 4 * cutoffKappa / 5 ∧ c 0 ≤ 3 * Sg 1 / 10 ∧
          (c 0 + (5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0)) < c 1 ∧ c 1 ≤ 1 / 512 ∧
          ((5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0) * max cutoffZeroConst
              (max cutoffOneConst cutoffTwoConst) * (L₀ + c 0) +
            Ξ 1 * (L₀ + c 0) + eg 1 + 2 * c 0) < c 1 ∧
          c 1 ≤ 4 * cutoffKappa / 5 ∧ c 1 ≤ 3 * Sg 2 / 10 ∧
          (c 1 + (5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1)) < c 2 ∧ c 2 ≤ 1 / 512 ∧
          ((5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1) * max cutoffZeroConst
              (max cutoffOneConst cutoffTwoConst) * (L₀ + c 1) +
            Ξ 2 * (L₀ + c 1) + eg 2 + 2 * c 1) < c 2)) ∧
      c 2 < cadj ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
        {B : NearlyCuspidalBoundary W g K δn}
        {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
        (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
          Λz θ W g δn n B oM),
        0 ≤ Λ → 1 ≤ Δ → 1000000 * Δ * Λ < 1 / 100000 → 0 ≤ V → 0 < β 1 → 0 < b →
        (∀ p : W.Carrier, ‖fderiv ℝ ((actualSlots S).cutoff 0) (S.boundaryOriginalMap p)‖ ≤
          max cutoffZeroConst (max cutoffOneConst cutoffTwoConst) /
            S.rho p) ∧
        (∀ f : W.Carrier → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count),
          (∀ p, ‖f p - S.boundaryOriginalMap p‖ < c 0 * S.rho p) →
          (∀ (j : S.EdgeIdx) (p : W.Carrier), S.edgeCutoffW j p = 0 →
            |S.edgeMarker j (f p)| ≤ S.rho j.1 / 32) →
          ∀ p : W.Carrier, ∀ t ∈ Icc (0 : ℝ) 1,
            0 < S.scaleMarker ((1 - t) • S.boundaryOriginalMap p + t • f p) ∧
            ‖fderiv ℝ ((actualSlots S).cutoff 1)
              ((1 - t) • S.boundaryOriginalMap p + t • f p)‖ ≤
              max cutoffZeroConst (max cutoffOneConst cutoffTwoConst) /
                S.rho p) ∧
        ∀ f : W.Carrier → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count),
          (∀ p, ‖f p - S.boundaryOriginalMap p‖ < c 1 * S.rho p) →
          (∀ (j : S.SlimIdx) (p : W.Carrier), S.slimCutoffW j p = 0 →
            |S.slimMarker j (f p)| ≤ S.rho j.1 / 32) →
          ∀ p : W.Carrier, ∀ t ∈ Icc (0 : ℝ) 1,
            ‖fderiv ℝ ((actualSlots S).cutoff 2)
              ((1 - t) • S.boundaryOriginalMap p + t • f p)‖ ≤
              max cutoffZeroConst (max cutoffOneConst cutoffTwoConst) /
                S.rho p := by
  have hB : 0 ≤ max cutoffZeroConst (max cutoffOneConst cutoffTwoConst) :=
    le_max_of_le_left cutoffZeroConst_nonneg
  obtain ⟨-, Ξ, c, -, Sg, eg, -, -, -, -, -, -, hc2, hnum⟩ :=
    boundaryChain_choice Kj hcadj hB cutoffKappa_pos hL
  refine ⟨Ξ, c, Sg, eg, hnum, hc2, ?_⟩
  intro K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM S
    hΛ hΔ1 hΛΔ hV hβ1 hb
  have hN := hnum (fun _ => 0) (fun _ => le_rfl)
  have hc0 : c 0 ≤ 4 * cutoffKappa / 5 := hN.2.2.2.2.1
  have hc1 : c 1 ≤ 4 * cutoffKappa / 5 := hN.2.2.2.2.2.2.2.2.2.1
  have hb0 : cutoffZeroConst ≤
      max cutoffZeroConst (max cutoffOneConst cutoffTwoConst) :=
    le_max_left _ _
  have hb1 : cutoffOneConst ≤
      max cutoffZeroConst (max cutoffOneConst cutoffTwoConst) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hb2 : cutoffTwoConst ≤
      max cutoffZeroConst (max cutoffOneConst cutoffTwoConst) :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨(S.cutoffZero_binding_of_le hΛ hΔ1 hΛΔ hV hβ1 hb hb0).2.2.2.2,
    fun f herr hZM => ?_, fun f herr hZM => ?_⟩
  · have hpert : ∀ p, ‖f p - S.boundaryOriginalMap p‖ ≤ 4 * cutoffKappa / 5 * S.rho p :=
      fun p => (herr p).le.trans (mul_le_mul_of_nonneg_right hc0 (S.rho_pos p).le)
    exact (S.cutoffOne_binding hΛ hΔ1 hΛΔ hV hβ1 hb f hpert hZM hb1).2.2.2.2
  · have hpert : ∀ p, ‖f p - S.boundaryOriginalMap p‖ ≤ 4 * cutoffKappa / 5 * S.rho p :=
      fun p => (herr p).le.trans (mul_le_mul_of_nonneg_right hc1 (S.rho_pos p).le)
    exact (S.cutoffTwo_binding hΛ hΔ1 hΛΔ hV hβ1 hb f hpert hZM hb2).2.2.2.2

end DifferentialGeometry.Geometry.Collapse
