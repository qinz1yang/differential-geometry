module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesCoreData

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open scoped ENNReal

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

theorem edge_height_low5_numbers {Δ r F A s c₀ c₂ : ℝ} (hΔ : 1 ≤ Δ) (hr : 0 < r)
    (hc₀ : c₀ ≤ 1 / 512) (hc₂ : c₂ ≤ 1 / 512) (hA : F - c₂ * r < A) (hAs : A ≤ 5 * Δ * s)
    (hs : s < (1 + c₀) * r) : F < 6 * Δ * r := by
  have h1 : 5 * Δ * s ≤ 5 * Δ * ((1 + c₀) * r) :=
    mul_le_mul_of_nonneg_left hs.le (by positivity)
  have h2 : c₀ * r ≤ 1 / 512 * r := mul_le_mul_of_nonneg_right hc₀ hr.le
  have h3 : c₂ * r ≤ 1 / 512 * r := mul_le_mul_of_nonneg_right hc₂ hr.le
  have h4 : r ≤ Δ * r := by nlinarith
  have h5 : Δ * (c₀ * r) ≤ Δ * (1 / 512 * r) := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

theorem edge_height_high5_numbers {Δ r F A s c₀ c₂ z : ℝ} (hΔ : 1 ≤ Δ) (hr : 0 < r)
    (hc₀ : c₀ ≤ 1 / 512) (hc₂ : c₂ ≤ 1 / 512) (hz : 67 / 100 ≤ z)
    (hF : 8 * Δ * r < F) (hA : z * F - c₂ * r < A) (hAs : A ≤ 5 * Δ * s)
    (hs : s < (1 + c₀) * r) : False := by
  have h1 : 5 * Δ * s ≤ 5 * Δ * ((1 + c₀) * r) :=
    mul_le_mul_of_nonneg_left hs.le (by positivity)
  have h2 : c₀ * r ≤ 1 / 512 * r := mul_le_mul_of_nonneg_right hc₀ hr.le
  have h3 : c₂ * r ≤ 1 / 512 * r := mul_le_mul_of_nonneg_right hc₂ hr.le
  have h4 : r ≤ Δ * r := by nlinarith
  have h5 : Δ * (c₀ * r) ≤ Δ * (1 / 512 * r) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h6 : 67 / 100 * (8 * Δ * r) ≤ z * F := mul_le_mul hz hF.le (by positivity) (by linarith)
  nlinarith

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem edge_height_loc5 (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 8 * Δ) (hζ : 897 / 1000 < S.edgeCutoffW j q.val)
    (hT : C.toChain.heightRatio q.val ≤ 5 * Δ) : S.edgeHeightRaw q < 6 * Δ := by
  obtain ⟨-, hΔ, -, -, -, -, -, -, -, hΔ1, -⟩ := C.std
  have hρq := S.rho_pos q.val
  have hc0 : c 0 ≤ 1 / 512 := C.toChain.numbers.2.2.1
  have hc2 := C.c_two_le
  by_cases ht35 : S.edgeHeightRaw q ≤ 7 / 20 * Δ
  · linarith only [ht35, hΔ]
  push Not at ht35
  obtain ⟨-, hsd, hspos⟩ := C.scale_pos q.val
  have hsρ : C.toChain.scale q.val < (1 + c 0) * S.rho q.val := by
    have := (abs_lt.mp hsd).2
    linarith only [this]
  have hAs : C.toChain.height q.val ≤ 5 * Δ * C.toChain.scale q.val := by
    have h : C.toChain.height q.val / C.toChain.scale q.val ≤ 5 * Δ := hT
    rwa [div_le_iff₀ hspos] at h
  have hAF := C.stage_error_lt 2 q.val
  have hAerr : |C.toChain.height q.val - S.heightCoord (S.boundaryOriginalMap q.val)| <
      c 2 * S.rho q.val := by
    have h1 := S.abs_heightFun_le (C.toChain.E q.val - S.boundaryOriginalMap q.val)
    rw [map_sub] at h1
    exact h1.trans_lt hAF
  have hA := (abs_lt.mp hAerr).1
  rw [S.heightCoord_boundaryOriginalMap] at hA
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hF : S.edgeHeightRaw q = S.family.edgeB.smoothing q / S.rho q.val := rfl
  by_cases ht8 : S.edgeHeightRaw q ≤ 8 * Δ
  · have hm := S.edgeBMarker_eq_one hΔ j q hd hη (by linarith only [ht35, hΔ]) ht8
    rw [hm, one_mul] at hA
    have hlow := edge_height_low5_numbers (F := S.family.edgeB.smoothing q) hΔ1 hρq hc0 hc2
      (by linarith only [hA]) hAs hsρ
    rw [hF, div_lt_iff₀ hρq]
    exact hlow
  · exfalso
    push Not at ht8
    have h3 : 3 / 10 ≤ S.family.edgeBHeight q / Δ := by
      rw [le_div_iff₀ hΔ]
      change 3 / 10 * Δ ≤ S.edgeHeightRaw q
      linarith only [ht8, hΔ]
    have hH := cgpEdgeH_eq_of_le h3
    have hdom : q.val ∈ S.edgeDomW j := ⟨q, mem_ball.mpr hd, rfl⟩
    have hη' : ‖S.edgeCoordW j q.val‖ < 8 * Δ := by
      rw [S.norm_edgeCoordW_val]; exact hη
    have hid := S.edgeCutoffW_identity hΔ j q.val hdom hη'
    rw [S.edgeHeightW_val] at hid
    have hζ' : S.edgeCutoffW j q.val = S.family.edgeB.cutoff j.1 q :=
      S.edgeCutoffW_val j q
    have hsum : S.family.edgeB.cutoff j.1 q ≤ S.family.edgeBSum q := by
      unfold LocalChartFamilyWithEdgeFamilyOn.edgeBSum
      exact Finset.single_le_sum
        (f := fun i : S.family.edgeB.finite_centres.toFinset => S.family.edgeB.cutoff i.1 q)
        (fun i _ => (S.family.edgeB.cutoff_mem_Icc hΔ i.1 q).1) (Finset.mem_univ j)
    have hramp := edgeSumRamp_ge (by linarith only [hζ, hζ', hsum] :
      3 / 4 ≤ S.family.edgeBSum q)
    have hz67 : 67 / 100 ≤ S.family.edgeBMarker q := by
      unfold LocalChartFamilyWithEdgeFamilyOn.edgeBMarker
      rw [hH]
      have hH' : 897 / 1000 ≤ 1 - cfsRamp edgeTransition 8 9
          (S.family.edgeBHeight q / Δ) := by
        change 897 / 1000 ≤ 1 - cfsRamp edgeTransition 8 9
          (S.edgeHeightRaw q / Δ)
        linarith only [hζ, hid]
      have := mul_le_mul hH' hramp (by norm_num) (by linarith only [hH'])
      linarith only [this]
    have hP8 : 8 * Δ * S.rho q.val < S.family.edgeB.smoothing q := by
      rw [hF] at ht8
      rwa [lt_div_iff₀ hρq] at ht8
    exact edge_height_high5_numbers (F := S.family.edgeB.smoothing q) hΔ1 hρq hc0 hc2 hz67
      hP8 (by linarith only [hA]) hAs hsρ

include C in
theorem edge_loc5 (j : S.EdgeIdx) {p : W.Carrier}
    (hp : C.toChain.stageMap 1 p ∈ ratioPiece (S.edgeKappa j) (S.edgeMarker j)
      (S.rho j.1) Δ) (hT : C.toChain.heightRatio p ≤ 5 * Δ) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧
      (letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1) ∧
      |S.edgeEta j.1 q| < 401 / 100 * Δ ∧ S.edgeHeightRaw q < 6 * Δ := by
  obtain ⟨-, hΔ, -, -, -, -, -, -, -, hΔ1, -⟩ := C.std
  have hm : S.edgeMarker j ((actualSlots S).stageProj 1 (C.toChain.E p)) =
      S.edgeMarker j (C.toChain.E p) :=
    marker_stageProj_own (Sum.inr (Sum.inr j)) (C.toChain.E p)
  have hk : S.edgeKappa j ((actualSlots S).stageProj 1 (C.toChain.E p)) =
      S.edgeKappa j (C.toChain.E p) := edgeKappa_stageProj j _
  have hy : C.toChain.E p ∈ ratioPiece (S.edgeKappa j) (S.edgeMarker j)
      (S.rho j.1) Δ := by
    obtain ⟨h1, h2⟩ := hp
    change 9 / 10 * S.rho j.1 < S.edgeMarker j
      ((actualSlots S).stageProj 1 (C.toChain.E p)) at h1
    change S.rho j.1 * ‖S.edgeKappa j ((actualSlots S).stageProj 1 (C.toChain.E p))‖ <
      39 / 10 * Δ * S.edgeMarker j
        ((actualSlots S).stageProj 1 (C.toChain.E p)) at h2
    rw [hm] at h1 h2
    rw [hk] at h2
    exact ⟨h1, h2⟩
  have hζ : 0 < S.markerCutoffW (Sum.inr (Sum.inr j)) p :=
    C.marker_pos (Sum.inr (Sum.inr j)) hy.1
  have herr := C.err_le (Sum.inr (Sum.inr j)) hζ
  obtain ⟨q, rfl⟩ := S.interior_of_markerCutoffW_pos (Sum.inr (Sum.inr j)) hζ
  have hζ' : 0 < S.edgeCutoffW j q.val := hζ
  have hR := S.rho_pos j.1
  have hzk : ‖S.edgeKappa j (S.boundaryOriginalMap q.val)‖ =
      S.edgeCutoffW j q.val * |S.edgeEta j.1 q| := by
    rw [S.edgeKappa_boundaryOriginalMap j q, Real.norm_eq_abs, abs_mul, abs_of_pos hζ']
  have hzv : S.edgeMarker j (S.boundaryOriginalMap q.val) =
      S.rho j.1 * S.edgeCutoffW j q.val :=
    (S.edgeBlock_boundaryOriginalMap j q.val).2
  have hv1 : ‖(S.edgeMarker j :
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ)‖ ≤ 1 :=
    norm_blockMarkerCLM_le _
  obtain ⟨hζ97, ha⟩ := loc_of_piece hR hΔ1 (S.norm_edgeKappa_le j) hv1 herr hzv hzk hy
  have hη8 : |S.edgeEta j.1 q| < 8 * Δ := by linarith only [ha, hΔ]
  have hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1 := by
    let _ := inducedMetricSpace S.completion.metric
    let _ := S.completion.complete
    have hpos : 0 < S.family.edgeB.cutoff j.1 q := by
      rw [← S.edgeCutoffW_val]; exact hζ'
    obtain ⟨-, hball, -, -⟩ := S.family.edgeB.mem_of_cutoff_ne_zero hΔ hpos.ne'
    have hh := (inv_mul_lt_iff₀ hR).mp hball
    linarith only [hh]
  exact ⟨q, rfl, hd, ha, C.edge_height_loc5 j hd hη8 hζ97 hT⟩

def edgeParentSet : Set W.Carrier :=
  {p | C.toChain.stageMap 1 p ∈ S.ratioSet 1 ∧ C.toChain.heightRatio p < 5 * Δ}

include C in
theorem isOpen_edgeParentSet : IsOpen C.edgeParentSet :=
  ((S.isOpen_ratioSet 1).preimage (C.continuous_stageMap 1)).inter
    (isOpen_lt C.continuous_heightRatio continuous_const)

include C in
theorem baseSource_one_eq_edgeParent : C.baseSource 1 =
    C.edgeParentSet ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} := by
  obtain ⟨-, hΔ, -⟩ := C.std
  ext p
  constructor
  · rintro ⟨hp, hT⟩
    exact ⟨⟨hp, by linarith only [hΔ, hT rfl]⟩, hT rfl⟩
  · rintro ⟨⟨hp, -⟩, hT⟩
    exact ⟨hp, fun _ => hT⟩

include C in
theorem edgeParent_rank (hσ : σc ≤ 1 / 4) (hb : b ≤ 1 / (1000 * Δ)) {p : W.Carrier}
    (hp : p ∈ C.edgeParentSet) : C.toChain.stageRank 1 p = 1 := by
  obtain ⟨-, hΔ, -⟩ := C.std
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨q, rfl, hd, hη, ht⟩ := C.edge_loc5 j hj hp.2.le
  exact C.stage_rank_eq_edge hσ hb j hd (by linarith only [hη, hΔ]) ht

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

section BasesChartRecordBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open scoped ENNReal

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

namespace BoundaryStageSlot

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {st : Fin 3} {Kj : ℕ} {Ξ sg cw : ℝ}

def zeroSet : BoundaryStageSlot D st Kj Ξ sg cw →
    Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
  | .active O => O.zeroSet
  | .inactive _ _ => ∅

end BoundaryStageSlot

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def edgeAxis (j : S.EdgeIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).comp (S.edgeVector j)

def slimAxis (j : S.SlimIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).comp (S.slimVector j)

theorem edgeKappa_eq_inv_rho_smul_edgeAxis (j : S.EdgeIdx) :
    S.edgeKappa j = (S.rho j.1)⁻¹ • S.edgeAxis j :=
  rfl

theorem slimKappa_eq_inv_rho_smul_slimAxis (j : S.SlimIdx) :
    S.slimKappa j = (S.rho j.1)⁻¹ • S.slimAxis j := by
  unfold slimKappa slimAxis
  rfl

end BoundarySupplyCore

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

def markedPatchUnion : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  ![⋃ i : S.CircleIdx, markedPatch (C.toChain.slot 0).zeroSet
      (S.circleVector i) (S.circleMarker i) (S.rho i.1) 1,
    ⋃ i : S.EdgeIdx, markedPatch (C.toChain.slot 1).zeroSet
      (S.edgeAxis i) (S.edgeMarker i) (S.rho i.1) Δ,
    ⋃ i : S.SlimIdx, markedPatch (C.toChain.slot 2).zeroSet
      (S.slimAxis i) (S.slimMarker i) (S.rho i.1) (10 ^ 5 * Δ)]

def laterMarkedPatch (st : Fin 3) :
    Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  C.toChain.later st '' C.markedPatchUnion st

structure BoundaryBaseChartCover
    (σc : S.CircleIdx → ℝ² →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (σe : S.EdgeIdx → ℝ →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (σs : S.SlimIdx → ℝ →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) : Prop where
  base_eq : ∀ st, C.baseSet st = C.laterMarkedPatch st ∩ S.ratioSet st
  circle_smooth : ∀ i, ContDiffOn ℝ ∞ (σc i) (ball 0 (11 / 2 * 1))
  circle_mem : ∀ i, ∀ b ∈ ball (0 : ℝ²) (11 / 2 * 1),
    σc i b ∈ C.laterMarkedPatch 0 ∩ markedCondition (S.circleVector i)
      (S.circleMarker i) (S.rho i.1) 1 ∧ S.circleKappa i (σc i b) = b
  circle_inv : ∀ i, ∀ y ∈ C.laterMarkedPatch 0 ∩ markedCondition (S.circleVector i)
      (S.circleMarker i) (S.rho i.1) 1,
    S.circleKappa i y ∈ ball (0 : ℝ²) (11 / 2 * 1) ∧ σc i (S.circleKappa i y) = y
  circle_cover : C.laterMarkedPatch 0 ⊆ ⋃ i, markedCondition (S.circleVector i)
    (S.circleMarker i) (S.rho i.1) 1
  edge_smooth : ∀ i, ContDiffOn ℝ ∞ (σe i) (ball 0 (11 / 2 * Δ))
  edge_mem : ∀ i, ∀ b ∈ ball (0 : ℝ) (11 / 2 * Δ),
    σe i b ∈ C.laterMarkedPatch 1 ∩ markedCondition (S.edgeAxis i)
      (S.edgeMarker i) (S.rho i.1) Δ ∧ S.edgeKappa i (σe i b) = b
  edge_inv : ∀ i, ∀ y ∈ C.laterMarkedPatch 1 ∩ markedCondition (S.edgeAxis i)
      (S.edgeMarker i) (S.rho i.1) Δ,
    S.edgeKappa i y ∈ ball (0 : ℝ) (11 / 2 * Δ) ∧ σe i (S.edgeKappa i y) = y
  edge_cover : C.laterMarkedPatch 1 ⊆ ⋃ i, markedCondition (S.edgeAxis i)
    (S.edgeMarker i) (S.rho i.1) Δ
  slim_smooth : ∀ i, ContDiffOn ℝ ∞ (σs i) (ball 0 (11 / 2 * (10 ^ 5 * Δ)))
  slim_mem : ∀ i, ∀ b ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)),
    σs i b ∈ C.laterMarkedPatch 2 ∩ markedCondition (S.slimAxis i)
      (S.slimMarker i) (S.rho i.1) (10 ^ 5 * Δ) ∧ S.slimKappa i (σs i b) = b
  slim_inv : ∀ i, ∀ y ∈ C.laterMarkedPatch 2 ∩ markedCondition (S.slimAxis i)
      (S.slimMarker i) (S.rho i.1) (10 ^ 5 * Δ),
    S.slimKappa i y ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
      σs i (S.slimKappa i y) = y
  slim_cover : C.laterMarkedPatch 2 ⊆ ⋃ i, markedCondition (S.slimAxis i)
    (S.slimMarker i) (S.rho i.1) (10 ^ 5 * Δ)
  later_isEmbedding : ∀ st,
    IsEmbedding (fun x : C.toChain.nativeStageMap st '' C.baseSource st =>
      C.toChain.later st x)
  edgeParent_sub : C.edgeParentSet ⊆ C.toChain.stageMap 1 ⁻¹' C.baseSet 1

theorem baseSource_eq_empty_of_isEmpty [IsEmpty S.CircleIdx] [IsEmpty S.EdgeIdx]
    [IsEmpty S.SlimIdx] (st : Fin 3) : C.baseSource st = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  fin_cases st
  · obtain ⟨j, -⟩ := Set.mem_iUnion.mp hp.1
    exact isEmptyElim j
  · obtain ⟨j, -⟩ := Set.mem_iUnion.mp hp.1
    exact isEmptyElim j
  · obtain ⟨j, -⟩ := Set.mem_iUnion.mp hp.1
    exact isEmptyElim j

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

end BasesChartRecordBody
