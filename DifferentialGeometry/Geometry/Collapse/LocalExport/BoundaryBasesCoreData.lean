module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesLocalizationEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesLocalizationSlim
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageRank

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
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

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem edge_loc (j : S.EdgeIdx) {p : W.Carrier}
    (hp : C.toChain.stageMap 1 p ∈ ratioPiece (S.edgeKappa j) (S.edgeMarker j)
      (S.rho j.1) Δ) (hT : C.toChain.heightRatio p ≤ 4 * Δ) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧
      (letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1) ∧
      |S.edgeEta j.1 q| < 401 / 100 * Δ ∧ S.edgeHeightRaw q < 401 / 100 * Δ := by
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
    constructor
    · simpa only [hm] using h1
    · simpa only [hm, hk] using h2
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
  have hη8 : |S.edgeEta j.1 q| < 8 * Δ :=
    ha.trans_le (mul_le_mul_of_nonneg_right (by norm_num : (401 / 100 : ℝ) ≤ 8) hΔ.le)
  have hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1 := by
    let _ := inducedMetricSpace S.completion.metric
    let _ := S.completion.complete
    have hpos : 0 < S.family.edgeB.cutoff j.1 q := by
      rw [← S.edgeCutoffW_val]; exact hζ'
    obtain ⟨-, hball, -, -⟩ := S.family.edgeB.mem_of_cutoff_ne_zero hΔ hpos.ne'
    have hh := (inv_mul_lt_iff₀ hR).mp hball
    simpa only [mul_comm] using hh
  exact ⟨q, rfl, hd, ha, C.edge_height_loc j hd hη8 hζ97 hT⟩

include C in
theorem edge_orig_piece (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| ≤ 7 / 2 * Δ) (hh : S.edgeHeightRaw q ≤ 7 * Δ) :
    C.toChain.stageMap 1 q.val ∈ ratioPiece (S.edgeKappa j) (S.edgeMarker j)
      (S.rho j.1) Δ := by
  obtain ⟨-, hΔ, -, -, -, -, -, -, -, hΔ1, -⟩ := C.std
  have hone : S.edgeCutoffW j q.val = 1 :=
    S.markerCutoffW_eq_one_of_core7 hΔ (Sum.inr (Sum.inr j))
      ⟨hq, by nlinarith only [hη, hΔ], hh⟩
  have hζ : 0 < S.markerCutoffW (Sum.inr (Sum.inr j)) q.val := by
    change 0 < S.edgeCutoffW j q.val
    rw [hone]; exact one_pos
  have herr := C.err_le (Sum.inr (Sum.inr j)) hζ
  have hR := S.rho_pos j.1
  have hzk : ‖S.edgeKappa j (S.boundaryOriginalMap q.val)‖ =
      1 * |S.edgeEta j.1 q| := by
    rw [S.edgeKappa_boundaryOriginalMap j q, hone, one_mul, Real.norm_eq_abs, one_mul]
  have hzv : S.edgeMarker j (S.boundaryOriginalMap q.val) = S.rho j.1 * 1 := by
    rw [(S.edgeBlock_boundaryOriginalMap j q.val).2, hone]
  have hv1 : ‖(S.edgeMarker j :
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ)‖ ≤ 1 :=
    norm_blockMarkerCLM_le _
  have hy := piece_of_orig hR hΔ1 (S.norm_edgeKappa_le j) hv1 herr hzv hzk hη
  obtain ⟨h1, h2⟩ := hy
  have hm : S.edgeMarker j ((actualSlots S).stageProj 1 (C.toChain.E q.val)) =
      S.edgeMarker j (C.toChain.E q.val) :=
    marker_stageProj_own (Sum.inr (Sum.inr j)) (C.toChain.E q.val)
  have hk : S.edgeKappa j ((actualSlots S).stageProj 1 (C.toChain.E q.val)) =
      S.edgeKappa j (C.toChain.E q.val) := edgeKappa_stageProj j _
  change 9 / 10 * S.rho j.1 < S.edgeMarker j
      ((actualSlots S).stageProj 1 (C.toChain.E q.val)) ∧
    S.rho j.1 * ‖S.edgeKappa j ((actualSlots S).stageProj 1 (C.toChain.E q.val))‖ <
      39 / 10 * Δ * S.edgeMarker j
        ((actualSlots S).stageProj 1 (C.toChain.E q.val))
  rw [hm, hk]
  exact ⟨h1, h2⟩

include C in
theorem edge_orig_height {q : W.pieceInterior ⊤}
    (hh : S.edgeHeightRaw q ≤ 7 / 2 * Δ) : C.toChain.heightRatio q.val < 4 * Δ := by
  obtain ⟨-, hΔ, -, -, -, -, -, -, -, hΔ1, -⟩ := C.std
  have hρq := S.rho_pos q.val
  have hc0 : c 0 ≤ 1 / 512 := C.toChain.numbers.2.2.1
  have hc2 := C.c_two_le
  obtain ⟨-, hsd, hspos⟩ := C.scale_pos q.val
  have hsρ : (1 - c 0) * S.rho q.val < C.toChain.scale q.val := by
    have := (abs_lt.mp hsd).1
    linarith only [this]
  have hAF := C.stage_error_lt 2 q.val
  have hAerr : |C.toChain.height q.val - S.heightCoord (S.boundaryOriginalMap q.val)| <
      c 2 * S.rho q.val := by
    have h1 := S.abs_heightFun_le (C.toChain.E q.val - S.boundaryOriginalMap q.val)
    rw [map_sub] at h1
    exact h1.trans_lt hAF
  have hA := (abs_lt.mp hAerr).2
  have hAP := S.heightCoord_boundaryOriginalMap_le q
  have hF : S.edgeSmoothing q ≤ 7 / 2 * Δ * S.rho q.val := by
    have h := hh
    rw [S.edgeHeightRaw_eq, div_le_iff₀ hρq] at h
    exact h
  have h1 : c 2 * S.rho q.val ≤ 1 / 512 * S.rho q.val :=
    mul_le_mul_of_nonneg_right hc2 hρq.le
  have h2 : Δ * (c 0 * S.rho q.val) ≤ Δ * (1 / 512 * S.rho q.val) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc0 hρq.le) hΔ.le
  have h3 : 4 * Δ * ((1 - c 0) * S.rho q.val) < 4 * Δ * C.toChain.scale q.val :=
    mul_lt_mul_of_pos_left hsρ (by positivity)
  have h4 : S.rho q.val ≤ Δ * S.rho q.val := by nlinarith only [hΔ1, hρq]
  have hlt : C.toChain.height q.val < 4 * Δ * C.toChain.scale q.val := by
    nlinarith only [hA, hAP, hF, h1, h2, h3, h4, hΔ, hρq]
  change C.toChain.height q.val / C.toChain.scale q.val < 4 * Δ
  rwa [div_lt_iff₀ hspos]

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

end

end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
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

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def circleRatioSet : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  ⋃ j : S.CircleIdx,
    ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1

def edgeRatioSet : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  ⋃ j : S.EdgeIdx,
    ratioPiece (S.edgeKappa j) (S.edgeMarker j) (S.rho j.1) Δ

def slimRatioSet : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  ⋃ j : S.SlimIdx,
    ratioPiece (S.slimKappa j) (S.slimMarker j) (S.rho j.1) (10 ^ 5 * Δ)

def ratioSet : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  ![S.circleRatioSet, S.edgeRatioSet, S.slimRatioSet]

theorem isOpen_ratioSet (st : Fin 3) : IsOpen (S.ratioSet st) := by
  fin_cases st
  · exact isOpen_iUnion fun j => isOpen_ratioPiece _ _ _ _
  · exact isOpen_iUnion fun j => isOpen_ratioPiece _ _ _ _
  · exact isOpen_iUnion fun j => isOpen_ratioPiece _ _ _ _

end BoundarySupplyCore

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

def baseSource (st : Fin 3) : Set W.Carrier :=
  {p | C.toChain.stageMap st p ∈ S.ratioSet st ∧
    (st = 1 → C.toChain.heightRatio p ≤ 4 * Δ)}

def baseSet (st : Fin 3) :
    Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  C.toChain.stageMap st '' C.baseSource st

include C in
theorem baseSource_zero_eq : C.baseSource 0 = C.toChain.stageMap 0 ⁻¹' S.ratioSet 0 := by
  ext p
  simp [baseSource]

include C in
theorem baseSource_two_eq : C.baseSource 2 = C.toChain.stageMap 2 ⁻¹' S.ratioSet 2 := by
  ext p
  simp [baseSource]

include C in
theorem baseSource_one_eq : C.baseSource 1 =
    C.toChain.stageMap 1 ⁻¹' S.ratioSet 1 ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} := by
  ext p
  simp [baseSource]

include C in
theorem baseSource_eq_preimage {st : Fin 3} (hst : st ≠ 1) :
    C.baseSource st = C.toChain.stageMap st ⁻¹' C.baseSet st := by
  ext p
  constructor
  · intro hp
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p', hp', hfp⟩
    refine ⟨?_, fun h => absurd h hst⟩
    rw [← hfp]
    exact hp'.1

include C in
theorem baseSource_one_eq_preimage : C.baseSource 1 =
    C.toChain.stageMap 1 ⁻¹' C.baseSet 1 ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} := by
  ext p
  constructor
  · intro hp
    exact ⟨⟨p, hp, rfl⟩, hp.2 rfl⟩
  · rintro ⟨⟨p', hp', hfp⟩, hT⟩
    refine ⟨?_, fun _ => hT⟩
    rw [← hfp]
    exact hp'.1

include C in
theorem circle_source_loc {p : W.Carrier} (hp : p ∈ C.baseSource 0) :
    ∃ (j : S.CircleIdx) (q : W.pieceInterior ⊤), q.val = p ∧
      (letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1) ∧
      ‖S.circleEta j.1 q‖ < 401 / 100 := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨q, hq, hd, hη⟩ := C.circle_loc j hj
  exact ⟨j, q, hq, hd, hη⟩

include C in
theorem slim_source_loc {p : W.Carrier} (hp : p ∈ C.baseSource 2) :
    ∃ (j : S.SlimIdx) (q : W.pieceInterior ⊤), q.val = p ∧
      (letI := inducedMetricSpace S.completion.metric;
        dist q j.1 < 1000000 * Δ * S.rho j.1) ∧
      |S.slimEta j.1 q| < 401 / 100 * (10 ^ 5 * Δ) := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨q, hq, hd, hη⟩ := C.slim_loc j hj
  exact ⟨j, q, hq, hd, hη⟩

include C in
theorem edge_source_loc {p : W.Carrier} (hp : p ∈ C.baseSource 1) :
    ∃ (j : S.EdgeIdx) (q : W.pieceInterior ⊤), q.val = p ∧
      (letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1) ∧
      |S.edgeEta j.1 q| < 401 / 100 * Δ ∧ S.edgeHeightRaw q < 401 / 100 * Δ := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨q, hq, hd, hη, ht⟩ := C.edge_loc j hj (hp.2 rfl)
  exact ⟨j, q, hq, hd, hη, ht⟩

include C in
theorem baseSource_plateau (st : Fin 3) {p : W.Carrier} (hp : p ∈ C.baseSource st) :
    (actualSlots S).cutoff st (C.toChain.stage st.castSucc p) = 1 := by
  obtain ⟨-, hΔ, -⟩ := C.std
  fin_cases st
  · obtain ⟨j, q, rfl, hd, hη⟩ := C.circle_source_loc hp
    exact C.circle_plateau_cutoff j hd (by linarith)
  · obtain ⟨j, q, rfl, hd, hη, ht⟩ := C.edge_source_loc hp
    exact C.edge_plateau_cutoff j hd (by linarith) (by linarith)
  · obtain ⟨j, q, rfl, hd, hη⟩ := C.slim_source_loc hp
    exact C.slim_plateau_cutoff j hd (by linarith)

include C in
theorem baseSet_eq_later_native (st : Fin 3) :
    C.baseSet st = C.toChain.later st ''
      (C.toChain.nativeStageMap st '' C.baseSource st) := by
  rw [Set.image_image]
  exact Set.image_congr fun p _ => C.toChain.factor st p

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
