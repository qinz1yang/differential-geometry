module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesLocalization
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageSubmersion

@[expose] public section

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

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

theorem circleKappa_boundaryOriginalMap (j : S.CircleIdx) (q : W.pieceInterior ⊤) :
    S.circleKappa j (S.boundaryOriginalMap q.val) =
      S.circleCutoffW j q.val • S.circleEta j.1 q := by
  have hr := S.rho_pos j.1
  change (S.rho j.1)⁻¹ • S.circleVector j (S.boundaryOriginalMap q.val) = _
  rw [(S.circleBlock_boundaryOriginalMap j q.val).1, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ hr.ne', one_mul, S.circleEta_eq_circleCoordW]

end BoundarySupplyCore

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem c_two_le : c 2 ≤ 1 / 512 :=
  C.toChain.numbers.2.2.2.2.2.2.2.2.2.2.2.2.1

include C in
theorem err_le (m : S.MarkerIdx) {p : W.Carrier}
    (hζ : 0 < S.markerCutoffW m p) :
    ‖C.toChain.E p - S.boundaryOriginalMap p‖ ≤ S.rho (S.markerCentre m) / 400 := by
  obtain ⟨hΛ, -, -, -, -, hV, hβ1, hb, -, hΔ1, hLΛ, -⟩ := C.std
  have hcomp := S.marker_scale_comparable hΛ hΔ1 hLΛ hV hβ1 hb m p hζ
  have h : ‖C.toChain.E p - S.boundaryOriginalMap p‖ < c 2 * S.rho p :=
    C.stage_error_lt 2 p
  have hc0 : 0 < c 2 := by
    have h' : 0 < c 2 * S.rho p := lt_of_le_of_lt (norm_nonneg _) h
    exact (mul_pos_iff_of_pos_right (S.rho_pos p)).mp h'
  have hρm := S.rho_pos (S.markerCentre m).val
  have h1 : c 2 * S.rho p ≤ c 2 * (5 / 4 * S.rho (S.markerCentre m)) :=
    mul_le_mul_of_nonneg_left hcomp.2 hc0.le
  have h2 : c 2 * (5 / 4 * S.rho (S.markerCentre m)) ≤
      1 / 512 * (5 / 4 * S.rho (S.markerCentre m)) :=
    mul_le_mul_of_nonneg_right C.c_two_le (by positivity)
  linarith only [h, h1, h2, hρm]

include C in
theorem marker_pos (m : S.MarkerIdx) {p : W.Carrier}
    (h : 9 / 10 * S.rho (S.markerCentre m) < S.markerCLM m (C.toChain.E p)) :
    0 < S.markerCutoffW m p := by
  obtain ⟨hΛ, hΔ, -, -, -, hV, hβ1, hb, -, hΔ1, hLΛ, -⟩ := C.std
  by_contra hn
  have h0 : S.markerCutoffW m p = 0 :=
    le_antisymm (not_lt.mp hn) (S.markerCutoffW_nonneg hΔ m p)
  have ham := (C.toChain.markers hΛ hΔ1 hLΛ hV hβ1 hb).2.1 3 m p h0
  have hρ := S.rho_pos (S.markerCentre m).val
  have hv : S.markerCLM m (C.toChain.E p) ≤ S.rho (S.markerCentre m) / 32 :=
    (le_abs_self _).trans ham
  linarith only [h, hv, hρ]

include C in
theorem circle_loc (j : S.CircleIdx) {p : W.Carrier}
    (hp : C.toChain.stageMap 0 p ∈
      ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧
      (letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1) ∧
      ‖S.circleEta j.1 q‖ < 401 / 100 := by
  have hE : C.toChain.stageMap 0 p = C.toChain.E p :=
    DifferentialGeometry.Geometry.Collapse.stageProj_zero S (C.toChain.E p)
  have hp := hE ▸ hp
  have hζ : 0 < S.markerCutoffW (Sum.inl j) p := C.marker_pos (Sum.inl j) hp.1
  have herr := C.err_le (Sum.inl j) hζ
  obtain ⟨q, rfl⟩ := S.interior_of_markerCutoffW_pos (Sum.inl j) hζ
  have hζ' : 0 < S.circleCutoffW j q.val := hζ
  have hR := S.rho_pos j.1
  have hkF := S.circleKappa_boundaryOriginalMap j q
  have hzk : ‖S.circleKappa j (S.boundaryOriginalMap q.val)‖ =
      S.circleCutoffW j q.val * ‖S.circleEta j.1 q‖ := by
    rw [hkF, norm_smul, Real.norm_eq_abs, abs_of_pos hζ']
  have hzv : S.circleMarker j (S.boundaryOriginalMap q.val) =
      S.rho j.1 * S.circleCutoffW j q.val :=
    (S.circleBlock_boundaryOriginalMap j q.val).2
  have hv1 : ‖(S.circleMarker j :
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ)‖ ≤ 1 :=
    norm_blockMarkerCLM_le _
  obtain ⟨-, ha⟩ := loc_of_piece hR le_rfl (S.norm_circleKappa_le j) hv1 herr hzv hzk hp
  refine ⟨q, rfl, ?_, by linarith only [ha]⟩
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hpos : 0 < S.family.circle.cutoff j.1 q := by
    rw [← S.circleCutoffW_val]; exact hζ'
  exact mem_ball.mp (S.family.circle.tsupport_subset_ball j.1 hj
    (subset_tsupport _ hpos.ne'))

include C in
theorem circle_orig_piece (j : S.CircleIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ ≤ 7 / 2) :
    C.toChain.stageMap 0 q.val ∈
      ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1 := by
  obtain ⟨-, hΔ, -⟩ := C.std
  have hone : S.circleCutoffW j q.val = 1 :=
    S.markerCutoffW_eq_one_of_core7 hΔ (Sum.inl j) ⟨hq, hη.trans (by norm_num)⟩
  have hζ : 0 < S.markerCutoffW (Sum.inl j) q.val := by
    change 0 < S.circleCutoffW j q.val
    rw [hone]; exact one_pos
  have herr := C.err_le (Sum.inl j) hζ
  have hR := S.rho_pos j.1
  have hzk : ‖S.circleKappa j (S.boundaryOriginalMap q.val)‖ =
      1 * ‖S.circleEta j.1 q‖ := by
    rw [S.circleKappa_boundaryOriginalMap j q, hone, one_smul, one_mul]
  have hzv : S.circleMarker j (S.boundaryOriginalMap q.val) = S.rho j.1 * 1 := by
    rw [(S.circleBlock_boundaryOriginalMap j q.val).2, hone]
  have hv1 : ‖(S.circleMarker j :
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ)‖ ≤ 1 :=
    norm_blockMarkerCLM_le _
  have hE : C.toChain.stageMap 0 q.val = C.toChain.E q.val :=
    DifferentialGeometry.Geometry.Collapse.stageProj_zero S (C.toChain.E q.val)
  rw [hE]
  exact piece_of_orig hR le_rfl (S.norm_circleKappa_le j) hv1 herr hzv hzk
    (by linarith only [hη])

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
