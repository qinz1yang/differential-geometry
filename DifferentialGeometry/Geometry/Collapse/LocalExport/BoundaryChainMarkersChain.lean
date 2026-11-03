module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainMarkersNear
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainApproximation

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem BoundarySupplyCore.markerCutoffW_val
    (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
      Λz W g δn n B oM) (m : S.MarkerIdx) (q : W.pieceInterior ⊤) :
    S.markerCutoffW m q.val = S.intCutoff (S.markerTag m) q := by
  rcases m with j | j | j
  · exact S.circleCutoffW_val j q
  · exact S.slimCutoffW_val j q
  · exact S.edgeCutoffW_val j q

namespace BoundaryStageChain

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  (C : BoundaryStageChain DP.toBoundaryAugmentedData Kj Ξ Sg eg c cw bcut bder κ)

include C in
theorem budgets :
    0 ≤ c 0 ∧ c 0 ≤ 1 / 512 ∧ 0 ≤ c 1 ∧ c 1 ≤ 1 / 512 ∧ 0 ≤ c 2 ∧ c 2 ≤ 1 / 512 ∧
      c 0 ≤ 3 * Sg 1 / 10 ∧ c 1 ≤ 3 * Sg 2 / 10 := by
  have hN := C.numbers
  have hv0 : 5 / 3 * Ξ 0 * Sg 0 < c 0 := hN.2.1
  have hc0p : 0 ≤ c 0 := by
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5 / 3) (hN.1 0).1) (hN.1 0).2.1
    linarith
  have hc1p : 0 ≤ c 1 := by
    have h := hN.2.2.2.2.2.2.1
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5 / 3) (hN.1 1).1) (hN.1 1).2.1
    nlinarith [mul_nonneg (hN.1 1).1.le hc0p]
  have hc2p : 0 ≤ c 2 := by
    have h := hN.2.2.2.2.2.2.2.2.2.2.2.1
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5 / 3) (hN.1 2).1) (hN.1 2).2.1
    nlinarith [mul_nonneg (hN.1 2).1.le hc1p]
  exact ⟨hc0p, hN.2.2.1, hc1p, hN.2.2.2.2.2.2.2.1, hc2p, hN.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hN.2.2.2.2.2.1, hN.2.2.2.2.2.2.2.2.2.2.1⟩

theorem markers_one (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) :
    (∀ (q : W.Carrier) (m : S.MarkerIdx),
      S.rho (S.markerCentre m) < S.rho q / 16 → S.markerCLM m (C.g₁ q) = 0) ∧
    ∀ (m : S.MarkerIdx) (p : W.Carrier), S.markerCutoffW m p = 0 →
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.g₁ p),
        |S.markerCLM m z| ≤ S.rho (S.markerCentre m) / 32 := by
  have hN := C.numbers
  have hc := C.budgets
  have h := markers_stage_one DP hΛ hΔ1 hΛΔ hV hβ1 hb (C.slot 0) (hN.1 0).2.1
    (hN.1 0).2.2.2.2.1 (fun p hp => C.interior_of_cutoff_zero hp) hc.1 hc.2.1
    (fun p => by rw [← C.g₁_apply_of_augmentedPlane p]; exact (C.g₁_error_lt_of_augmentedPlane p).le)
  simp only [C.g₁_apply_of_augmentedPlane]
  exact h

theorem markers_two (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) :
    (∀ (q : W.Carrier) (m : S.MarkerIdx),
      S.rho (S.markerCentre m) < S.rho q / 16 → S.markerCLM m (C.g₂ q) = 0) ∧
    ∀ (m : S.MarkerIdx) (p : W.Carrier), S.markerCutoffW m p = 0 →
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.g₂ p),
        |S.markerCLM m z| ≤ S.rho (S.markerCentre m) / 32 := by
  have hN := C.numbers
  have hc := C.budgets
  have h := markers_stage_two DP hΛ hΔ1 hΛΔ hV hβ1 hb (C.slot 0) (C.slot 1) (hN.1 0).2.1
    (hN.1 0).2.2.2.2.1 (hN.1 1).2.1 (hN.1 1).2.2.2.2.1
    (fun p hp => C.interior_of_cutoff_zero hp)
    (fun p hp => C.interior_of_cutoff_one (by rw [C.g₁_apply_of_augmentedPlane]; exact hp))
    hc.2.2.2.2.2.2.1
    (fun p => by rw [← C.g₁_apply_of_augmentedPlane p]; exact (C.g₁_error_lt_of_augmentedPlane p).le)
    hc.2.2.1 hc.2.2.2.1
    (fun p => by
      rw [← C.g₁_apply_of_augmentedPlane p, ← C.g₂_apply_of_augmentedPlane p]
      exact (C.g₂_error_lt_of_augmentedPlane p).le)
  simp only [C.g₂_apply_of_augmentedPlane, C.g₁_apply_of_augmentedPlane]
  exact ⟨h.2.1, h.2.2⟩

theorem markers_three (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) :
    (∀ (q : W.Carrier) (m : S.MarkerIdx),
      S.rho (S.markerCentre m) < S.rho q / 16 → S.markerCLM m (C.E q) = 0) ∧
    ∀ (m : S.MarkerIdx) (p : W.Carrier), S.markerCutoffW m p = 0 →
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.E p),
        |S.markerCLM m z| ≤ S.rho (S.markerCentre m) / 32 := by
  have hN := C.numbers
  have hc := C.budgets
  have h := markers_stage_three DP hΛ hΔ1 hΛΔ hV hβ1 hb (C.slot 0) (C.slot 1) (C.slot 2)
    (hN.1 0).2.1 (hN.1 0).2.2.2.2.1 (hN.1 1).2.1 (hN.1 1).2.2.2.2.1 (hN.1 2).2.1
    (hN.1 2).2.2.2.2.1
    (fun p hp => C.interior_of_cutoff_zero hp)
    (fun p hp => C.interior_of_cutoff_one (by rw [C.g₁_apply_of_augmentedPlane]; exact hp))
    (fun p hp => C.interior_of_cutoff_two (by
      rw [C.g₂_apply_of_augmentedPlane, C.g₁_apply_of_augmentedPlane]; exact hp))
    hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2
    (fun p => by rw [← C.g₁_apply_of_augmentedPlane p]; exact (C.g₁_error_lt_of_augmentedPlane p).le)
    (fun p => by
      rw [← C.g₁_apply_of_augmentedPlane p, ← C.g₂_apply_of_augmentedPlane p]
      exact (C.g₂_error_lt_of_augmentedPlane p).le)
    hc.2.2.2.2.1 hc.2.2.2.2.2.1
    (fun p => by
      rw [← C.g₁_apply_of_augmentedPlane p, ← C.g₂_apply_of_augmentedPlane p, ← C.e_apply_of_augmented_plane_model p]
      exact (C.E_error_lt p).le)
  simp only [C.e_apply_of_augmented_plane_model, C.g₂_apply_of_augmentedPlane, C.g₁_apply_of_augmentedPlane]
  exact ⟨h.2.2.1, h.2.2.2⟩

theorem markers (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) :
    (∀ (k : Fin 3) (q : W.Carrier) (m : S.MarkerIdx),
      S.rho (S.markerCentre m) < S.rho q / 16 → S.markerCLM m (C.stage k.succ q) = 0) ∧
    (∀ (k : Fin 4) (m : S.MarkerIdx) (p : W.Carrier), S.markerCutoffW m p = 0 →
      |S.markerCLM m (C.stage k p)| ≤ S.rho (S.markerCentre m) / 32) ∧
    ∀ (m : S.MarkerIdx) (p : W.Carrier), S.markerCutoffW m p = 0 →
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.E p),
        |S.markerCLM m z| ≤ S.rho (S.markerCentre m) / 32 := by
  have h1 := C.markers_one hΛ hΔ1 hΛΔ hV hβ1 hb
  have h2 := C.markers_two hΛ hΔ1 hΛΔ hV hβ1 hb
  have h3 := C.markers_three hΛ hΔ1 hΛΔ hV hβ1 hb
  refine ⟨fun k q m hm => ?_, fun k m p hζ => ?_, h3.2⟩
  · fin_cases k
    · exact h1.1 q m hm
    · exact h2.1 q m hm
    · exact h3.1 q m hm
  · fin_cases k
    · change |S.markerCLM m (S.boundaryOriginalMap p)| ≤ _
      rw [S.markerCLM_boundaryOriginalMap, hζ, mul_zero, abs_zero]
      have := S.rho_pos (S.markerCentre m)
      positivity
    · exact h1.2 m p hζ _ (right_mem_segment ℝ _ _)
    · exact h2.2 m p hζ _ (right_mem_segment ℝ _ _)
    · exact h3.2 m p hζ _ (right_mem_segment ℝ _ _)

end BoundaryStageChain

section Raw

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}

theorem edge_zm_raw (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg)
    (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1)
    (hb : 0 < b) {Kj : ℕ} {Ξ₀ cw₀ : ℝ}
    (σ₀ : BoundaryStageSlot DP.toBoundaryAugmentedData 0 Kj Ξ₀ (Sg 0) cw₀)
    (hsg₀ : 0 < Sg 0) (hsgΞ₀ : Sg 0 ≤ Ξ₀ / 10000)
    (hloc₀ : ∀ p : W.Carrier,
      S.boundaryOriginalMap p ∈ tsupport ((actualSlots S).cutoff 0) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore 0)
    {E : ℝ} (hE : 0 ≤ E) (hE512 : E ≤ 1 / 512)
    (hcum : ∀ p : W.Carrier, ‖(actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p) -
      S.boundaryOriginalMap p‖ ≤ E * S.rho p) :
    ∀ (j : S.EdgeIdx) (p : W.Carrier), S.edgeCutoffW j p = 0 →
      |S.edgeMarker j ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p))| ≤
        S.rho j.1 / 32 := fun j p hj =>
  (markers_stage_one DP hΛ hΔ1 hΛΔ hV hβ1 hb σ₀ hsg₀ hsgΞ₀ hloc₀ hE hE512 hcum).2
    (.inr (.inr j)) p hj _ (right_mem_segment ℝ _ _)

theorem slim_zm_raw (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg)
    (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (hV : 0 ≤ V) (hβ1 : 0 < β 1)
    (hb : 0 < b) {Kj : ℕ} {Ξ₀ cw₀ Ξ₁ cw₁ : ℝ}
    (σ₀ : BoundaryStageSlot DP.toBoundaryAugmentedData 0 Kj Ξ₀ (Sg 0) cw₀)
    (σ₁ : BoundaryStageSlot DP.toBoundaryAugmentedData 1 Kj Ξ₁ (Sg 1) cw₁)
    (hsg₀ : 0 < Sg 0) (hsgΞ₀ : Sg 0 ≤ Ξ₀ / 10000) (hsg₁ : 0 < Sg 1) (hsgΞ₁ : Sg 1 ≤ Ξ₁ / 10000)
    (hloc₀ : ∀ p : W.Carrier,
      S.boundaryOriginalMap p ∈ tsupport ((actualSlots S).cutoff 0) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore 0)
    (hloc₁ : ∀ p : W.Carrier,
      (actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p) ∈
        tsupport ((actualSlots S).cutoff 1) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore 1)
    {e₁ : ℝ} (he₁ : e₁ ≤ 3 * Sg 1 / 10)
    (herr₁ : ∀ p : W.Carrier, ‖(actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p) -
      S.boundaryOriginalMap p‖ ≤ e₁ * S.rho p)
    {E : ℝ} (hE : 0 ≤ E) (hE512 : E ≤ 1 / 512)
    (hcum : ∀ p : W.Carrier, ‖(actualSlots S).adjust 1 σ₁.map
      ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p)) -
        S.boundaryOriginalMap p‖ ≤ E * S.rho p) :
    ∀ (j : S.SlimIdx) (p : W.Carrier), S.slimCutoffW j p = 0 →
      |S.slimMarker j ((actualSlots S).adjust 1 σ₁.map
        ((actualSlots S).adjust 0 σ₀.map (S.boundaryOriginalMap p)))| ≤
        S.rho j.1 / 32 := fun j p hj =>
  (markers_stage_two DP hΛ hΔ1 hΛΔ hV hβ1 hb σ₀ σ₁ hsg₀ hsgΞ₀ hsg₁ hsgΞ₁ hloc₀ hloc₁ he₁
    herr₁ hE hE512 hcum).2.2 (.inr (.inl j)) p hj _ (right_mem_segment ℝ _ _)

end Raw

end DifferentialGeometry.Geometry.Collapse
