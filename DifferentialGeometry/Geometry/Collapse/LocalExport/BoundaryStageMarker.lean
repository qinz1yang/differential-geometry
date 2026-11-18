module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryMarkerContribution
public import DifferentialGeometry.Geometry.Collapse.BoundaryRigidityChain
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorSlotsProjection
public import DifferentialGeometry.Geometry.Metric.CloudManifoldAdjustment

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

namespace BoundaryStageSlot

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Γc Γe Γs ec ee es : ℝ} {Sg : Fin 3 → ℝ} {Kj : ℕ}

theorem stage_marker (hc : BoundaryEnhancedPlaneSpec D.circle Γc (Sg 0) ec)
    (he : BoundaryEnhancedPlaneSpec D.edge Γe (Sg 1) ee)
    (hs : BoundaryEnhancedPlaneSpec D.slim Γs (Sg 2) es) (hθ : θ < 1 / 100)
    {st : Fin 3} {Ξs cws : ℝ} (sl : BoundaryStageSlot D st Kj Ξs (Sg st) cws)
    (hSgΞ : Sg st ≤ Ξs / 10000) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) {i : Fin S.boundaryCollar.cusp.count}
    {p : W.Carrier} (hp : p ∈ S.boundaryCollar.toBoundaryCollar.safeBand i)
    (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (hloc : z ∈ tsupport (Φ.cutoff st) →
      Φ.stageProj st (S.boundaryOriginalMap p) ∈ Φ.stageCloud st)
    (hz : ‖z - S.boundaryOriginalMap p‖ < Sg st * S.rho p)
    (hz1 : S.boundaryMarkerCLM i z = 1) :
    S.boundaryMarkerCLM i (Φ.adjust st sl.map z) = 1 := by
  cases sl with
  | inactive hcore henl =>
    have hid : Φ.adjust st (BoundaryStageSlot.map (.inactive hcore henl :
        BoundaryStageSlot D st Kj Ξs (Sg st) cws)) = id := Φ.adjust_id st
    rw [hid]
    exact hz1
  | active O =>
    have hmap : Φ.adjust st (BoundaryStageSlot.map (.active O :
        BoundaryStageSlot D st Kj Ξs (Sg st) cws)) =
        adjustmentMap (Φ.stageQ st) (fun y => (Φ.stageQ st).starProjection (O.ambient y))
          (Φ.cutoff st) := rfl
    rw [hmap]
    have hπ := Φ.starProjection_stageQ st
    have hℓx : S.scaleMarker (Φ.stageProj st (S.boundaryOriginalMap p)) = S.rho p := by
      rw [Φ.scaleMarker_stageProj (D.scale_kept hc he hs st)]
      exact S.scaleMarker_boundaryOriginalMap p
    have hℓS : ∀ y ∈ Φ.stageCloud st, 0 ≤ S.scaleMarker y := fun y hy => by
      have h1 := D.stageRadius_eq hc he hs st 1 hy
      unfold BoundaryAugmentedData.stageRadius at h1
      rw [one_mul, one_mul] at h1
      rw [← h1]
      exact (S.rho_pos _).le
    have hℓlip : ∀ x ∈ Φ.stageCloud st, ∀ y ∈ Φ.stageCloud st,
        |S.scaleMarker y - S.scaleMarker x| ≤ dist y x := fun x _ y _ => by
      rw [← map_sub, dist_eq_norm, ← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_blockMarkerCLM_le _))
    have hne : S.boundaryCollar.toBoundaryCollar.block i p ≠ 0 := fun h0 => by
      have h1 := S.boundaryCollar.toBoundaryCollar.block_eq_of_mem_safeBand i hp
      rw [h0] at h1
      exact zero_ne_one (congrArg Prod.snd h1)
    have hρp : S.rho p < rd := S.toBoundarySupplyCore.rho_lt_of_mem_tsupport_block hrd hprem
      (i := i) (subset_tsupport (S.boundaryCollar.toBoundaryCollar.block i)
        (Function.mem_support.mpr hne))
    exact CloudManifold.adjustmentMap_marker_eq_one
      (H := BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) O (Φ.stageQ st)
      (Φ.stageProj st) (fun v => DFunLike.congr_fun hπ v) (Φ.cutoff st)
      (S.boundaryMarkerCLM i) (Φ.orthogonal_stageQ_le_ker_marker st i)
      (fun y => S.scaleMarker y) hℓlip hℓS hSgΞ
      (fun y hy => D.stageRadius_eq hc he hs st _ hy) (S.boundaryOriginalMap p) z hℓx hloc hz
      (fun y hy hd => D.contributor_boundary_marker hc he hs hθ hrd hrd4 hprem hΛ hΔ hΛΔ st hp
        hy (by linarith)) hz1

end BoundaryStageSlot

namespace BoundaryStageChain

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) {Γc Γe Γs ec ee es : ℝ}

include C in
theorem stage_boundaryMarker_eq_one
    (hcore : ∀ st, ⋃ m ∈ {m : S.MarkerIdx | S.markerStage m = st},
      S.markerCore7 m ⊆ Φ.stageCore st)
    (hc : BoundaryEnhancedPlaneSpec D.circle Γc (Sg 0) ec)
    (he : BoundaryEnhancedPlaneSpec D.edge Γe (Sg 1) ee)
    (hs : BoundaryEnhancedPlaneSpec D.slim Γs (Sg 2) es) (hθ : θ < 1 / 100) {rd : ℝ}
    (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) :
    ∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count),
      ∀ p ∈ S.boundaryCollar.toBoundaryCollar.safeBand i,
        (augmentedBoundaryCoord i (C.stage k p)).2 = 1 := by
  intro k i p hp
  obtain ⟨hj, -, -, -, -, hc01, -, -, -, -, hc12, -, -, -⟩ := C.numbers
  obtain ⟨-, hS0, -, -, hSΞ0, -⟩ := hj 0
  obtain ⟨-, hS1, -, -, hSΞ1, -⟩ := hj 1
  obtain ⟨-, hS2, -, -, hSΞ2, -⟩ := hj 2
  have hψ0 := C.cutoff_bindings.1.2.1
  have hψ1 := C.cutoff_bindings.2.1.2.1
  have hψ2 := C.cutoff_bindings.2.2.2.1
  have hρ := S.rho_pos p
  obtain ⟨he0, he1, -, -⟩ := C.chain_steps hcore hc he hs hrd hprem hΛ hΔ hΛΔ i p
  have hz0 : ‖S.boundaryOriginalMap p - S.boundaryOriginalMap p‖ < Sg 0 * S.rho p := by
    rw [sub_self, norm_zero]
    exact mul_pos hS0 hρ
  have hz1 : ‖C.g₁ p - S.boundaryOriginalMap p‖ < Sg 1 * S.rho p := by
    have h3 : c 0 * S.rho p < Sg 1 * S.rho p :=
      mul_lt_mul_of_pos_right (by linarith only [hc01, hS1]) hρ
    exact he0.trans h3
  have hz2 : ‖C.g₂ p - S.boundaryOriginalMap p‖ < Sg 2 * S.rho p := by
    have h3 : c 1 * S.rho p < Sg 2 * S.rho p :=
      mul_lt_mul_of_pos_right (by linarith only [hc12, hS2]) hρ
    exact he1.trans h3
  have hv0 : S.boundaryMarkerCLM i (S.boundaryOriginalMap p) = 1 := by
    change (S.boundaryOriginalMap p (Sum.inr i)).snd = 1
    rw [BoundarySupplyCore.boundaryOriginalMap_boundary_block, planeBlockEmbed_snd,
      S.boundaryCollar.toBoundaryCollar.block_eq_of_mem_safeBand i hp]
  have hv1 : S.boundaryMarkerCLM i (C.g₁ p) = 1 :=
    (C.slot 0).stage_marker hc he hs hθ hSΞ0 hrd hrd4 hprem hΛ hΔ hΛΔ hp
      (S.boundaryOriginalMap p) (C.stageCloud_zero_of_tsupport hcore p) hz0 hv0
  have hv2 : S.boundaryMarkerCLM i (C.g₂ p) = 1 :=
    (C.slot 1).stage_marker hc he hs hθ hSΞ1 hrd hrd4 hprem hΛ hΔ hΛΔ hp
      (C.g₁ p) (C.stageCloud_one_of_tsupport hcore p) hz1 hv1
  have hv3 : S.boundaryMarkerCLM i (C.E p) = 1 :=
    (C.slot 2).stage_marker hc he hs hθ hSΞ2 hrd hrd4 hprem hΛ hΔ hΛΔ hp
      (C.g₂ p) (C.stageCloud_two_of_tsupport hcore p) hz2 hv2
  fin_cases k
  · exact hv0
  · exact hv1
  · exact hv2
  · exact hv3

include C in
theorem stage_three_boundaryMarker_eq_one
    (hcore : ∀ st, ⋃ m ∈ {m : S.MarkerIdx | S.markerStage m = st},
      S.markerCore7 m ⊆ Φ.stageCore st)
    (hc : BoundaryEnhancedPlaneSpec D.circle Γc (Sg 0) ec)
    (he : BoundaryEnhancedPlaneSpec D.edge Γe (Sg 1) ee)
    (hs : BoundaryEnhancedPlaneSpec D.slim Γs (Sg 2) es) (hθ : θ < 1 / 100) {rd : ℝ}
    (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) (i : Fin S.boundaryCollar.cusp.count) :
    ∀ p ∈ S.boundaryCollar.toBoundaryCollar.safeBand i,
      (augmentedBoundaryCoord i (C.E p)).2 = 1 :=
  C.stage_boundaryMarker_eq_one hcore hc he hs hθ hrd hrd4 hprem hΛ hΔ hΛΔ 3 i

include C in
theorem block_norm
    (hcore : ∀ st, ⋃ m ∈ {m : S.MarkerIdx | S.markerStage m = st},
      S.markerCore7 m ⊆ Φ.stageCore st)
    (hc : BoundaryEnhancedPlaneSpec D.circle Γc (Sg 0) ec)
    (he : BoundaryEnhancedPlaneSpec D.edge Γe (Sg 1) ee)
    (hs : BoundaryEnhancedPlaneSpec D.slim Γs (Sg 2) es) {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) :
    ∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ‖S.boundaryBlockCLM i (C.stage k p - S.boundaryOriginalMap p)‖ < 20 * c 2 * rd := by
  intro k i p
  obtain ⟨hj, h0, -, -, -, -, h1, -, -, -, -, h2, -, -⟩ := C.numbers
  obtain ⟨hΞ0, hS0, -⟩ := hj 0
  obtain ⟨hΞ1, hS1, -⟩ := hj 1
  obtain ⟨hΞ2, hS2, -⟩ := hj 2
  have hc0 : 0 < c 0 := by
    have := mul_pos hΞ0 hS0
    linarith only [this, h0]
  have hc01 : c 0 ≤ c 1 := by
    have h3 := mul_nonneg hΞ1.le hc0.le
    have h4 := (mul_pos hΞ1 hS1).le
    linarith only [h1, h3, h4, hc0]
  have hc12 : c 1 ≤ c 2 := by
    have h3 := mul_nonneg hΞ2.le (hc0.trans_le hc01).le
    have h4 := (mul_pos hΞ2 hS2).le
    linarith only [h2, h3, h4, hc0, hc01]
  have hc2 : 0 < c 2 := hc0.trans_le (hc01.trans hc12)
  have hpos : 0 < 20 * c 2 * rd := by positivity
  have hρp := S.rho_pos p
  obtain ⟨he0, he1, he2, hiso⟩ := C.chain_steps hcore hc he hs hrd hprem hΛ hΔ hΛΔ i p
  by_cases hρ : 20 * rd < S.rho p
  · have hJ0 := S.boundaryBlock_original_eq_zero hrd hprem i (p := p)
      (by linarith only [hρ, hrd])
    obtain ⟨hJ1, hJ2, hJ3⟩ := hiso hρ
    have hk : S.boundaryBlockCLM i (C.stage k p) = 0 := by
      fin_cases k
      · exact hJ0
      · exact hJ1
      · exact hJ2
      · exact hJ3
    rw [map_sub, hk, hJ0, sub_zero, norm_zero]
    exact hpos
  · have hle : S.rho p ≤ 20 * rd := not_lt.mp hρ
    have hm : c 2 * S.rho p ≤ c 2 * (20 * rd) := mul_le_mul_of_nonneg_left hle hc2.le
    rw [← mul_assoc, mul_comm (c 2) 20] at hm
    have hm0 : c 0 * S.rho p ≤ c 2 * S.rho p :=
      mul_le_mul_of_nonneg_right (hc01.trans hc12) hρp.le
    have hm1 : c 1 * S.rho p ≤ c 2 * S.rho p := mul_le_mul_of_nonneg_right hc12 hρp.le
    have hd : ‖C.stage k p - S.boundaryOriginalMap p‖ < 20 * c 2 * rd := by
      fin_cases k
      · change ‖S.boundaryOriginalMap p - S.boundaryOriginalMap p‖ < 20 * c 2 * rd
        rw [sub_self, norm_zero]
        exact hpos
      · change ‖C.g₁ p - S.boundaryOriginalMap p‖ < 20 * c 2 * rd
        exact (he0.trans_le hm0).trans_le hm
      · change ‖C.g₂ p - S.boundaryOriginalMap p‖ < 20 * c 2 * rd
        exact (he1.trans_le hm1).trans_le hm
      · change ‖C.E p - S.boundaryOriginalMap p‖ < 20 * c 2 * rd
        exact he2.trans_le hm
    have hn := PiLp.norm_apply_le (C.stage k p - S.boundaryOriginalMap p) (Sum.inr i)
    exact lt_of_le_of_lt hn hd

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse
