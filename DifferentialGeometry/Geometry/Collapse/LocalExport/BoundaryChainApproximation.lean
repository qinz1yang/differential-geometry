module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainSmooth
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorSlotsProjection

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

private theorem norm_adjust_sub_self_V2_BAUGD {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S}
    {D : BoundaryAugmentedData S Φ} {st : Fin 3} {Kj : ℕ} {Ξ sg cw : ℝ}
    (σ : BoundaryStageSlot D st Kj Ξ sg cw)
    {a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (ha : a ∉ tsupport (Φ.cutoff st)) : ‖Φ.adjust st σ.map a - a‖ = 0 := by
  rw [adjust_eq_of_notMem st σ.map ha, sub_self, norm_zero]

private theorem norm_adjust_sub_self_add_V2_BAUGD {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S}
    {D : BoundaryAugmentedData S Φ} {st : Fin 3} {Kj : ℕ} {Ξ sg cw : ℝ}
    (σ : BoundaryStageSlot D st Kj Ξ sg cw)
    {a c : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (ha : a ∉ tsupport (Φ.cutoff st)) :
    ‖Φ.adjust st σ.map a - a + (a - c)‖ = ‖a - c‖ := by
  rw [adjust_eq_of_notMem st σ.map ha, sub_self, zero_add]

private theorem adjust_sub_le_stageProj_V2_BAUGD {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S}
    {D : BoundaryAugmentedData S Φ} {st : Fin 3} {Kj : ℕ} {Ξ sg cw : ℝ}
    (σ : BoundaryStageSlot D st Kj Ξ sg cw)
    {z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hx : Φ.stageProj st z ∈ Φ.stageCloud st)
    (hr : 0 < D.stageRadius st sg (Φ.stageProj st z))
    (hψ : Φ.cutoff st z ∈ Icc (0 : ℝ) 1) :
    ‖Φ.adjust st σ.map z - z‖ ≤ Ξ * D.stageRadius st sg (Φ.stageProj st z) := by
  have hz : ‖Φ.stageProj st z - Φ.stageProj st z‖ < D.stageRadius st sg (Φ.stageProj st z) := by
    rw [sub_self, norm_zero]
    exact hr
  have h := adjust_sub_le σ hx rfl hz hψ
  rwa [sub_self, norm_zero, add_zero] at h

private theorem adjust_contDiffAt_of_stageProj_V2_BAUGD {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S}
    {D : BoundaryAugmentedData S Φ} {st : Fin 3} {Kj : ℕ} {Ξ sg cw : ℝ}
    (σ : BoundaryStageSlot D st Kj Ξ sg cw)
    {z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hx : Φ.stageProj st z ∈ Φ.stageCloud st)
    (hr : 0 < D.stageRadius st sg (Φ.stageProj st z))
    (hψ : ContDiffAt ℝ ∞ (Φ.cutoff st) z) : ContDiffAt ℝ ∞ (Φ.adjust st σ.map) z := by
  refine adjust_contDiffAt σ hx rfl ?_ hψ
  rw [sub_self, norm_zero]
  exact hr

theorem stageRadius_bounds {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
    (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg) {st : Fin 3} {sg : ℝ}
    (hsg : 0 ≤ sg) {q : W.pieceInterior ⊤} (hq : q ∈ (actualSlots S).stageCore st) :
    3 / 5 * (sg * S.rho q) ≤
        DP.stageRadius st sg ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) ∧
      DP.stageRadius st sg ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) ≤
        5 / 3 * (sg * S.rho q) := by
  have hx : (actualSlots S).stageProj st (S.boundaryOriginalMap q.val) ∈
      (actualSlots S).stageCloudEnlarged st := ⟨q, DP.cloud_subset st hq, rfl⟩
  have hsel := stageSel_spec DP.toBoundaryAugmentedData st _ hx
  have h1 := DP.preimage_comparable st _ hx q _ rfl hsel
  have h2 := DP.preimage_comparable st _ hx _ q hsel rfl
  change 3 / 5 * (sg * S.rho q) ≤ sg * S.rho (DP.stageSel st _) ∧
    sg * S.rho (DP.stageSel st _) ≤ 5 / 3 * (sg * S.rho q)
  constructor
  · calc 3 / 5 * (sg * S.rho q) = (3 / 5 * sg) * S.rho q := by ring
      _ ≤ (3 / 5 * sg) * (5 / 3 * S.rho (DP.stageSel st _)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) hsg)
      _ = sg * S.rho (DP.stageSel st _) := by ring
  · calc sg * S.rho (DP.stageSel st _) ≤ sg * (5 / 3 * S.rho q) :=
        mul_le_mul_of_nonneg_left h2 hsg
      _ = 5 / 3 * (sg * S.rho q) := by ring

theorem scaleMarker_adjust {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM} {st : Fin 3} (hst : st ≠ 0)
    (a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.scaleMarker ((actualSlots S).adjust st a z) = S.scaleMarker z := by
  have hnot : (Sum.inl S.scaleTag : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∉
      (actualSlots S).stageTagsAug st := by
    intro h
    exact S.scaleTag_notMem_stageTags hst (Finset.inl_mem_disjSum.mp h)
  have h0 : ∀ y, S.scaleMarker ((actualSlots S).stageProj st y) = 0 := by
    intro y
    simp only [BoundarySupplyCore.scaleMarker, blockMarkerCLM_apply,
      BoundaryInteriorSlots.stageProj, blockRestrict_apply, hnot, ite_false]
    rfl
  have hP := BoundaryInteriorSlots.starProjection_stageQ (Φ := actualSlots S) st
  simp only [BoundaryInteriorSlots.adjust, adjustmentMap_apply, hP, ContinuousLinearMap.map_add,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_sub, h0, sub_self, smul_zero, add_zero]

namespace BoundaryStageChain

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  (C : BoundaryStageChain DP.toBoundaryAugmentedData Kj Ξ Sg eg c cw bcut bder κ)

theorem g₁_apply_of_augmentedPlane (p : W.Carrier) :
    C.g₁ p = (actualSlots S).adjust 0 (C.slot 0).map (S.boundaryOriginalMap p) := by
  have hg : ∀ (Φ' : BoundaryInteriorSlots S) (D' : BoundaryAugmentedData S Φ')
      (C' : BoundaryStageChain D' Kj Ξ Sg eg c cw bcut bder κ),
      C'.g₁ = C'.Ψ 0 ∘ S.boundaryOriginalMap := fun _ _ _ => rfl
  have hΨ : ∀ (Φ' : BoundaryInteriorSlots S) (D' : BoundaryAugmentedData S Φ')
      (C' : BoundaryStageChain D' Kj Ξ Sg eg c cw bcut bder κ)
      (f : W.Carrier → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      C'.Ψ 0 ∘ f = Φ'.adjust 0 (C'.slot 0).map ∘ f := fun _ _ _ _ => rfl
  rw [hg (actualSlots S) DP.toBoundaryAugmentedData C,
    hΨ (actualSlots S) DP.toBoundaryAugmentedData C (S.boundaryOriginalMap)]
  rfl

theorem g₂_apply_of_augmentedPlane (p : W.Carrier) :
    C.g₂ p = (actualSlots S).adjust 1 (C.slot 1).map (C.g₁ p) := by
  have h : ∀ {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
      (C' : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ) (p' : W.Carrier),
      C'.g₂ p' = Φ.adjust 1 (C'.slot 1).map (C'.g₁ p') := by
    intro Φ D C' p'
    unfold BoundaryStageChain.g₂ BoundaryStageChain.Ψ
    rfl
  exact h C p

theorem e_apply_of_augmented_plane_model (p : W.Carrier) :
    C.E p = (actualSlots S).adjust 2 (C.slot 2).map (C.g₂ p) := by
  have hE_eq_comp_g₂_V2_BAUGD :
      ∀ (Φ' : BoundaryInteriorSlots S) (D' : BoundaryAugmentedData S Φ')
        (C' : BoundaryStageChain D' Kj Ξ Sg eg c cw bcut bder κ),
        C'.E = C'.Ψ 2 ∘ C'.g₂ := by
    intro Φ' D' C'
    rfl
  have hΨ_eq_comp_V2_BAUGD :
      ∀ (Φ' : BoundaryInteriorSlots S) (D' : BoundaryAugmentedData S Φ')
        (C' : BoundaryStageChain D' Kj Ξ Sg eg c cw bcut bder κ)
        (f : W.Carrier → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
        C'.Ψ 2 ∘ f = Φ'.adjust 2 (C'.slot 2).map ∘ f := by
    intro Φ' D' C' f
    rfl
  rw [hE_eq_comp_g₂_V2_BAUGD (actualSlots S) DP.toBoundaryAugmentedData C,
    hΨ_eq_comp_V2_BAUGD (actualSlots S) DP.toBoundaryAugmentedData C (C.g₂)]
  rfl

include C in
theorem interior_of_cutoff_zero {p : W.Carrier}
    (hp : S.boundaryOriginalMap p ∈ tsupport ((actualSlots S).cutoff 0)) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore 0 := by
  have hB := C.cutoff_bindings
  obtain ⟨q, hq, j, hj, hd, hη⟩ := hB.1.2.2.2.1 p hp
  exact ⟨q, hq, mem_actualSlots_stageCore_circle S hj hd (hη.trans (by norm_num))⟩

theorem interior_of_cutoff_one {p : W.Carrier}
    (hp : C.g₁ p ∈ tsupport ((actualSlots S).cutoff 1)) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore 1 := by
  have hB := C.cutoff_bindings
  rw [g₁_apply_of_augmentedPlane] at hp
  obtain ⟨q, hq, j, hj, hd, hη, ht⟩ := hB.2.1.2.2.2.1 p hp
  exact ⟨q, hq, mem_actualSlots_stageCore_edge S hj hd hη.le ht.le⟩

theorem interior_of_cutoff_two {p : W.Carrier}
    (hp : C.g₂ p ∈ tsupport ((actualSlots S).cutoff 2)) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore 2 := by
  have hB := C.cutoff_bindings
  rw [g₂_apply_of_augmentedPlane, g₁_apply_of_augmentedPlane] at hp
  obtain ⟨q, hq, j, hj, hd, hη⟩ := hB.2.2.2.2.2.1 p hp
  have hη' : |S.slimEta j q| ≤ 7 * (100000 * Δ) := by
    rw [show (100000 : ℝ) = 10 ^ 5 by norm_num]
    exact hη.le
  exact ⟨q, hq, mem_actualSlots_stageCore_slim S hj hd hη'⟩

theorem g₁_error_lt_of_augmentedPlane (p : W.Carrier) :
    ‖C.g₁ p - S.boundaryOriginalMap p‖ < c 0 * S.rho p := by
  have hN := C.numbers
  have hΞ := (hN.1 0).1
  have hsg := (hN.1 0).2.1
  have hv : 5 / 3 * Ξ 0 * Sg 0 < c 0 := hN.2.1
  have hρ := S.rho_pos p
  have hpos : 0 < Ξ 0 * Sg 0 := mul_pos hΞ hsg
  have hB := C.cutoff_bindings
  rw [g₁_apply_of_augmentedPlane]
  by_cases hz : S.boundaryOriginalMap p ∈ tsupport ((actualSlots S).cutoff 0)
  · obtain ⟨q, rfl, hq⟩ := C.interior_of_cutoff_zero hz
    have hx : (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) ∈
        (actualSlots S).stageCloud 0 := ⟨q, hq, rfl⟩
    have hr := stageRadius_bounds DP hsg.le hq
    have h := adjust_sub_le_stageProj_V2_BAUGD (C.slot 0) hx
      (lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 3 / 5) (mul_pos hsg (S.rho_pos q.val)))
        hr.1)
      (hB.1.2.1 _)
    have h2 : Ξ 0 * DP.stageRadius 0 (Sg 0) ((actualSlots S).stageProj 0
        (S.boundaryOriginalMap q.val)) ≤ Ξ 0 * (5 / 3 * (Sg 0 * S.rho q)) :=
      mul_le_mul_of_nonneg_left hr.2 hΞ.le
    calc _ ≤ Ξ 0 * (5 / 3 * (Sg 0 * S.rho q)) := h.trans h2
      _ = (5 / 3 * Ξ 0 * Sg 0) * S.rho q := by ring
      _ < c 0 * S.rho q := mul_lt_mul_of_pos_right hv hρ
  · rw [norm_adjust_sub_self_V2_BAUGD (C.slot 0) hz]
    exact mul_pos (lt_trans (mul_pos (mul_pos (by norm_num) hΞ) hsg) hv) hρ

private theorem stage_tube_lt_of_error_V2_BAUGD {d cc sg rho radius : ℝ}
    (herror : d < cc * rho) (hbudget : cc ≤ 3 * sg / 10) (hrho : 0 ≤ rho)
    (hradius : 3 / 5 * (sg * rho) ≤ radius) (hscale : 0 ≤ sg * rho) : d < radius := by
  have h3 : (3 * sg / 10) * rho = 3 / 10 * (sg * rho) := by ring
  have h4 : (3 / 10 : ℝ) * (sg * rho) ≤ 3 / 5 * (sg * rho) :=
    mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) / 10 ≤ 3 / 5) hscale
  have h1 : cc * rho ≤ 3 / 5 * (sg * rho) :=
    le_trans (mul_le_mul_of_nonneg_right hbudget hrho) (le_trans (le_of_eq h3) h4)
  exact lt_of_lt_of_le herror (le_trans h1 hradius)

private theorem stage_value_error_lt_V2_BAUGD
    {xi sg cc boundNext rho inc prev projected : ℝ}
    (hxi : 0 ≤ xi) (hcc : 0 ≤ cc) (hrho : 0 < rho)
    (hbudget : cc + (5 / 3 * xi * sg + (1 + xi) * cc) < boundNext)
    (hinc : inc ≤ xi * (5 / 3 * (sg * rho)) + projected)
    (hprojected : projected ≤ prev) (hprev : prev < cc * rho) :
    inc + prev < boundNext * rho := by
  have hcross : 0 ≤ xi * cc := mul_nonneg hxi hcc
  have hexp1 : (1 + xi) * cc = cc + xi * cc := by ring
  have h2cc : 2 * cc ≤ cc + (1 + xi) * cc := by
    rw [hexp1, two_mul, ← add_assoc]
    exact le_add_of_nonneg_right hcross
  have hbudget' : 5 / 3 * xi * sg + 2 * cc < boundNext := by
    have h1 : 5 / 3 * xi * sg + 2 * cc ≤ 5 / 3 * xi * sg + (cc + (1 + xi) * cc) :=
      add_le_add (le_refl (5 / 3 * xi * sg)) h2cc
    have h1' : 5 / 3 * xi * sg + (cc + (1 + xi) * cc) =
        cc + (5 / 3 * xi * sg + (1 + xi) * cc) := by ring
    exact lt_of_le_of_lt (h1.trans h1'.le) hbudget
  have hgap : 0 < boundNext - 5 / 3 * xi * sg - 2 * cc := by
    rw [sub_sub]
    exact sub_pos.mpr hbudget'
  have hprod := mul_pos hgap hrho
  have hexp : (boundNext - 5 / 3 * xi * sg - 2 * cc) * rho =
      boundNext * rho - xi * (5 / 3 * (sg * rho)) - 2 * (cc * rho) := by ring
  linarith only [hinc, hprojected, hprev, hprod, hexp]

theorem g₂_error_lt_of_augmentedPlane (p : W.Carrier) :
    ‖C.g₂ p - S.boundaryOriginalMap p‖ < c 1 * S.rho p := by
  have hN := C.numbers
  have hΞ1 := (hN.1 1).1
  have hsg1 := (hN.1 1).2.1
  have hv0 : 5 / 3 * Ξ 0 * Sg 0 < c 0 := hN.2.1
  have hc0s : c 0 ≤ 3 * Sg 1 / 10 := hN.2.2.2.2.2.1
  have hv1 : c 0 + (5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0) < c 1 := hN.2.2.2.2.2.2.1
  have hρ := S.rho_pos p
  have hc0 : 0 < c 0 := lt_trans (mul_pos (mul_pos (by norm_num) (hN.1 0).1) (hN.1 0).2.1) hv0
  have he1 := C.g₁_error_lt_of_augmentedPlane p
  have hB := C.cutoff_bindings
  have hsplit : C.g₂ p - S.boundaryOriginalMap p =
      ((actualSlots S).adjust 1 (C.slot 1).map (C.g₁ p) - C.g₁ p) +
        (C.g₁ p - S.boundaryOriginalMap p) := by
    rw [g₂_apply_of_augmentedPlane]; abel
  rw [hsplit]
  by_cases hz : C.g₁ p ∈ tsupport ((actualSlots S).cutoff 1)
  · obtain ⟨q, rfl, hq⟩ := C.interior_of_cutoff_one hz
    have hx : (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) ∈
        (actualSlots S).stageCloud 1 := ⟨q, hq, rfl⟩
    have hr := stageRadius_bounds DP hsg1.le hq
    have hwx := norm_stageProj_sub_le (Φ := actualSlots S) 1 (C.g₁ q.val)
      (S.boundaryOriginalMap q.val)
    have hz' : ‖(actualSlots S).stageProj 1 (C.g₁ q.val) -
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val)‖ <
        DP.stageRadius 1 (Sg 1) ((actualSlots S).stageProj 1
          (S.boundaryOriginalMap q.val)) := by
      exact stage_tube_lt_of_error_V2_BAUGD (hwx.trans_lt he1) hc0s hρ.le hr.1
        (mul_pos hsg1 hρ).le
    have h := adjust_sub_le (C.slot 1) hx rfl hz' (hB.2.1.2.1 _)
    have h2 : Ξ 1 * DP.stageRadius 1 (Sg 1) ((actualSlots S).stageProj 1
        (S.boundaryOriginalMap q.val)) ≤ Ξ 1 * (5 / 3 * (Sg 1 * S.rho q)) :=
      mul_le_mul_of_nonneg_left hr.2 hΞ1.le
    have hstep : ‖(actualSlots S).adjust 1 (C.slot 1).map (C.g₁ q.val) -
        C.g₁ q.val‖ ≤ Ξ 1 * (5 / 3 * (Sg 1 * S.rho q)) +
          ‖(actualSlots S).stageProj 1 (C.g₁ q.val) -
            (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val)‖ :=
      h.trans (add_le_add h2 le_rfl)
    calc _ ≤ ‖(actualSlots S).adjust 1 (C.slot 1).map (C.g₁ q.val) - C.g₁ q.val‖ +
          ‖C.g₁ q.val - S.boundaryOriginalMap q.val‖ := norm_add_le _ _
      _ < c 1 * S.rho q := stage_value_error_lt_V2_BAUGD hΞ1.le hc0.le hρ hv1
        hstep hwx he1
  · rw [norm_adjust_sub_self_add_V2_BAUGD (C.slot 1) hz]
    have hle : c 0 ≤ c 1 :=
      (le_add_of_nonneg_right (add_nonneg
        (le_of_lt (mul_pos (mul_pos (by norm_num) hΞ1) hsg1))
        (mul_nonneg (add_nonneg zero_le_one hΞ1.le) hc0.le))).trans hv1.le
    exact he1.trans_le (mul_le_mul_of_nonneg_right hle hρ.le)

theorem E_error_lt (p : W.Carrier) :
    ‖C.E p - S.boundaryOriginalMap p‖ < c 2 * S.rho p := by
  have hN := C.numbers
  have hΞ2 := (hN.1 2).1
  have hsg2 := (hN.1 2).2.1
  have hv0 : 5 / 3 * Ξ 0 * Sg 0 < c 0 := hN.2.1
  have hv1 : c 0 + (5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0) < c 1 := hN.2.2.2.2.2.2.1
  have hc1s : c 1 ≤ 3 * Sg 2 / 10 := hN.2.2.2.2.2.2.2.2.2.2.1
  have hv2 : c 1 + (5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1) < c 2 :=
    hN.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ := S.rho_pos p
  have hc0 : 0 < c 0 := lt_trans (mul_pos (mul_pos (by norm_num) (hN.1 0).1) (hN.1 0).2.1) hv0
  have hc1 : 0 < c 1 :=
    (add_pos_of_pos_of_nonneg hc0 (le_of_lt (add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (by norm_num) (hN.1 1).1) (hN.1 1).2.1)
      (mul_nonneg (add_nonneg zero_le_one (hN.1 1).1.le) hc0.le)))).trans hv1
  have he2 := C.g₂_error_lt_of_augmentedPlane p
  have hB := C.cutoff_bindings
  have hsplit : C.E p - S.boundaryOriginalMap p =
      ((actualSlots S).adjust 2 (C.slot 2).map (C.g₂ p) - C.g₂ p) +
        (C.g₂ p - S.boundaryOriginalMap p) := by
    rw [e_apply_of_augmented_plane_model]; abel
  rw [hsplit]
  by_cases hz : C.g₂ p ∈ tsupport ((actualSlots S).cutoff 2)
  · obtain ⟨q, rfl, hq⟩ := C.interior_of_cutoff_two hz
    have hx : (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) ∈
        (actualSlots S).stageCloud 2 := ⟨q, hq, rfl⟩
    have hr := stageRadius_bounds DP hsg2.le hq
    have hwx := norm_stageProj_sub_le (Φ := actualSlots S) 2 (C.g₂ q.val)
      (S.boundaryOriginalMap q.val)
    have hz' : ‖(actualSlots S).stageProj 2 (C.g₂ q.val) -
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val)‖ <
        DP.stageRadius 2 (Sg 2) ((actualSlots S).stageProj 2
          (S.boundaryOriginalMap q.val)) := by
      exact stage_tube_lt_of_error_V2_BAUGD (hwx.trans_lt he2) hc1s hρ.le hr.1
        (mul_pos hsg2 hρ).le
    have h := adjust_sub_le (C.slot 2) hx rfl hz' (hB.2.2.2.1 _)
    have h2 : Ξ 2 * DP.stageRadius 2 (Sg 2) ((actualSlots S).stageProj 2
        (S.boundaryOriginalMap q.val)) ≤ Ξ 2 * (5 / 3 * (Sg 2 * S.rho q)) :=
      mul_le_mul_of_nonneg_left hr.2 hΞ2.le
    have hstep : ‖(actualSlots S).adjust 2 (C.slot 2).map (C.g₂ q.val) -
        C.g₂ q.val‖ ≤ Ξ 2 * (5 / 3 * (Sg 2 * S.rho q)) +
          ‖(actualSlots S).stageProj 2 (C.g₂ q.val) -
            (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val)‖ :=
      h.trans (add_le_add h2 le_rfl)
    calc _ ≤ ‖(actualSlots S).adjust 2 (C.slot 2).map (C.g₂ q.val) - C.g₂ q.val‖ +
          ‖C.g₂ q.val - S.boundaryOriginalMap q.val‖ := norm_add_le _ _
      _ < c 2 * S.rho q := stage_value_error_lt_V2_BAUGD hΞ2.le hc1.le hρ hv2
        hstep hwx he2
  · rw [norm_adjust_sub_self_add_V2_BAUGD (C.slot 2) hz]
    have hle : c 1 ≤ c 2 :=
      (le_add_of_nonneg_right (add_nonneg
        (le_of_lt (mul_pos (mul_pos (by norm_num) hΞ2) hsg2))
        (mul_nonneg (add_nonneg zero_le_one hΞ2.le) hc1.le))).trans hv2.le
    exact he2.trans_le (mul_le_mul_of_nonneg_right hle hρ.le)

private theorem stage_adjust_0_contDiffAt_V2_BAUGD (p : W.Carrier) : ContDiffAt ℝ ∞ ((actualSlots S).adjust 0 (C.slot 0).map)
        (S.boundaryOriginalMap p) := by
  have hN := C.numbers
  have hB := C.cutoff_bindings
  by_cases hz : S.boundaryOriginalMap p ∈ tsupport ((actualSlots S).cutoff 0)
  · obtain ⟨q, rfl, hq⟩ := C.interior_of_cutoff_zero hz
    have hx : (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) ∈
        (actualSlots S).stageCloud 0 := ⟨q, hq, rfl⟩
    have hr := stageRadius_bounds DP (hN.1 0).2.1.le hq
    exact adjust_contDiffAt_of_stageProj_V2_BAUGD (C.slot 0) hx
      (lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 3 / 5)
        (mul_pos (hN.1 0).2.1 (S.rho_pos q.val))) hr.1)
      hB.1.1.contDiffAt
  · exact adjust_contDiffAt_of_notMem 0 _ hz

private theorem stage_adjust_1_contDiffAt_V2_BAUGD (p : W.Carrier) : ContDiffAt ℝ ∞ ((actualSlots S).adjust 1 (C.slot 1).map) (C.g₁ p) := by
  by_cases hz : C.g₁ p ∈ tsupport ((actualSlots S).cutoff 1)
  · obtain ⟨q, rfl, hq⟩ := C.interior_of_cutoff_one hz
    have hN := C.numbers
    have hB := C.cutoff_bindings
    have hx : (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) ∈
        (actualSlots S).stageCloud 1 := ⟨q, hq, rfl⟩
    have hz' : ‖(actualSlots S).stageProj 1 (C.g₁ q.val) -
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val)‖ <
        DP.stageRadius 1 (Sg 1) ((actualSlots S).stageProj 1
          (S.boundaryOriginalMap q.val)) := by
      have hsg1 := (hN.1 1).2.1
      have hr := stageRadius_bounds DP hsg1.le hq
      have hρ := S.rho_pos q.val
      have hc0s : c 0 ≤ 3 * Sg 1 / 10 := hN.2.2.2.2.2.1
      have he1 := C.g₁_error_lt_of_augmentedPlane q.val
      have hwx := norm_stageProj_sub_le (Φ := actualSlots S) 1 (C.g₁ q.val)
        (S.boundaryOriginalMap q.val)
      exact stage_tube_lt_of_error_V2_BAUGD (hwx.trans_lt he1) hc0s hρ.le hr.1
        (mul_pos hsg1 hρ).le
    have hg₁ : C.g₁ q.val = (actualSlots S).adjust 0 (C.slot 0).map
        (S.boundaryOriginalMap q.val) := C.g₁_apply_of_augmentedPlane q.val
    rw [hg₁] at hz' ⊢
    have hscale := (hB.2.1.2.2.2.2 q.val 1 ⟨zero_le_one, le_rfl⟩).1
    rw [sub_self, zero_smul, zero_add, one_smul] at hscale
    have hopen : IsOpen {z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) |
        0 < S.scaleMarker z} :=
      isOpen_lt continuous_const S.scaleMarker.continuous
    exact adjust_contDiffAt (C.slot 1) hx rfl hz'
      (((hopen.contDiffOn_iff).mp (C.cutoff_bindings.2.1.1)) hscale)
  · exact adjust_contDiffAt_of_notMem 1 _ hz

private theorem stage_adjust_2_contDiffAt_V2_BAUGD (p : W.Carrier) : ContDiffAt ℝ ∞ ((actualSlots S).adjust 2 (C.slot 2).map) (C.g₂ p) := by
  have hN := C.numbers
  have hB := C.cutoff_bindings
  by_cases hz : C.g₂ p ∈ tsupport ((actualSlots S).cutoff 2)
  · obtain ⟨q, rfl, hq⟩ := C.interior_of_cutoff_two hz
    have hx : (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val) ∈
        (actualSlots S).stageCloud 2 := ⟨q, hq, rfl⟩
    have hsg2 := (hN.1 2).2.1
    have hr := stageRadius_bounds DP hsg2.le hq
    have hρ := S.rho_pos q.val
    have hc1s : c 1 ≤ 3 * Sg 2 / 10 := hN.2.2.2.2.2.2.2.2.2.2.1
    have he2 := C.g₂_error_lt_of_augmentedPlane q.val
    have hwx := norm_stageProj_sub_le (Φ := actualSlots S) 2 (C.g₂ q.val)
      (S.boundaryOriginalMap q.val)
    have hz' : ‖(actualSlots S).stageProj 2 (C.g₂ q.val) -
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val)‖ <
        DP.stageRadius 2 (Sg 2) ((actualSlots S).stageProj 2
          (S.boundaryOriginalMap q.val)) := by
      exact stage_tube_lt_of_error_V2_BAUGD (hwx.trans_lt he2) hc1s hρ.le hr.1
        (mul_pos hsg2 hρ).le
    exact adjust_contDiffAt (C.slot 2) hx rfl hz' hB.2.2.1.contDiffAt
  · exact adjust_contDiffAt_of_notMem 2 _ hz

theorem contMDiff_stage (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10) :
    ∀ k : Fin 4, ContMDiff W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞ (C.stage k) := by
  have hF : ContMDiff W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞ S.boundaryOriginalMap :=
    S.boundaryOriginalMap_smooth hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he
  have h1 : ContMDiff W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞ C.g₁ :=
    fun p => (C.stage_adjust_0_contDiffAt_V2_BAUGD p).contMDiffAt.comp p (hF p)
  have h2 : ContMDiff W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞ C.g₂ :=
    fun p => (C.stage_adjust_1_contDiffAt_V2_BAUGD p).contMDiffAt.comp p (h1 p)
  have h3 : ContMDiff W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞ C.E :=
    fun p => (C.stage_adjust_2_contDiffAt_V2_BAUGD p).contMDiffAt.comp p (h2 p)
  exact Fin.cases hF (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (fun i => Fin.elim0 i))))

theorem contMDiff_E_of_augmentedPlane (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10) :
    ContMDiff W.model 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞ C.E :=
  C.contMDiff_stage hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he 3

theorem scale_eq_g₁ (p : W.Carrier) : C.scale p = S.scaleMarker (C.g₁ p) := by
  change S.scaleMarker (C.E p) = _
  rw [e_apply_of_augmented_plane_model, scaleMarker_adjust (by decide), g₂_apply_of_augmentedPlane,
    scaleMarker_adjust (by decide)]

theorem scale_pos (p : W.Carrier) :
    |C.scale p - S.rho p| < c 0 * S.rho p ∧ 0 < C.scale p := by
  have hN := C.numbers
  have hc512 : c 0 ≤ 1 / 512 := hN.2.2.1
  have he1 := C.g₁_error_lt_of_augmentedPlane p
  have hρ := S.rho_pos p
  have h1 : C.scale p - S.rho p = S.scaleMarker (C.g₁ p - S.boundaryOriginalMap p) := by
    rw [C.scale_eq_g₁, ContinuousLinearMap.map_sub,
      S.scaleMarker_boundaryOriginalMap]
  have h2 : |C.scale p - S.rho p| ≤ ‖C.g₁ p - S.boundaryOriginalMap p‖ := by
    rw [h1]
    exact abs_blockMarkerCLM_le (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      _ _
  have h3 := h2.trans_lt he1
  refine ⟨h3, ?_⟩
  have h4 := (abs_lt.mp h3).1
  have h5 : c 0 * S.rho p ≤ 1 / 512 * S.rho p := mul_le_mul_of_nonneg_right hc512 hρ.le
  linarith only [h4, h5, hρ]

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse
