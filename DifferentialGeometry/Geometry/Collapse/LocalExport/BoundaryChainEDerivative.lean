module

public import DifferentialGeometry.Analysis.InnerProductSpace.Projection
public import DifferentialGeometry.Analysis.Calculus.AdjustmentStepBound
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceInhabitants
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorSlotsProjection
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainWithBounds

@[expose] public section

section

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

theorem adjust_keeps_block (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc
    βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM) (st : Fin 3)
    (a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) (t : S.IntTag)
    (ht : t ∉ S.stageTags st) :
    (actualSlots S).adjust st a z (Sum.inl t) = z (Sum.inl t) := by
  have hnot : (Sum.inl t : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∉
      (actualSlots S).stageTagsAug st := fun h => ht (Finset.inl_mem_disjSum.mp h)
  have h0 : ∀ y, ((actualSlots S).stageProj st y) (Sum.inl t) = 0 := by
    intro y
    simp only [BoundaryInteriorSlots.stageProj, blockRestrict_apply, hnot, ite_false]
  have hP := BoundaryInteriorSlots.starProjection_stageQ (Φ := actualSlots S) st
  simp only [BoundaryInteriorSlots.adjust, adjustmentMap_apply, hP, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, h0, sub_self, smul_zero, add_zero]

section Generic

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}

theorem current_input_generic
    (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg)
    {st : Fin 3} {Kj : ℕ} {Ξs cws : ℝ}
    (σ : BoundaryStageSlot DP.toBoundaryAugmentedData st Kj Ξs (Sg st) cws)
    (hsg : 0 < Sg st) (hψ : ∀ z, (actualSlots S).cutoff st z ∈ Icc (0 : ℝ) 1)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) (p : W.Carrier)
    (hloc : y ∈ tsupport ((actualSlots S).cutoff st) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore st)
    {e : ℝ} (he : e ≤ 3 * Sg st / 10)
    (hy : ‖y - S.boundaryOriginalMap p‖ ≤ e * S.rho p) :
    (y ∉ tsupport ((actualSlots S).cutoff st) →
        (actualSlots S).adjust st σ.map y = y) ∧
      (y ∈ tsupport ((actualSlots S).cutoff st) →
        ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore st ∧
          (actualSlots S).stageProj st (S.boundaryOriginalMap q.val) ∈
            (actualSlots S).stageCloud st ∧
          3 / 5 * (Sg st * S.rho q) ≤ DP.stageRadius st (Sg st)
              ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) ∧
          DP.stageRadius st (Sg st)
              ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) ≤
            5 / 3 * (Sg st * S.rho q) ∧
          ‖(actualSlots S).stageProj st y -
              (actualSlots S).stageProj st (S.boundaryOriginalMap q.val)‖ ≤
            DP.stageRadius st (Sg st)
              ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) / 2 ∧
          segment ℝ ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))
              ((actualSlots S).stageProj st y) ⊆
            ball ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))
              (DP.stageRadius st (Sg st)
                ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))) ∧
          ‖(actualSlots S).adjust st σ.map y - y‖ ≤
            Ξs * DP.stageRadius st (Sg st)
                ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) +
              ‖(actualSlots S).stageProj st y -
                (actualSlots S).stageProj st (S.boundaryOriginalMap q.val)‖) := by
  refine ⟨fun hz => adjust_eq_of_notMem st _ hz, fun hz => ?_⟩
  obtain ⟨q, hq, hcore⟩ := hloc hz
  have hx : (actualSlots S).stageProj st (S.boundaryOriginalMap q.val) ∈
      (actualSlots S).stageCloud st := ⟨q, hcore, rfl⟩
  have hr := stageRadius_bounds DP hsg.le hcore
  have hρq : S.rho q.val = S.rho p := by rw [hq]
  have hFq : S.boundaryOriginalMap q.val = S.boundaryOriginalMap p := by rw [hq]
  have hρ := S.rho_pos q.val
  have hwx : ‖(actualSlots S).stageProj st y -
      (actualSlots S).stageProj st (S.boundaryOriginalMap q.val)‖ ≤ e * S.rho q := by
    refine (norm_stageProj_sub_le (Φ := actualSlots S) st _ _).trans ?_
    rw [hFq, hρq]
    exact hy
  have htube : ‖(actualSlots S).stageProj st y -
      (actualSlots S).stageProj st (S.boundaryOriginalMap q.val)‖ ≤
      DP.stageRadius st (Sg st)
        ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) / 2 := by
    calc
      _ ≤ e * S.rho q := hwx
      _ ≤ (3 * Sg st / 10) * S.rho q := mul_le_mul_of_nonneg_right he hρ.le
      _ = (3 / 5 * (Sg st * S.rho q)) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hr.1 (by norm_num)
  have hrpos : 0 < DP.stageRadius st (Sg st)
      ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) := by
    exact lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 3 / 5)
      (mul_pos hsg hρ)) hr.1
  have hz' : ‖(actualSlots S).stageProj st y -
      (actualSlots S).stageProj st (S.boundaryOriginalMap q.val)‖ <
      DP.stageRadius st (Sg st)
        ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) :=
    lt_of_le_of_lt htube (half_lt_self hrpos)
  refine ⟨q, hq, hcore, hx, hr.1, hr.2, htube, ?_, adjust_sub_le σ hx rfl hz' (hψ _)⟩
  refine (convex_ball _ _).segment_subset (mem_ball_self hrpos) ?_
  exact mem_ball.mpr (by simpa only [← dist_eq_norm] using hz')

end Generic

namespace BoundaryStageChain

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  (C : BoundaryStageChain DP.toBoundaryAugmentedData Kj Ξ Sg eg c cw bcut bder κ)

theorem stage_succ_eq (st : Fin 3) (p : W.Carrier) :
    C.stage st.succ p =
      (actualSlots S).adjust st (C.slot st).map (C.stage st.castSucc p) := by
  fin_cases st
  · calc C.stage 1 p = C.g₁ p := rfl
      _ = (C.Ψ 0 ∘ S.boundaryOriginalMap) p := rfl
      _ = (C.Ψ 0) (S.boundaryOriginalMap p) := rfl
      _ = (actualSlots S).adjust 0 (C.slot 0).map (S.boundaryOriginalMap p) := rfl
      _ = (actualSlots S).adjust 0 (C.slot 0).map (C.stage 0 p) := rfl
  · calc C.stage 2 p = C.g₂ p := rfl
      _ = (C.Ψ 1 ∘ C.g₁) p := rfl
      _ = (C.Ψ 1) (C.g₁ p) := rfl
      _ = (actualSlots S).adjust 1 (C.slot 1).map (C.g₁ p) := rfl
      _ = (actualSlots S).adjust 1 (C.slot 1).map (C.stage 1 p) := rfl
  · calc C.stage 3 p = C.E p := rfl
      _ = (C.Ψ 2 ∘ C.g₂) p := rfl
      _ = (C.Ψ 2) (C.g₂ p) := rfl
      _ = (actualSlots S).adjust 2 (C.slot 2).map (C.g₂ p) := rfl
      _ = (actualSlots S).adjust 2 (C.slot 2).map (C.stage 2 p) := rfl

include C in
theorem cutoff_mem_Icc (st : Fin 3)
    (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    (actualSlots S).cutoff st z ∈ Icc (0 : ℝ) 1 := by
  have hB := C.cutoff_bindings
  fin_cases st
  · exact hB.1.2.1 z
  · exact hB.2.1.2.1 z
  · exact hB.2.2.2.1 z

theorem loc (st : Fin 3) (p : W.Carrier)
    (hp : C.stage st.castSucc p ∈ tsupport ((actualSlots S).cutoff st)) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore st := by
  fin_cases st
  · exact C.interior_of_cutoff_zero hp
  · exact C.interior_of_cutoff_one hp
  · exact C.interior_of_cutoff_two hp

theorem input_error (st : Fin 3) (p : W.Carrier) :
    ‖C.stage st.castSucc p - S.boundaryOriginalMap p‖ ≤ ![0, c 0, c 1] st * S.rho p ∧
      ![0, c 0, c 1] st ≤ 3 * Sg st / 10 := by
  have hN := C.numbers
  fin_cases st
  · refine ⟨?_, ?_⟩
    · change ‖S.boundaryOriginalMap p - S.boundaryOriginalMap p‖ ≤ 0 * S.rho p
      simp
    · change (0 : ℝ) ≤ 3 * Sg 0 / 10
      have := (hN.1 0).2.1
      positivity
  · exact ⟨(C.g₁_error_lt_of_augmentedPlane p).le, hN.2.2.2.2.2.1⟩
  · exact ⟨(C.g₂_error_lt_of_augmentedPlane p).le, hN.2.2.2.2.2.2.2.2.2.2.1⟩

end BoundaryStageChain

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem stage_smooth :
    ∀ k : Fin 4, ContMDiff W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞ (C.toChain.stage k) := by
  exact C.toChain.contMDiff_stage C.std.1 C.std.2.1 C.std.2.2.1 C.std.2.2.2.1
    C.std.2.2.2.2.1 C.std.2.2.2.2.2.1 C.std.2.2.2.2.2.2.1 C.std.2.2.2.2.2.2.2.1
    C.std.2.2.2.2.2.2.2.2.1

theorem stage_error_lt :
    ∀ (k : Fin 3) (p : W.Carrier),
      ‖C.toChain.stage k.succ p - S.boundaryOriginalMap p‖ < c k * S.rho p := by
  intro k p
  fin_cases k
  · exact C.toChain.g₁_error_lt_of_augmentedPlane p
  · exact C.toChain.g₂_error_lt_of_augmentedPlane p
  · exact C.toChain.E_error_lt p

theorem small_marker_zero :
    ∀ (k : Fin 3) (q : W.pieceInterior ⊤) (m : S.MarkerIdx),
      S.rho (S.markerCentre m) < S.rho q / 16 →
      S.markerCLM m (C.toChain.stage k.succ q.val) = 0 := by
  exact fun k q m hm => (C.toChain.markers C.std.1 C.std.2.2.2.2.2.2.2.2.2.1
    C.std.2.2.2.2.2.2.2.2.2.2.1 C.std.2.2.2.2.2.1 C.std.2.2.2.2.2.2.1
    C.std.2.2.2.2.2.2.2.1).1 k q.val m hm

theorem prefix_am0 :
    ∀ (k : Fin 4) (m : S.MarkerIdx) (p : W.pieceInterior ⊤),
      S.intCutoff (S.markerTag m) p = 0 →
      |blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
          (Sum.inl (S.markerTag m)) (C.toChain.stage k p.val)| ≤
        S.rho (S.markerCentre m) / 32 := by
  intro k m p hp
  have hζ : S.markerCutoffW m p.val = 0 := by
    rw [S.markerCutoffW_val]; exact hp
  exact (C.toChain.markers C.std.1 C.std.2.2.2.2.2.2.2.2.2.1
    C.std.2.2.2.2.2.2.2.2.2.2.1 C.std.2.2.2.2.2.1 C.std.2.2.2.2.2.2.1
    C.std.2.2.2.2.2.2.2.1).2.1 k m p.val hζ

theorem segment_am0 :
    ∀ (m : S.MarkerIdx) (p : W.pieceInterior ⊤),
      S.intCutoff (S.markerTag m) p = 0 →
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p.val) (C.toChain.E p.val),
      |blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
          (Sum.inl (S.markerTag m)) z| ≤ S.rho (S.markerCentre m) / 32 := by
  intro m p hp
  have hζ : S.markerCutoffW m p.val = 0 := by
    rw [S.markerCutoffW_val]; exact hp
  exact (C.toChain.markers C.std.1 C.std.2.2.2.2.2.2.2.2.2.1
    C.std.2.2.2.2.2.2.2.2.2.2.1 C.std.2.2.2.2.2.1 C.std.2.2.2.2.2.2.1
    C.std.2.2.2.2.2.2.2.1).2.2 m p.val hζ

theorem scale_pos :
    ∀ p : W.Carrier, C.toChain.scale p = S.scaleMarker (C.toChain.g₁ p) ∧
      |C.toChain.scale p - S.rho p| < c 0 * S.rho p ∧ 0 < C.toChain.scale p :=
  fun p => ⟨C.toChain.scale_eq_g₁ p, C.toChain.scale_pos p⟩

theorem keeps_orthogonal_coordinates (st : Fin 3)
    (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    C.toChain.Ψ st z - z ∈ (actualSlots S).stageQ st :=
  C.toChain.Ψ_sub_mem_stageQ st z

theorem current_input_tests :
    ∀ (st : Fin 3) (p : W.Carrier),
      (C.toChain.stage st.castSucc p ∉ tsupport ((actualSlots S).cutoff st) →
        C.toChain.stage st.succ p = C.toChain.stage st.castSucc p) ∧
      (C.toChain.stage st.castSucc p ∈ tsupport ((actualSlots S).cutoff st) →
        ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore st ∧
          (actualSlots S).stageProj st (S.boundaryOriginalMap q.val) ∈
            (actualSlots S).stageCloud st ∧
          3 / 5 * (Sg st * S.rho q) ≤ DP.stageRadius st (Sg st)
              ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) ∧
          DP.stageRadius st (Sg st)
              ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) ≤
            5 / 3 * (Sg st * S.rho q) ∧
          ‖(actualSlots S).stageProj st (C.toChain.stage st.castSucc p) -
              (actualSlots S).stageProj st (S.boundaryOriginalMap q.val)‖ ≤
            DP.stageRadius st (Sg st)
              ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) / 2 ∧
          segment ℝ ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))
              ((actualSlots S).stageProj st (C.toChain.stage st.castSucc p)) ⊆
            ball ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))
              (DP.stageRadius st (Sg st)
                ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))) ∧
          ‖C.toChain.stage st.succ p - C.toChain.stage st.castSucc p‖ ≤
            Ξ st * DP.stageRadius st (Sg st)
                ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) +
              ‖(actualSlots S).stageProj st (C.toChain.stage st.castSucc p) -
                (actualSlots S).stageProj st (S.boundaryOriginalMap q.val)‖) := by
  intro st p
  have hN := C.toChain.numbers
  have hie := C.toChain.input_error st p
  have hgen := current_input_generic DP (C.toChain.slot st) (hN.1 st).2.1
    (C.toChain.cutoff_mem_Icc st) (C.toChain.stage st.castSucc p) p
    (C.toChain.loc st p) hie.2 hie.1
  rw [C.toChain.stage_succ_eq st p]
  exact hgen

theorem continuous_heightRatio : Continuous C.toChain.heightRatio := by
  have hE : Continuous C.toChain.E := (C.stage_smooth 3).continuous
  have hh : Continuous C.toChain.height := by
    have h1 : Continuous fun z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) =>
        S.heightCoord z :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp
        (blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
          (Sum.inl S.edgeTag)).continuous
    exact h1.comp hE
  have hs : Continuous C.toChain.scale := (S.scaleMarker.continuous).comp hE
  exact hh.div hs fun p => (C.scale_pos p).2.2.ne'

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
end

end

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
  {st : Fin 3} {Kj : ℕ} {Ξ sg cw : ℝ}

theorem map_deriv (σ : BoundaryStageSlot D st Kj Ξ sg cw) {x : _}
    (hx : x ∈ Φ.stageCloud st) {z : _} (hz : z ∈ ball x (D.stageRadius st sg x)) :
    ‖fderiv ℝ σ.map z - (D.stagePlane st x).starProjection‖ ≤ Ξ := by
  cases σ with
  | active O => exact (O.ambient_value_deriv hx hz).2.2
  | inactive hc he =>
    rw [(stageCloud_eq_empty_of_inactive hc he).1] at hx
    exact absurd hx (Set.notMem_empty x)

end BoundaryStageSlot

namespace BoundaryAugmentedPlaneModel

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {Γ Sg eg : Fin 3 → ℝ}

theorem normal (DP : BoundaryAugmentedPlaneModel S Φ Γ Sg eg) (st : Fin 3) :
    ∀ x ∈ Φ.stageCloud st, ∀ q : W.pieceInterior ⊤,
      Φ.stageProj st (S.boundaryOriginalMap q.val) = x →
      ∀ v : TangentSpace W.model q.val,
        ‖(DP.stagePlane st x)ᗮ.starProjection (Φ.stageProj st
            (mvfderiv W.model S.boundaryOriginalMap q.val v))‖ ≤
          eg st * Real.sqrt (g.inner q.val v v) := by
  fin_cases st
  · exact DP.circle_spec.normal
  · exact DP.edge_spec.normal
  · exact DP.slim_spec.normal

theorem plane_le_stageQ (DP : BoundaryAugmentedPlaneModel S Φ Γ Sg eg) (st : Fin 3) :
    ∀ x ∈ Φ.stageCloud st, DP.stagePlane st x ≤ Φ.stageQ st := by
  fin_cases st
  · exact fun x hx => (DP.circle_spec.dimension x hx).2
  · exact fun x hx => (DP.edge_spec.dimension x hx).2
  · exact fun x hx => (DP.slim_spec.dimension x hx).2

end BoundaryAugmentedPlaneModel

theorem adjust_eq_adjustmentMap {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc
    βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM} (Φ : BoundaryInteriorSlots S) (st : Fin 3)
    (a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    Φ.adjust st a = adjustmentMap (Φ.stageQ st) (fun y => (Φ.stageQ st).starProjection (a y))
      (Φ.cutoff st) :=
  rfl

section Step

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}

theorem deriv_step_tube (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg)
    {st : Fin 3} {Ξs : ℝ} (hΞ : 0 ≤ Ξs) (hsg : 0 < Sg st)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (q : W.pieceInterior ⊤) (hcore : q ∈ (actualSlots S).stageCore st)
    {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 3 * Sg st / 10)
    (hyv : ‖y - S.boundaryOriginalMap q.val‖ ≤ E * S.rho q.val) :
    ‖((actualSlots S).stageQ st).starProjection y -
        (actualSlots S).stageProj st (S.boundaryOriginalMap q.val)‖ ≤ E * S.rho q.val ∧
      ((actualSlots S).stageQ st).starProjection y ∈
        ball ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))
          (DP.stageRadius st (Sg st)
            ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))) ∧
      Ξs * DP.stageRadius st (Sg st)
          ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) +
          E * S.rho q.val ≤ (5 / 3 * Ξs * Sg st + (1 + Ξs) * E) * S.rho q.val := by
  have hr := stageRadius_bounds DP hsg.le hcore
  have hρ := S.rho_pos q.val
  have hπy : ((actualSlots S).stageQ st).starProjection y =
      (actualSlots S).stageProj st y :=
    DFunLike.congr_fun (BoundaryInteriorSlots.starProjection_stageQ (Φ := actualSlots S) st) y
  have hwx : ‖((actualSlots S).stageQ st).starProjection y -
      (actualSlots S).stageProj st (S.boundaryOriginalMap q.val)‖ ≤ E * S.rho q.val :=
    (congrArg (fun u => ‖u - (actualSlots S).stageProj st
      (S.boundaryOriginalMap q.val)‖) hπy).trans_le
      ((norm_stageProj_sub_le (Φ := actualSlots S) st _ _).trans hyv)
  have hpos : 0 < Sg st * S.rho q.val := mul_pos hsg hρ
  refine ⟨hwx, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have h3 := mul_le_mul_of_nonneg_right hE hρ.le
    have h4 : 3 * Sg st / 10 * S.rho q.val = 3 / 10 * (Sg st * S.rho q.val) := by ring
    linarith [hr.1]
  · have h5 : Ξs * DP.stageRadius st (Sg st)
        ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) ≤
        Ξs * (5 / 3 * (Sg st * S.rho q.val)) := mul_le_mul_of_nonneg_left hr.2 hΞ
    have h6 : (5 / 3 * Ξs * Sg st + (1 + Ξs) * E) * S.rho q.val =
        Ξs * (5 / 3 * (Sg st * S.rho q.val)) + E * S.rho q.val + Ξs * (E * S.rho q.val) := by
      ring
    have h7 : 0 ≤ Ξs * (E * S.rho q.val) := mul_nonneg hΞ (mul_nonneg hE0 hρ.le)
    linarith

theorem deriv_step_normal (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg)
    {st : Fin 3} (q : W.pieceInterior ⊤) (hcore : q ∈ (actualSlots S).stageCore st)
    (v : TangentSpace W.model q.val) :
    ‖(DP.stagePlane st ((actualSlots S).stageProj st
      (S.boundaryOriginalMap q.val)))ᗮ.starProjection
      (((actualSlots S).stageQ st).starProjection
        (mvfderiv W.model S.boundaryOriginalMap q.val v))‖ ≤
      eg st * Real.sqrt (g.inner q.val v v) := by
  have e1 : ((actualSlots S).stageQ st).starProjection
      (mvfderiv W.model S.boundaryOriginalMap q.val v) =
      (actualSlots S).stageProj st (mvfderiv W.model S.boundaryOriginalMap q.val v) :=
    DFunLike.congr_fun (BoundaryInteriorSlots.starProjection_stageQ (Φ := actualSlots S) st) _
  exact (congrArg (fun u => ‖(DP.stagePlane st ((actualSlots S).stageProj st
    (S.boundaryOriginalMap q.val)))ᗮ.starProjection u‖) e1).trans_le
    (DP.normal st _ ⟨q, hcore, rfl⟩ q rfl v)

theorem deriv_step_core (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg)
    {st : Fin 3} {Kj : ℕ} {Ξs cws : ℝ}
    (σ : BoundaryStageSlot DP.toBoundaryAugmentedData st Kj Ξs (Sg st) cws)
    (hΞ : 0 ≤ Ξs) (hsg : 0 < Sg st)
    (hψI : ∀ z, (actualSlots S).cutoff st z ∈ Icc (0 : ℝ) 1)
    (y : W.Carrier → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (q : W.pieceInterior ⊤) (hcore : q ∈ (actualSlots S).stageCore st)
    (hy : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) y q.val)
    {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 3 * Sg st / 10)
    (hyv : ‖y q.val - S.boundaryOriginalMap q.val‖ ≤ E * S.rho q.val)
    (hψd : DifferentiableAt ℝ ((actualSlots S).cutoff st) (y q.val)) {bcut : ℝ}
    (hbcut : 0 ≤ bcut)
    (hcut : ‖fderiv ℝ ((actualSlots S).cutoff st) (y q.val)‖ ≤ bcut / S.rho q.val)
    {L : ℝ} (hL : 0 ≤ L)
    (hfirst : ∀ v : TangentSpace W.model q.val,
      ‖mvfderiv W.model S.boundaryOriginalMap q.val v‖ ≤ L * Real.sqrt (g.inner q.val v v))
    {H₀ : ℝ} (hH₀ : 0 ≤ H₀)
    (hprior : ∀ v : TangentSpace W.model q.val,
      ‖mvfderiv W.model y q.val v - mvfderiv W.model S.boundaryOriginalMap q.val v‖ ≤
        H₀ * Real.sqrt (g.inner q.val v v))
    (v : TangentSpace W.model q.val) :
    ‖mvfderiv W.model ((actualSlots S).adjust st σ.map ∘ y) q.val v -
        mvfderiv W.model S.boundaryOriginalMap q.val v‖ ≤
      ((5 / 3 * Ξs * Sg st + (1 + Ξs) * E) * bcut * (L + H₀) + Ξs * (L + H₀) + eg st +
        2 * H₀) * Real.sqrt (g.inner q.val v v) := by
  have : FiniteDimensional ℝ (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
    inferInstance
  dsimp only [BoundaryInteriorSlots.adjust]
  have hx : (actualSlots S).stageProj st (S.boundaryOriginalMap q.val) ∈
      (actualSlots S).stageCloud st := ⟨q, hcore, rfl⟩
  have htube := deriv_step_tube (st := st) (E := E) DP hΞ hsg (y q.val) q hcore hE0 hE hyv
  have hwx := htube.1
  have hball := htube.2.1
  have ha' := htube.2.2
  have hk := adjust_step_deriv_abstract
    (H := BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    ((actualSlots S).stageQ st)
    (DP.stagePlane st ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)))
    (DP.plane_le_stageQ st _ hx) σ.map ((actualSlots S).cutoff st) (y q.val)
    ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))
    (σ.map_value hx hball) ((σ.map_contDiffAt hx hball).differentiableAt (by simp))
    (σ.map_deriv hx hball) hwx ha' hψd (hψI _) hcut hbcut hΞ hL hH₀ (S.rho_pos q.val)
    (Real.sqrt_nonneg _) (mvfderiv W.model y q.val v)
    (mvfderiv W.model S.boundaryOriginalMap q.val v) (hfirst v)
    (deriv_step_normal (st := st) DP q hcore v) (hprior v)
  have hΨd := hk.1
  have hc := mvfderiv_comp_apply_of_differentiableAt
    (H := BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (H' := BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (I := W.model) (M := W.Carrier) hy hΨd v
  rw [hc]
  exact hk.2

theorem deriv_step (DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg)
    {st : Fin 3} {Kj : ℕ} {Ξs cws : ℝ}
    (σ : BoundaryStageSlot DP.toBoundaryAugmentedData st Kj Ξs (Sg st) cws)
    (hΞ : 0 ≤ Ξs) (hsg : 0 < Sg st)
    (hψI : ∀ z, (actualSlots S).cutoff st z ∈ Icc (0 : ℝ) 1)
    (y : W.Carrier → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (p : W.Carrier)
    (hy : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) y p)
    (hloc : y p ∈ tsupport ((actualSlots S).cutoff st) →
      ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ (actualSlots S).stageCore st)
    {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 3 * Sg st / 10)
    (hyv : ‖y p - S.boundaryOriginalMap p‖ ≤ E * S.rho p)
    (hψd : DifferentiableAt ℝ ((actualSlots S).cutoff st) (y p)) {bcut : ℝ}
    (hbcut : 0 ≤ bcut)
    (hcut : ‖fderiv ℝ ((actualSlots S).cutoff st) (y p)‖ ≤ bcut / S.rho p)
    {L : ℝ} (hL : 0 ≤ L)
    (hfirst : ∀ v : TangentSpace W.model p,
      ‖mvfderiv W.model S.boundaryOriginalMap p v‖ ≤ L * Real.sqrt (g.inner p v v))
    {H₀ : ℝ} (hH₀ : 0 ≤ H₀)
    (hprior : ∀ v : TangentSpace W.model p,
      ‖mvfderiv W.model y p v - mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
        H₀ * Real.sqrt (g.inner p v v))
    (heg : 0 ≤ eg st) (v : TangentSpace W.model p) :
    ‖mvfderiv W.model ((actualSlots S).adjust st σ.map ∘ y) p v -
        mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
      ((5 / 3 * Ξs * Sg st + (1 + Ξs) * E) * bcut * (L + H₀) + Ξs * (L + H₀) + eg st +
        2 * H₀) * Real.sqrt (g.inner p v v) := by
  by_cases hz : y p ∈ tsupport ((actualSlots S).cutoff st)
  · obtain ⟨q, hq, hcore⟩ := hloc hz
    subst hq
    exact deriv_step_core DP σ hΞ hsg hψI y q hcore hy hE0 hE hyv hψd hbcut hcut hL hfirst
      hH₀ hprior v
  · have hev : (actualSlots S).adjust st σ.map =ᶠ[𝓝 (y p)] id :=
      Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hz)
        fun z hz' => adjust_eq_of_notMem st _ hz'
    have hΨd : DifferentiableAt ℝ ((actualSlots S).adjust st σ.map) (y p) :=
      differentiableAt_id.congr_of_eventuallyEq hev
    have hf : fderiv ℝ ((actualSlots S).adjust st σ.map) (y p) =
        ContinuousLinearMap.id ℝ _ := by
      rw [hev.fderiv_eq, fderiv_id]
    have hc := mvfderiv_comp_apply_of_differentiableAt hy hΨd v
    have hc2 : fderiv ℝ ((actualSlots S).adjust st σ.map) (y p)
        (mvfderiv W.model y p v) = mvfderiv W.model y p v := by
      rw [hf]; rfl
    have ha : 0 ≤ 5 / 3 * Ξs * Sg st + (1 + Ξs) * E := by positivity
    have hbig : H₀ ≤ (5 / 3 * Ξs * Sg st + (1 + Ξs) * E) * bcut * (L + H₀) + Ξs * (L + H₀) +
        eg st + 2 * H₀ := by
      have h1 := mul_nonneg (mul_nonneg ha hbcut) (add_nonneg hL hH₀)
      have h2 := mul_nonneg hΞ (add_nonneg hL hH₀)
      linarith only [h1, h2, heg, hH₀]
    have hstep : mvfderiv W.model ((actualSlots S).adjust st σ.map ∘ y) p v =
        mvfderiv W.model y p v := hc.trans hc2
    have hnorm :
        ‖mvfderiv W.model ((actualSlots S).adjust st σ.map ∘ y) p v -
          mvfderiv W.model S.boundaryOriginalMap p v‖ =
        ‖mvfderiv W.model y p v - mvfderiv W.model S.boundaryOriginalMap p v‖ :=
      congrArg (fun u : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) =>
        ‖u - mvfderiv W.model S.boundaryOriginalMap p v‖) hstep
    exact hnorm.trans_le
      ((hprior v).trans (mul_le_mul_of_nonneg_right hbig (Real.sqrt_nonneg _)))

end Step

namespace BoundaryStageChain

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  (C : BoundaryStageChain DP.toBoundaryAugmentedData Kj Ξ Sg eg c cw bcut bder κ)

theorem segment_one (a b' : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    ((1 : ℝ) - 1) • a + (1 : ℝ) • b' = b' := by
  simp

include C in
theorem cutoff_deriv_zero (p : W.Carrier) :
    DifferentiableAt ℝ ((actualSlots S).cutoff 0) (S.boundaryOriginalMap p) ∧
      ‖fderiv ℝ ((actualSlots S).cutoff 0) (S.boundaryOriginalMap p)‖ ≤
        bcut / S.rho p := by
  have hB := C.cutoff_bindings
  exact ⟨(hB.1.1.differentiable (by simp)) _, hB.1.2.2.2.2 p⟩

theorem cutoff_deriv_one (p : W.Carrier) :
    DifferentiableAt ℝ ((actualSlots S).cutoff 1)
        ((actualSlots S).adjust 0 (C.slot 0).map (S.boundaryOriginalMap p)) ∧
      ‖fderiv ℝ ((actualSlots S).cutoff 1)
        ((actualSlots S).adjust 0 (C.slot 0).map (S.boundaryOriginalMap p))‖ ≤
        bcut / S.rho p := by
  have hB := C.cutoff_bindings.2.1
  have h := hB.2.2.2.2 p 1 ⟨zero_le_one, le_rfl⟩
  have e := segment_one (S.boundaryOriginalMap p)
    ((actualSlots S).adjust 0 (C.slot 0).map (S.boundaryOriginalMap p))
  have hpos : 0 < S.scaleMarker
      ((actualSlots S).adjust 0 (C.slot 0).map (S.boundaryOriginalMap p)) :=
    (congrArg (fun z => 0 < S.scaleMarker z) e).mp h.1
  have hd : ‖fderiv ℝ ((actualSlots S).cutoff 1)
      ((actualSlots S).adjust 0 (C.slot 0).map (S.boundaryOriginalMap p))‖ ≤
      bcut / S.rho p :=
    (congrArg (fun z => ‖fderiv ℝ ((actualSlots S).cutoff 1) z‖ ≤ bcut / S.rho p) e).mp
      h.2
  have hopen : IsOpen {z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) |
      0 < S.scaleMarker z} :=
    isOpen_lt continuous_const S.scaleMarker.continuous
  exact ⟨(hB.1.contDiffAt (hopen.mem_nhds hpos)).differentiableAt (by simp), hd⟩

theorem cutoff_deriv_two (p : W.Carrier) :
    DifferentiableAt ℝ ((actualSlots S).cutoff 2)
        ((actualSlots S).adjust 1 (C.slot 1).map
          ((actualSlots S).adjust 0 (C.slot 0).map (S.boundaryOriginalMap p))) ∧
      ‖fderiv ℝ ((actualSlots S).cutoff 2)
        ((actualSlots S).adjust 1 (C.slot 1).map
          ((actualSlots S).adjust 0 (C.slot 0).map (S.boundaryOriginalMap p)))‖ ≤
        bcut / S.rho p := by
  have hB := C.cutoff_bindings.2.2
  have h := hB.2.2.2.2 p 1 ⟨zero_le_one, le_rfl⟩
  have e := segment_one (S.boundaryOriginalMap p)
    ((actualSlots S).adjust 1 (C.slot 1).map
      ((actualSlots S).adjust 0 (C.slot 0).map (S.boundaryOriginalMap p)))
  exact ⟨(hB.1.differentiable (by simp)) _,
    (congrArg (fun z => ‖fderiv ℝ ((actualSlots S).cutoff 2) z‖ ≤ bcut / S.rho p) e).mp h⟩

theorem cutoff_deriv (st : Fin 3) (p : W.Carrier) :
    DifferentiableAt ℝ ((actualSlots S).cutoff st) (C.stage st.castSucc p) ∧
      ‖fderiv ℝ ((actualSlots S).cutoff st) (C.stage st.castSucc p)‖ ≤ bcut / S.rho p := by
  fin_cases st
  · exact C.cutoff_deriv_zero p
  · change DifferentiableAt ℝ _ (C.g₁ p) ∧ ‖fderiv ℝ _ (C.g₁ p)‖ ≤ _
    rw [C.g₁_apply_of_augmentedPlane]
    exact C.cutoff_deriv_one p
  · change DifferentiableAt ℝ _ (C.g₂ p) ∧ ‖fderiv ℝ _ (C.g₂ p)‖ ≤ _
    rw [C.g₂_apply_of_augmentedPlane, C.g₁_apply_of_augmentedPlane]
    exact C.cutoff_deriv_two p

end BoundaryStageChain

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem bder_nonneg (p : W.Carrier) : 0 ≤ bder := by
  by_contra h
  have h : bder < 0 := lt_of_not_ge h
  have hv : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : TangentSpace W.model p) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h0
    simp at h1
  have hpos := g.pos p _ hv
  have h2 : 0 < Real.sqrt (g.inner p (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) := Real.sqrt_pos.mpr hpos
  have h3 := C.deriv_bound p (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have h4 := mul_neg_of_neg_of_pos h h2
  linarith [norm_nonneg (mvfderiv W.model S.boundaryOriginalMap p
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))]

include C in
theorem bcut_nonneg (p : W.Carrier) : 0 ≤ bcut := by
  have h := (norm_nonneg _).trans (C.toChain.cutoff_deriv_zero p).2
  have h2 := mul_nonneg h (S.rho_pos p).le
  rwa [div_mul_cancel₀ _ (S.rho_pos p).ne'] at h2

theorem deriv_stage (st : Fin 3) (p : W.Carrier) {H₀ : ℝ} (hH₀ : 0 ≤ H₀)
    (hprior : ∀ v : TangentSpace W.model p,
      ‖mvfderiv W.model (C.toChain.stage st.castSucc) p v -
          mvfderiv W.model S.boundaryOriginalMap p v‖ ≤ H₀ * Real.sqrt (g.inner p v v))
    (v : TangentSpace W.model p) :
    ‖mvfderiv W.model (C.toChain.stage st.succ) p v -
        mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
      ((5 / 3 * Ξ st * Sg st + (1 + Ξ st) * ![0, c 0, c 1] st) * bcut * (bder + H₀) +
        Ξ st * (bder + H₀) + eg st + 2 * H₀) * Real.sqrt (g.inner p v v) := by
  have hN := C.toChain.numbers
  have hie := C.toChain.input_error st p
  have hE0 : 0 ≤ ![0, c 0, c 1] st := by
    have hc := C.toChain.budgets
    fin_cases st
    · exact le_rfl
    · exact hc.1
    · exact hc.2.2.1
  have hcd := C.toChain.cutoff_deriv st p
  have hk := deriv_step DP (C.toChain.slot st) (hN.1 st).1.le (hN.1 st).2.1
    (C.toChain.cutoff_mem_Icc st) (C.toChain.stage st.castSucc) p
    ((C.stage_smooth st.castSucc).mdifferentiableAt (by simp))
    (C.toChain.loc st p) hE0 hie.2 hie.1 hcd.1 (C.bcut_nonneg p) hcd.2
    (C.bder_nonneg p) (C.deriv_bound p) hH₀ hprior (hN.1 st).2.2.2.1 v
  have hfun : C.toChain.stage st.succ =
      (actualSlots S).adjust st (C.toChain.slot st).map ∘ C.toChain.stage st.castSucc :=
    funext fun q => C.toChain.stage_succ_eq st q
  exact (congrArg (fun f => ‖mvfderiv W.model f p v -
    mvfderiv W.model S.boundaryOriginalMap p v‖) hfun).trans_le hk

theorem deriv_lt_zero (p : W.Carrier) (v : TangentSpace W.model p) :
    ‖mvfderiv W.model (C.toChain.stage (Fin.succ 0)) p v -
        mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
      (5 / 3 * Ξ 0 * Sg 0 * bcut * bder + Ξ 0 * bder + eg 0) * Real.sqrt (g.inner p v v) := by
  have h := C.deriv_stage 0 p le_rfl (fun v => by
    change ‖mvfderiv W.model S.boundaryOriginalMap p v -
      mvfderiv W.model S.boundaryOriginalMap p v‖ ≤ 0 * Real.sqrt (g.inner p v v)
    simp) v
  refine h.trans (le_of_eq ?_)
  simp only [Matrix.cons_val_zero, mul_zero, add_zero]

theorem deriv_lt_one (p : W.Carrier) (v : TangentSpace W.model p) :
    ‖mvfderiv W.model (C.toChain.stage (Fin.succ 1)) p v -
        mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
      ((5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0) * bcut * (bder + c 0) + Ξ 1 * (bder + c 0) + eg 1 +
        2 * c 0) * Real.sqrt (g.inner p v v) := by
  have hN := C.toChain.numbers
  have hd0 : 5 / 3 * Ξ 0 * Sg 0 * bcut * bder + Ξ 0 * bder + eg 0 < c 0 := hN.2.2.2.1
  have hc := C.toChain.budgets
  have h := C.deriv_stage 1 p hc.1 (fun v =>
    (C.deriv_lt_zero p v).trans (mul_le_mul_of_nonneg_right hd0.le (Real.sqrt_nonneg _))) v
  refine h.trans (le_of_eq ?_)
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]

theorem deriv_lt_two (p : W.Carrier) (v : TangentSpace W.model p) :
    ‖mvfderiv W.model (C.toChain.stage (Fin.succ 2)) p v -
        mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
      ((5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1) * bcut * (bder + c 1) + Ξ 2 * (bder + c 1) + eg 2 +
        2 * c 1) * Real.sqrt (g.inner p v v) := by
  have hN := C.toChain.numbers
  have hd1 : (5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0) * bcut * (bder + c 0) + Ξ 1 * (bder + c 0) +
      eg 1 + 2 * c 0 < c 1 := hN.2.2.2.2.2.2.2.2.1
  have hc := C.toChain.budgets
  have h := C.deriv_stage 2 p hc.2.2.1 (fun v =>
    (C.deriv_lt_one p v).trans (mul_le_mul_of_nonneg_right hd1.le (Real.sqrt_nonneg _))) v
  refine h.trans (le_of_eq ?_)
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

theorem stage_derivative_lt :
    ∀ k : Fin 3, ∃ Hd : ℝ, Hd < c k ∧ ∀ (p : W.Carrier) (v : TangentSpace W.model p),
      ‖mvfderiv W.model (C.toChain.stage k.succ) p v -
          mvfderiv W.model S.boundaryOriginalMap p v‖ ≤ Hd * Real.sqrt (g.inner p v v) := by
  have hN := C.toChain.numbers
  intro k
  fin_cases k
  · exact ⟨_, hN.2.2.2.1, C.deriv_lt_zero⟩
  · exact ⟨_, hN.2.2.2.2.2.2.2.2.1, C.deriv_lt_one⟩
  · exact ⟨_, hN.2.2.2.2.2.2.2.2.2.2.2.2.2, C.deriv_lt_two⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
