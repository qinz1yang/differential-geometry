module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainWithBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceCorollaries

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
  have hP := stageQ_starProjection (Φ := actualSlots S) st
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

include C in
theorem norm_mvfderiv_boundaryOriginalMap_le :
    ∀ (p : W.Carrier) (v : TangentSpace W.model p),
      ‖mvfderiv W.model S.boundaryOriginalMap p v‖ ≤ bder * Real.sqrt (g.inner p v v) :=
  C.deriv_bound

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
