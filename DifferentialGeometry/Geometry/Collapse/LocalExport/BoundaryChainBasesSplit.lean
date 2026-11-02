import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainEDerivative
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceBaseSplitting
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageSubmersion
import DifferentialGeometry.Geometry.Fibration.StageChainPlateau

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

theorem blockRestrict_of_subset {κ : Type*} {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] [DecidableEq κ] {s t : Finset κ} (hst : s ⊆ t)
    (y : BlockSpace V) :
    blockRestrict s (blockRestrict t y) = blockRestrict s y ∧
      blockRestrict t (blockRestrict s y) = blockRestrict s y := by
  constructor
  · have h := congrArg (fun L => L y) (blockRestrict_comp (V := V) t s)
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [h, Finset.inter_eq_right.mpr hst]
  · have h := congrArg (fun L => L y) (blockRestrict_comp (V := V) s t)
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [h, Finset.inter_eq_left.mpr hst]

theorem notMem_tsupport_of_invariant {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : H →L[ℝ] H) (hP : ∀ y, P (P y) = P y) (f : H → ℝ) (hf : ∀ y, f (P y) = f y) {z : H}
    (hz : z ∉ tsupport f) : P z ∉ tsupport f := by
  rw [notMem_tsupport_iff_eventuallyEq] at hz ⊢
  have hcont : Continuous fun w : H => w + (z - P z) := continuous_id.add continuous_const
  have hmap : Tendsto (fun w : H => w + (z - P z)) (𝓝 (P z)) (𝓝 z) := by
    have h := hcont.tendsto (P z)
    simp only [add_sub_cancel] at h
    exact h
  filter_upwards [hmap.eventually hz] with w hw
  have hd : P (z - P z) = 0 := by rw [map_sub, hP, sub_self]
  have h1 : f w = f (w + (z - P z)) := by
    rw [← hf w, ← hf (w + (z - P z)), map_add, hd, add_zero]
  rw [h1]
  exact hw

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section Slot

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM)

theorem stageTagsAug_two_subset_one :
    (actualSlots S).stageTagsAug 2 ⊆ (actualSlots S).stageTagsAug 1 := by
  intro x hx
  rcases x with t | i
  · exact Finset.inl_mem_disjSum.mpr
      (S.stageTags_two_subset_one (Finset.inl_mem_disjSum.mp hx))
  · exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ i)

theorem stageProj_one_two (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    (actualSlots S).stageProj 2 ((actualSlots S).stageProj 1 y) =
        (actualSlots S).stageProj 2 y ∧
      (actualSlots S).stageProj 1 ((actualSlots S).stageProj 2 y) =
        (actualSlots S).stageProj 2 y ∧
      (actualSlots S).stageProj 1 ((actualSlots S).stageProj 1 y) =
        (actualSlots S).stageProj 1 y := by
  have h21 := blockRestrict_of_subset (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
    (stageTagsAug_two_subset_one S) y
  have h11 := blockRestrict_of_subset (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
    (subset_refl ((actualSlots S).stageTagsAug 1)) y
  exact ⟨h21.1, h21.2, h11.1⟩

theorem cutoff_two_invariant :
    (∀ y, (actualSlots S).cutoff 2 ((actualSlots S).stageProj 1 y) =
      (actualSlots S).cutoff 2 y) ∧
    ∀ y, (actualSlots S).stageProj 1 ((actualSlots S).stageProj 1 y) =
      (actualSlots S).stageProj 1 y :=
  ⟨fun y => cutoffTwo_stageProj S 1 y, fun y => (stageProj_one_two S y).2.2⟩

end Slot

namespace BoundaryStageChain

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  (C : BoundaryStageChain DP.toBoundaryAugmentedData Kj Ξ Sg eg c cw bcut bder κ)

def later : Fin 3 → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) :=
  ![C.Ψ 2 ∘ C.Ψ 1, fun y => (actualSlots S).stageProj 1 (C.Ψ 2 y), id]

theorem Ψ_two_apply (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    C.Ψ 2 z = z + (actualSlots S).cutoff 2 z •
      ((actualSlots S).stageProj 2 ((C.slot 2).map ((actualSlots S).stageProj 2 z)) -
        (actualSlots S).stageProj 2 z) := by
  simp only [BoundaryStageChain.Ψ, BoundaryInteriorSlots.adjust, adjustmentMap_apply,
    stageQ_starProjection]

theorem stageProj_one_Ψ_two
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    (actualSlots S).stageProj 1 (C.Ψ 2 ((actualSlots S).stageProj 1 y)) =
      (actualSlots S).stageProj 1 (C.Ψ 2 y) := by
  have h1 := stageProj_one_two S y
  have hψ : (actualSlots S).cutoff 2 ((actualSlots S).stageProj 1 y) =
      (actualSlots S).cutoff 2 y := cutoffTwo_stageProj S 1 y
  rw [C.Ψ_two_apply, C.Ψ_two_apply, map_add, map_add, map_smul, map_smul,
    map_sub, map_sub, h1.1, h1.2.2, hψ]

theorem factor_zero (p : W.Carrier) :
    (actualSlots S).stageProj 0 (C.E p) =
      (C.Ψ 2 ∘ C.Ψ 1) ((actualSlots S).stageProj 0 (C.g₁ p)) := by
  rw [stageProj_zero, stageProj_zero]
  rfl

theorem factor_one (p : W.Carrier) :
    (actualSlots S).stageProj 1 (C.E p) =
      (actualSlots S).stageProj 1 (C.Ψ 2 ((actualSlots S).stageProj 1 (C.g₂ p))) := by
  rw [C.stageProj_one_Ψ_two]
  rfl

theorem factor (st : Fin 3) (p : W.Carrier) :
    C.stageMap st p = C.later st (C.nativeStageMap st p) := by
  have h0 := C.factor_zero p
  have h1 := C.factor_one p
  refine Fin.cases
    (motive := fun st => C.stageMap st p = C.later st (C.nativeStageMap st p)) ?_ ?_ st
  · simpa only [BoundaryStageChain.stageMap, BoundaryStageChain.nativeStageMap,
      BoundaryStageChain.later, BoundaryStageChain.stage,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ] using h0
  · intro i
    refine Fin.cases
      (motive := fun i : Fin 2 => C.stageMap i.succ p = C.later i.succ (C.nativeStageMap i.succ p))
      ?_ ?_ i
    · exact h1
    · intro j
      refine Fin.cases
        (motive := fun j : Fin 1 => C.stageMap j.succ.succ p = C.later j.succ.succ (C.nativeStageMap j.succ.succ p))
        ?_ ?_ j
      · rfl
      · intro k
        exact Fin.elim0 k

private theorem laterV2_zero_apply_BAUGD (t : S.IntTag)
    (x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    C.later 0 x (Sum.inl t) = (C.Ψ 2 (C.Ψ 1 x)) (Sum.inl t) := by
  simp only [BoundaryStageChain.later, Matrix.cons_val_zero, Function.comp_apply]

private theorem laterV2_one_apply_BAUGD (t : S.IntTag)
    (x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    C.later 1 x (Sum.inl t) =
      (actualSlots S).stageProj 1 (C.Ψ 2 x) (Sum.inl t) := by
  simp only [BoundaryStageChain.later, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem circle_block_BAUGD (j : S.CircleIdx)
    (x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    (C.Ψ 2 (C.Ψ 1 x)) (Sum.inl (Sum.inl j)) = x (Sum.inl (Sum.inl j)) :=
  (adjust_keeps_block S 2 (C.slot 2).map (C.Ψ 1 x) (.inl j)
    (S.circleTag_notMem_stageTags (by decide) j)).trans
    (adjust_keeps_block S 1 (C.slot 1).map x (.inl j)
      (S.circleTag_notMem_stageTags (by decide) j))

private theorem later_retains_circle_BAUGD (j : S.CircleIdx)
    (x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    C.later (S.markerStage (Sum.inl j)) x
        (Sum.inl (S.markerTag (Sum.inl j))) =
      x (Sum.inl (S.markerTag (Sum.inl j))) := by
  simp only [BoundarySupplyCore.markerStage, BoundarySupplyCore.markerTag]
  exact (laterV2_zero_apply_BAUGD C (.inl j) x).trans (circle_block_BAUGD C j x)

private theorem later_retains_slim_BAUGD (j : S.SlimIdx)
    (x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    C.later (S.markerStage (Sum.inr (Sum.inl j))) x
        (Sum.inl (S.markerTag (Sum.inr (Sum.inl j)))) =
      x (Sum.inl (S.markerTag (Sum.inr (Sum.inl j)))) := by
  simp only [BoundarySupplyCore.markerStage, BoundarySupplyCore.markerTag]
  rfl

private theorem later_retains_edgeB_BAUGD (j : S.EdgeIdx)
    (x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    C.later (S.markerStage (Sum.inr (Sum.inr j))) x
        (Sum.inl (S.markerTag (Sum.inr (Sum.inr j)))) =
      x (Sum.inl (S.markerTag (Sum.inr (Sum.inr j)))) := by
  have h2 := adjust_keeps_block S 2 (C.slot 2).map x (S.markerTag (.inr (.inr j)))
    (S.edgeBTag_notMem_stageTags_two j)
  have hmem : (Sum.inl (Sum.inr (Sum.inr (.inl j))) :
        S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∈ (actualSlots S).stageTagsAug 1 :=
    Finset.inl_mem_disjSum.mpr (S.markerTag_mem_stageTags (.inr (.inr j)))
  simp only [BoundarySupplyCore.markerStage, BoundarySupplyCore.markerTag]
  rw [laterV2_one_apply_BAUGD C (.inr (.inr (.inl j))) x]
  change blockRestrict ((actualSlots S).stageTagsAug 1) (C.Ψ 2 x)
    (Sum.inl (Sum.inr (Sum.inr (.inl j)))) = _
  rw [blockRestrict_apply, ite_eq_left hmem]
  exact h2

theorem later_retains (st : Fin 3) (m : S.MarkerIdx) (hm : S.markerStage m = st)
    (x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    C.later st x (Sum.inl (S.markerTag m)) = x (Sum.inl (S.markerTag m)) := by
  rcases m with j | j | j
  · rw [← hm]
    exact later_retains_circle_BAUGD C j x
  · rw [← hm]
    exact later_retains_slim_BAUGD C j x
  · rw [← hm]
    exact later_retains_edgeB_BAUGD C j x

theorem Ψ_contDiffAt_input (st : Fin 3) (hst : st ≠ 0) (p : W.Carrier) :
    ContDiffAt ℝ ∞ (C.Ψ st) (C.stage st.castSucc p) := by
  have hsg : 0 < Sg st := (C.numbers.1 st).2.1
  have hΨ : ∀ (Φ' : BoundaryInteriorSlots S)
      (D' : BoundaryAugmentedData S Φ')
      (C' : BoundaryStageChain D' Kj Ξ Sg eg c cw bcut bder κ) (st' : Fin 3),
      C'.Ψ st' = Φ'.adjust st' (C'.slot st').map := fun _ _ _ _ => rfl
  have hΨeq : C.Ψ st = (actualSlots S).adjust st (C.slot st).map :=
    hΨ (actualSlots S) DP.toBoundaryAugmentedData C st
  refine hΨeq.symm ▸ ?_
  by_cases hz : C.stage st.castSucc p ∈ tsupport ((actualSlots S).cutoff st)
  · have hie := C.input_error st p
    obtain ⟨-, h⟩ := current_input_generic DP (C.slot st) hsg
      (C.cutoff_mem_Icc st) (C.stage st.castSucc p) p (C.loc st p) hie.2 hie.1
    obtain ⟨q, -, -, hx, hr1, -, htube, -, -⟩ := h hz
    have hrpos : 0 < DP.stageRadius st (Sg st)
        ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) := by
      exact lt_of_lt_of_le
        (mul_pos (show (0 : ℝ) < 3 / 5 by norm_num)
          (mul_pos hsg (S.rho_pos q.val))) hr1
    have hz' : ‖(actualSlots S).stageProj st (C.stage st.castSucc p) -
        (actualSlots S).stageProj st (S.boundaryOriginalMap q.val)‖ <
        DP.stageRadius st (Sg st)
          ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) :=
      lt_of_le_of_lt htube (half_lt_self hrpos)
    have hψ : ContDiffAt ℝ ∞ ((actualSlots S).cutoff st) (C.stage st.castSucc p) := by
      have hB := C.cutoff_bindings
      have hmem : st = 1 ∨ st = 2 := by
        revert hst
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) st
        · intro hst
          exact absurd rfl hst
        · intro _
          exact Or.inl rfl
        · intro _
          exact Or.inr rfl
      rcases hmem with h | h
      · rw [h]
        have hstage : C.stage (1 : Fin 3).castSucc p =
            (actualSlots S).adjust 0 (C.slot 0).map (S.boundaryOriginalMap p) :=
          (show C.stage (1 : Fin 3).castSucc p = C.g₁ p from rfl).trans
            (C.g₁_apply_of_augmentedPlane p)
        refine hstage.symm ▸ ?_
        have h1 := hB.2.1.2.2.2.2 p 1 ⟨zero_le_one, le_rfl⟩
        have e := segment_one (S.boundaryOriginalMap p)
          ((actualSlots S).adjust 0 (C.slot 0).map (S.boundaryOriginalMap p))
        have hpos : 0 < S.scaleMarker
            ((actualSlots S).adjust 0 (C.slot 0).map (S.boundaryOriginalMap p)) :=
          (congrArg (fun z => 0 < S.scaleMarker z) e).mp h1.1
        have hopen : IsOpen {z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) |
            0 < S.scaleMarker z} :=
          isOpen_lt continuous_const S.scaleMarker.continuous
        exact hB.2.1.1.contDiffAt (hopen.mem_nhds hpos)
      · rw [h]
        exact hB.2.2.1.contDiffAt
    exact adjust_contDiffAt (C.slot st) hx rfl hz' hψ
  · exact adjust_contDiffAt_of_notMem st _ hz

theorem Ψ_two_contDiffAt_proj (p : W.Carrier) :
    ContDiffAt ℝ ∞ (C.Ψ 2) ((actualSlots S).stageProj 1 (C.g₂ p)) := by
  have hN := C.numbers
  have hie := C.input_error 2 p
  by_cases hz : C.g₂ p ∈ tsupport ((actualSlots S).cutoff 2)
  · obtain ⟨-, h⟩ := current_input_generic DP (C.slot 2) (hN.1 2).2.1
      (C.cutoff_mem_Icc 2) (C.g₂ p) p (C.loc 2 p) hie.2 hie.1
    obtain ⟨q, -, -, hx, hr1, -, htube, -, -⟩ := h hz
    have hrpos : 0 < DP.stageRadius 2 (Sg 2)
        ((actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val)) := by
      exact lt_of_lt_of_le
        (mul_pos (show (0 : ℝ) < 3 / 5 by norm_num)
          (mul_pos (hN.1 2).2.1 (S.rho_pos q.val))) hr1
    have hz' : ‖(actualSlots S).stageProj 2 ((actualSlots S).stageProj 1 (C.g₂ p)) -
        (actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val)‖ <
        DP.stageRadius 2 (Sg 2)
          ((actualSlots S).stageProj 2 (S.boundaryOriginalMap q.val)) := by
      rw [(stageProj_one_two S (C.g₂ p)).1]
      exact lt_of_le_of_lt htube (half_lt_self hrpos)
    exact adjust_contDiffAt (C.slot 2) hx rfl hz' C.cutoff_bindings.2.2.1.contDiffAt
  · have hinv := cutoff_two_invariant S
    have hz2 := notMem_tsupport_of_invariant ((actualSlots S).stageProj 1) hinv.2
      ((actualSlots S).cutoff 2) hinv.1 hz
    exact adjust_contDiffAt_of_notMem 2 _ hz2

theorem later_contDiffAt_zero (p : W.Carrier) :
    ContDiffAt ℝ ∞ (C.Ψ 2 ∘ C.Ψ 1) ((actualSlots S).stageProj 0 (C.g₁ p)) := by
  rw [stageProj_zero]
  have h1 := C.Ψ_contDiffAt_input 1 (by decide) p
  have h2 := C.Ψ_contDiffAt_input 2 (by decide) p
  exact h2.comp (C.g₁ p) h1

theorem later_contDiffAt_one (p : W.Carrier) :
    ContDiffAt ℝ ∞ (fun y => (actualSlots S).stageProj 1 (C.Ψ 2 y))
      ((actualSlots S).stageProj 1 (C.g₂ p)) :=
  ((actualSlots S).stageProj 1).contDiff.contDiffAt.comp _ (C.Ψ_two_contDiffAt_proj p)

theorem later_contDiffAt (st : Fin 3) (p : W.Carrier) :
    ContDiffAt ℝ ∞ (C.later st) (C.nativeStageMap st p) := by
  have h0 := C.later_contDiffAt_zero p
  have h1 := C.later_contDiffAt_one p
  refine Fin.cases
    (motive := fun st => ContDiffAt ℝ ∞ (C.later st) (C.nativeStageMap st p)) ?_ ?_ st
  · simpa only [BoundaryStageChain.later, BoundaryStageChain.nativeStageMap,
      BoundaryStageChain.stage, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_succ] using h0
  · intro i
    refine Fin.cases
      (motive := fun i : Fin 2 =>
        ContDiffAt ℝ ∞ (C.later i.succ) (C.nativeStageMap i.succ p)) ?_ ?_ i
    · exact h1
    · intro j
      refine Fin.cases
        (motive := fun j : Fin 1 =>
          ContDiffAt ℝ ∞ (C.later j.succ.succ)
            (C.nativeStageMap j.succ.succ p)) ?_ ?_ j
      · exact contDiffAt_id
      · intro k
        exact Fin.elim0 k

theorem native_eq (st : Fin 3) (p : W.Carrier) :
    C.nativeStageMap st p = ((actualSlots S).stageQ st).starProjection
      ((actualSlots S).adjust st (C.slot st).map (C.stage st.castSucc p)) :=
  (congrArg ((actualSlots S).stageProj st) (C.stage_succ_eq st p)).trans
    (DFunLike.congr_fun (stageQ_starProjection (Φ := actualSlots S) st) _).symm

theorem native_plateau (st : Fin 3) (p : W.Carrier)
    (hψ : (actualSlots S).cutoff st (C.stage st.castSucc p) = 1) :
    C.nativeStageMap st p = ((actualSlots S).stageQ st).starProjection
      ((C.slot st).map (((actualSlots S).stageQ st).starProjection
        (C.stage st.castSucc p))) :=
  (C.native_eq st p).trans
    (_root_.DifferentialGeometry.Geometry.Collapse.StageChain.starProjection_adjust_of_one _ (C.slot st).map _ hψ)

theorem input_mem_omega (st : Fin 3) (p : W.Carrier)
    (hz : C.stage st.castSucc p ∈ tsupport ((actualSlots S).cutoff st)) :
    ((actualSlots S).stageQ st).starProjection (C.stage st.castSucc p) ∈
      cloudDomain ((actualSlots S).stageCloud st) (DP.stageRadius st (Sg st)) := by
  have hN := C.numbers
  have hie := C.input_error st p
  have hgen := (current_input_generic DP (C.slot st) (hN.1 st).2.1
    (C.cutoff_mem_Icc st) (C.stage st.castSucc p) p (C.loc st p) hie.2
      hie.1).2 hz
  obtain ⟨q, -, -, hx, hr1, -, htube, -, -⟩ := hgen
  have hrpos : 0 < DP.stageRadius st (Sg st)
      ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)) := by
    exact lt_of_lt_of_le
      (mul_pos (show (0 : ℝ) < 3 / 5 by norm_num)
        (mul_pos (hN.1 st).2.1 (S.rho_pos q.val))) hr1
  have hπy : ((actualSlots S).stageQ st).starProjection (C.stage st.castSucc p) =
      (actualSlots S).stageProj st (C.stage st.castSucc p) :=
    DFunLike.congr_fun (stageQ_starProjection (Φ := actualSlots S) st) _
  refine mem_cloudDomain_of_mem hx ?_
  rw [hπy, mem_ball, dist_eq_norm]
  exact lt_of_le_of_lt htube (half_lt_self hrpos)

theorem native_scope (st : Fin 3)
    (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st)
      ((actualSlots S).stageCloud st) ((actualSlots S).stageCloudEnlarged st)
      (DP.stageRadius st (Sg st)) (DP.stagePlane st))
    (h : C.slot st = .active O) (p : W.Carrier)
    (hψ : (actualSlots S).cutoff st (C.stage st.castSucc p) = 1) :
    C.nativeStageMap st p ∈
      cloudZeroSet (Ξ st) (DP.stageRadius st (Sg st)) (DP.stagePlane st) O.hI := by
  have hz : C.stage st.castSucc p ∈ tsupport ((actualSlots S).cutoff st) :=
    subset_tsupport _ (Function.mem_support.mpr (by rw [hψ]; exact one_ne_zero))
  have hZ := O.ambient_mem (C.input_mem_omega st p hz)
  have hZQ : O.zeroSet ⊆ (actualSlots S).stageQ st :=
    O.zeroSet_subset_stageQ _ (fun x hx => by
      obtain ⟨q', -, rfl⟩ := hx
      exact stageProj_mem_stageQ st _) (DP.plane_le_stageQ st)
  have hm : (C.slot st).map = O.ambient := by rw [h]; rfl
  have e := (C.native_plateau st p hψ).trans (congrArg (fun f =>
    ((actualSlots S).stageQ st).starProjection
      (f (((actualSlots S).stageQ st).starProjection (C.stage st.castSucc p)))) hm)
  have e2 := Submodule.starProjection_eq_self_iff.mpr (hZQ hZ)
  exact (e.trans e2).symm ▸ hZ

def laterSplit (source : Fin 3 → Set W.Carrier)
    (base : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
    (hplateau : ∀ st, ∀ p ∈ source st,
      (actualSlots S).cutoff st (C.stage st.castSucc p) = 1)
    (hbase : ∀ st, base st = C.later st '' (C.nativeStageMap st '' source st))
    (hemb : ∀ st, Topology.IsEmbedding
      (fun x : C.nativeStageMap st '' source st => C.later st x)) :
    BoundaryLaterSplit C source base where
  nativeBase := fun st => C.nativeStageMap st '' source st
  later := C.later
  native_image_eq := fun _ => rfl
  native_scope := fun st O h => by
    rintro _ ⟨p, hp, rfl⟩
    exact C.native_scope st O h p (hplateau st p hp)
  base_eq := hbase
  stageMap_eq_later_nativeStageMap := C.factor
  later_last := rfl
  later_isEmbedding := hemb
  later_contDiffAt := fun st y hy => by
    obtain ⟨p, -, rfl⟩ := hy
    exact C.later_contDiffAt st p
  later_retains := C.later_retains

end BoundaryStageChain

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem continuous_stageMap (st : Fin 3) : Continuous (C.toChain.stageMap st) :=
  ((actualSlots S).stageProj st).continuous.comp (C.stage_smooth 3).continuous

theorem proper_of_source_eq (source : Fin 3 → Set W.Carrier)
    (base : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
    (h0 : source 0 = C.toChain.stageMap 0 ⁻¹' base 0)
    (h1 : source 1 = C.toChain.stageMap 1 ⁻¹' base 1 ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ})
    (h2 : source 2 = C.toChain.stageMap 2 ⁻¹' base 2) :
    ∀ st, ∀ Kc ⊆ base st, IsCompact Kc →
      IsCompact (source st ∩ C.toChain.stageMap st ⁻¹' Kc) := by
  have hT : IsClosed {p : W.Carrier | C.toChain.heightRatio p ≤ 4 * Δ} :=
    isClosed_le C.continuous_heightRatio continuous_const
  have key : ∀ (st : Fin 3) (Kc Bb : Set (BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count))), Kc ⊆ Bb → IsCompact Kc →
      IsClosed (C.toChain.stageMap st ⁻¹' Kc) ∧
        C.toChain.stageMap st ⁻¹' Bb ∩ C.toChain.stageMap st ⁻¹' Kc =
          C.toChain.stageMap st ⁻¹' Kc := fun st Kc Bb hB hcomp =>
    ⟨hcomp.isClosed.preimage (C.continuous_stageMap st),
      inter_eq_right.mpr (preimage_mono hB)⟩
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))
  · intro Kc hKc hcomp
    obtain ⟨hcl, he⟩ := key 0 Kc (base 0) hKc hcomp
    change IsCompact (source 0 ∩ C.toChain.stageMap 0 ⁻¹' Kc)
    rw [h0, he]
    exact hcl.isCompact
  · intro Kc hKc hcomp
    obtain ⟨hcl, he⟩ := key 1 Kc (base 1) hKc hcomp
    change IsCompact (source 1 ∩ C.toChain.stageMap 1 ⁻¹' Kc)
    rw [h1, inter_right_comm, he]
    exact (hcl.inter hT).isCompact
  · intro Kc hKc hcomp
    obtain ⟨hcl, he⟩ := key 2 Kc (base 2) hKc hcomp
    change IsCompact (source 2 ∩ C.toChain.stageMap 2 ⁻¹' Kc)
    rw [h2, he]
    exact hcl.isCompact

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
