module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleFaceSaturation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParent
public import DifferentialGeometry.Topology.Ehresmann.ArcInteriorOpen
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.LocalRowsLayer

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem mem_slimEnd_of_frontier_piece {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    {p : W.Carrier} (hpS : p ∈ frontier Kc.piece) (hpM₁ : p ∉ frontier C.toChain.zeroDomainCuspCoreInteriorComplement)
    (hpM₂ : p ∈ Kc.M₂) :
    ∃ (j : Fin Kc.arcCount) (e : Bool), p ∈ Kc.edgeFaceSet (Sum.inr (Sum.inr (j, e))) := by
  have hSc : IsClosed Kc.piece := by
    rw [← Kc.closure_interior_piece]
    exact isClosed_closure
  have hpP : p ∈ Kc.piece := hSc.frontier_subset hpS
  obtain ⟨hpX, ⟨hpK, -⟩⟩ := hpP
  obtain ⟨j, hj⟩ := mem_iUnion.mp hpK
  obtain ⟨t, ht01, htp⟩ := hj
  by_cases ht0 : t = 0
  · refine ⟨j, false, hpX, ?_⟩
    change C.toChain.stageMap 2 p = Kc.arc j (CompactSlimChoice.arcEnd false)
    simp only [CompactSlimChoice.arcEnd, Bool.false_eq_true, ↓reduceIte]
    rw [← htp, ht0]
  by_cases ht1 : t = 1
  · refine ⟨j, true, hpX, ?_⟩
    change C.toChain.stageMap 2 p = Kc.arc j (CompactSlimChoice.arcEnd true)
    simp only [CompactSlimChoice.arcEnd, ↓reduceIte]
    rw [← htp, ht1]
  exfalso
  have htI : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht01.1 (Ne.symm ht0), lt_of_le_of_ne ht01.2 ht1⟩
  have hyB : C.toChain.stageMap 2 p ∈ Bs.base 2 := Bs.image_eq 2 ▸ mem_image_of_mem _ hpX
  obtain ⟨σ, O, h0, hσ, hO, hrσ⟩ : ∃ (σ : EuclideanSpace ℝ (Fin 1) →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))),
      σ 0 = C.toChain.stageMap 2 p ∧ IsEmbedding σ ∧ IsOpen O ∧ range σ = Bs.base 2 ∩ O := by
    rcases WF.slim_chart _ hyB with h | h
    · obtain ⟨σ, -, O, h0, -, hσ, -, hO, hrσ, -⟩ := h
      exact ⟨σ, O, h0, hσ, hO, hrσ⟩
    · obtain ⟨σ, -, O, h0, -, hσ, -, hO, hrσ, -⟩ := h
      exact ⟨σ, O, h0, hσ, hO, hrσ⟩
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm
  have hs : IsEmbedding (σ ∘ e) := hσ.comp e.toHomeomorph.isEmbedding
  have hsr : range (σ ∘ e) = Bs.base 2 ∩ O := by
    rw [e.surjective.range_comp]
    exact hrσ
  have hyO : Kc.arc j t ∈ O := by
    have : σ 0 ∈ range σ := mem_range_self 0
    rw [hrσ, h0, ← htp] at this
    exact this.2
  obtain ⟨N, hN, hyN, hNB⟩ := exists_open_nbhd_arc_subset hs hO hsr
    (Kc.arc_smooth j).continuousOn (Kc.arc_injOn j) (Kc.arc_subset_base j) htI hyO
  have hpM1 : p ∈ interior C.toChain.zeroDomainCuspCoreInteriorComplement := by
    rw [← self_sdiff_frontier]
    exact ⟨hpM₂.1, hpM₁⟩
  have hf₃ : Continuous (C.toChain.stageMap 2) := (C.contMDiff_stageMap 2).continuous
  have hG : IsOpen (Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹' N ∩ interior C.toChain.zeroDomainCuspCoreInteriorComplement) :=
    ((Bs.isOpen_source 2 (by decide)).inter (hN.preimage hf₃)).inter isOpen_interior
  have hpG : p ∈ Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹' N ∩ interior C.toChain.zeroDomainCuspCoreInteriorComplement :=
    ⟨⟨hpX, by rw [mem_preimage, ← htp]; exact hyN⟩, hpM1⟩
  have hGS : Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹' N ∩ interior C.toChain.zeroDomainCuspCoreInteriorComplement ⊆ Kc.piece := by
    rintro q ⟨⟨hqX, hqN⟩, hqM⟩
    have hqB : C.toChain.stageMap 2 q ∈ Bs.base 2 := Bs.image_eq 2 ▸ mem_image_of_mem _ hqX
    obtain ⟨t', ht', hq'⟩ := hNB ⟨hqN, hqB⟩
    exact ⟨hqX, mem_iUnion.mpr ⟨j, t', ht', hq'⟩, q, ⟨interior_subset hqM, hqX⟩, rfl⟩
  exact hpS.2 (interior_maximal hGS hG hpG)

theorem exists_label_of_mem_frontier_M₂ {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) {p : W.Carrier}
    (hp : p ∈ frontier Kc.M₂) (hpM : p ∈ Kc.M₂) : ∃ ℓ, p ∈ Kc.edgeFaceSet ℓ := by
  obtain ⟨-, hG2', -⟩ := slimCut_faces Z Kc.slimCut
  have hG2 : frontier Kc.M₂ = (frontier C.toChain.zeroDomainCuspCoreInteriorComplement \ Kc.piece) ∪
      (frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement) := hG2'
  have hF4c := C.frontier_M₁ Z hrd hrd4 hrdc hprem hθ
  rw [hG2] at hp
  rcases hp with ⟨hp1, -⟩ | ⟨hp1, hp2⟩
  · rw [hF4c] at hp1
    rcases hp1 with hp1 | hp1
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hp1
      exact ⟨Sum.inl k, hk⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hp1
      exact ⟨Sum.inr (Sum.inl i), hi⟩
  · obtain ⟨j, e, h⟩ := C.mem_slimEnd_of_frontier_piece WF Kc hp1 hp2 hpM
    exact ⟨_, h⟩

theorem interiorConfig_localData {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    (hRP : Kc.edgePiece ∩ Kc.remainder ⊆ Kc.verticalFace) (hPe : IsClosed Kc.edgePiece)
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.toChain.stageMap 0 '' Kc.remainder) (hL : circleLabelsAt Kc y = ∅) :
    ∃ (U : Set W.Carrier) (O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
      (φ : CircleFaceLabel Kc →
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
      IsOpen U ∧ Bs.fibre 0 y ⊆ U ∧ IsOpen O ∧ y ∈ O ∧
      (∀ f ∈ circleLabelsAt Kc y, ContDiffOn ℝ ∞ (φ f) O ∧ φ f y = 0) ∧
      (∀ p ∈ Bs.source 0 ∩ U, p ∈ Kc.remainder ↔
        ∀ f ∈ circleLabelsAt Kc y, φ f (C.toChain.stageMap 0 p) ≤ 0) ∧
      (∀ f ∈ circleLabelsAt Kc y, ∀ p ∈ Kc.remainder ∩ U,
        p ∈ circleFaceSet Kc f ↔ φ f (C.toChain.stageMap 0 p) = 0) ∧
      (∀ p ∈ Bs.fibre 0 y, Surjective fun v : TangentSpace W.model p =>
        fun f : circleLabelsAt Kc y =>
          mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v) := by
  have hFM : Bs.fibre 0 y ⊆ Kc.M₂ := circleFibre_subset_M₂ hsat hy
  have hFR : Bs.fibre 0 y ⊆ Kc.remainder := circleFibre_subset_remainder hsat hy
  have hdisj := C.fibre_disjoint_faces_of_labels_empty hFM hL
  have hFint : ∀ q ∈ Bs.fibre 0 y, q ∈ interior Kc.M₂ := by
    intro q hq
    rw [← self_sdiff_frontier]
    refine ⟨hFM hq, fun hqf => ?_⟩
    obtain ⟨ℓ, hℓ⟩ := C.exists_label_of_mem_frontier_M₂ WF Z hrd hrd4 hrdc hprem hθ Kc hqf
      (hFM hq)
    exact Set.disjoint_left.mp (hdisj (Sum.inl ℓ)) hq hℓ
  have hFP : ∀ q ∈ Bs.fibre 0 y, q ∉ Kc.edgePiece := fun q hq hqP =>
    Set.disjoint_left.mp (hdisj (Sum.inr ())) hq (hRP ⟨hqP, hFR hq⟩)
  have hnone : ∀ f, f ∉ circleLabelsAt Kc y := fun f hf => by
    rw [hL] at hf
    exact Finset.notMem_empty f hf
  refine ⟨interior Kc.M₂ ∩ Kc.edgePieceᶜ, univ, fun _ _ => 0,
    isOpen_interior.inter hPe.isOpen_compl, fun q hq => ⟨hFint q hq, hFP q hq⟩, isOpen_univ,
    mem_univ y, fun f hf => absurd hf (hnone f), ?_, fun f hf => absurd hf (hnone f), ?_⟩
  · rintro p ⟨-, hpint, hpP⟩
    refine ⟨fun _ f hf => absurd hf (hnone f), fun _ => ?_⟩
    exact ⟨interior_subset hpint, fun hrel => hpP (relInterior_subset_right _ _ hrel)⟩
  · intro p _ wv
    exact ⟨0, funext fun f => absurd f.2 (hnone f.1)⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse

namespace BoundaryCircle

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : BoundaryStage.Slots P M F} {D : BoundaryStage.AugmentedData P M Bscale F Φ}
  {Γ Sg eg : Fin 3 → ℝ} {DP : BoundaryStage.AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

local notation "BI" => BoundaryStage.BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)
local notation "BA" => BoundaryAmbient BI (Fin P.cusp.count)



theorem mem_slimEnd_of_frontier_piece
    (C : BoundaryStage.WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = BoundaryStage.boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : BoundaryStage.MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        BoundaryStage.markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      BoundaryStage.markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : BoundaryStage.Bases C.toChain}
    (WF : BoundaryStage.BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : BoundaryStage.CompactSlimChoice Bs)
    {p : W.Carrier} (hpS : p ∈ frontier Kc.piece) (hpM₁ : p ∉ frontier C.toChain.zeroDomainCuspCoreInteriorComplement)
    (hpM₂ : p ∈ Kc.M₂) :
    ∃ (j : Fin Kc.arcCount) (e : Bool), p ∈ Kc.edgeFaceSet (Sum.inr (Sum.inr (j, e)))  := by
  have hSc : IsClosed Kc.piece := by
    rw [← Kc.closure_interior_piece]
    exact isClosed_closure
  have hpP : p ∈ Kc.piece := hSc.frontier_subset hpS
  obtain ⟨hpX, ⟨hpK, -⟩⟩ := hpP
  obtain ⟨j, hj⟩ := mem_iUnion.mp hpK
  obtain ⟨t, ht01, htp⟩ := hj
  by_cases ht0 : t = 0
  · refine ⟨j, false, hpX, ?_⟩
    change C.toChain.stageMap 2 p = Kc.arc j (BoundaryStage.CompactSlimChoice.arcEnd false)
    simp only [BoundaryStage.CompactSlimChoice.arcEnd, Bool.false_eq_true, ↓reduceIte]
    rw [← htp, ht0]
  by_cases ht1 : t = 1
  · refine ⟨j, true, hpX, ?_⟩
    change C.toChain.stageMap 2 p = Kc.arc j (BoundaryStage.CompactSlimChoice.arcEnd true)
    simp only [BoundaryStage.CompactSlimChoice.arcEnd, ↓reduceIte]
    rw [← htp, ht1]
  exfalso
  have htI : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht01.1 (Ne.symm ht0), lt_of_le_of_ne ht01.2 ht1⟩
  have hyB : C.toChain.stageMap 2 p ∈ Bs.base 2 := Bs.image_eq 2 ▸ mem_image_of_mem _ hpX
  obtain ⟨σ, O, h0, hσ, hO, hrσ⟩ : ∃ (σ : EuclideanSpace ℝ (Fin 1) →
      BoundaryAmbient BI (Fin P.cusp.count))
      (O : Set (BoundaryAmbient BI (Fin P.cusp.count))),
      σ 0 = C.toChain.stageMap 2 p ∧ IsEmbedding σ ∧ IsOpen O ∧ range σ = Bs.base 2 ∩ O := by
    rcases WF.slim_chart _ hyB with h | h
    · obtain ⟨σ, -, O, h0, -, hσ, -, hO, hrσ, -⟩ := h
      exact ⟨σ, O, h0, hσ, hO, hrσ⟩
    · obtain ⟨σ, -, O, h0, -, hσ, -, hO, hrσ, -⟩ := h
      exact ⟨σ, O, h0, hσ, hO, hrσ⟩
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm
  have hs : IsEmbedding (σ ∘ e) := hσ.comp e.toHomeomorph.isEmbedding
  have hsr : range (σ ∘ e) = Bs.base 2 ∩ O := by
    rw [e.surjective.range_comp]
    exact hrσ
  have hyO : Kc.arc j t ∈ O := by
    have : σ 0 ∈ range σ := mem_range_self 0
    rw [hrσ, h0, ← htp] at this
    exact this.2
  obtain ⟨N, hN, hyN, hNB⟩ := exists_open_nbhd_arc_subset hs hO hsr
    (Kc.arc_smooth j).continuousOn (Kc.arc_injOn j) (Kc.arc_subset_base j) htI hyO
  have hpM1 : p ∈ interior C.toChain.zeroDomainCuspCoreInteriorComplement := by
    rw [← self_sdiff_frontier]
    exact ⟨hpM₂.1, hpM₁⟩
  have hf₃ : Continuous (C.toChain.stageMap 2) := (BoundaryStage.FacesLabelsLayer.BoundaryStageChainWithBounds.contMDiff_stageMap C hmap hcore htr hztm 2).continuous
  have hG : IsOpen (Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹' N ∩ interior C.toChain.zeroDomainCuspCoreInteriorComplement) :=
    ((Bs.isOpen_source 2 (by decide)).inter (hN.preimage hf₃)).inter isOpen_interior
  have hpG : p ∈ Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹' N ∩ interior C.toChain.zeroDomainCuspCoreInteriorComplement :=
    ⟨⟨hpX, by rw [mem_preimage, ← htp]; exact hyN⟩, hpM1⟩
  have hGS : Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹' N ∩ interior C.toChain.zeroDomainCuspCoreInteriorComplement ⊆ Kc.piece := by
    rintro q ⟨⟨hqX, hqN⟩, hqM⟩
    have hqB : C.toChain.stageMap 2 q ∈ Bs.base 2 := Bs.image_eq 2 ▸ mem_image_of_mem _ hqX
    obtain ⟨t', ht', hq'⟩ := hNB ⟨hqN, hqB⟩
    exact ⟨hqX, mem_iUnion.mpr ⟨j, t', ht', hq'⟩, q, ⟨interior_subset hqM, hqX⟩, rfl⟩
  exact hpS.2 (interior_maximal hGS hG hpG)


theorem exists_label_of_mem_frontier_M₂
    (C : BoundaryStage.WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = BoundaryStage.boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = BoundaryStage.circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = BoundaryStage.edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = BoundaryStage.slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : BoundaryStage.MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        BoundaryStage.markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      BoundaryStage.markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : BoundaryStage.ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      BoundaryStage.zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : BoundaryStage.Bases C.toChain}
    (WF : BoundaryStage.BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryStage.BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : BoundaryStage.CompactSlimChoice Bs) {p : W.Carrier}
    (hp : p ∈ frontier Kc.M₂) (hpM : p ∈ Kc.M₂) : ∃ ℓ, p ∈ Kc.edgeFaceSet ℓ  := by
  obtain ⟨-, hG2', -⟩ := BoundaryStage.slimCut_faces Z Kc.slimCut
  have hG2 : frontier Kc.M₂ = (frontier C.toChain.zeroDomainCuspCoreInteriorComplement \ Kc.piece) ∪
      (frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement) := hG2'
  have hF4c := C.frontier_M₁ hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ
  rw [hG2] at hp
  rcases hp with ⟨hp1, -⟩ | ⟨hp1, hp2⟩
  · rw [hF4c] at hp1
    rcases hp1 with hp1 | hp1
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hp1
      exact ⟨Sum.inl k, hk⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hp1
      exact ⟨Sum.inr (Sum.inl i), hi⟩
  · obtain ⟨j, e, h⟩ := mem_slimEnd_of_frontier_piece C hmap hcore htr hztm WF Kc hp1 hp2 hpM
    exact ⟨_, h⟩


theorem interiorConfig_localData
    (C : BoundaryStage.WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (h0 : Φ.stageTags 0 = Finset.univ)
    (hmap : Φ.stageMap = BoundaryStage.boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = BoundaryStage.circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = BoundaryStage.edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = BoundaryStage.slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : BoundaryStage.MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        BoundaryStage.markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      BoundaryStage.markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : BoundaryStage.ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      BoundaryStage.zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : BoundaryStage.Bases C.toChain}
    (WF : BoundaryStage.BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryStage.BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : BoundaryStage.CompactSlimChoice Bs)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    (hRP : Kc.edgePiece ∩ Kc.remainder ⊆ Kc.verticalFace) (hPe : IsClosed Kc.edgePiece)
    {y : BoundaryAmbient BI (Fin P.cusp.count)}
    (hy : y ∈ C.toChain.stageMap 0 '' Kc.remainder) (hL : BoundaryStage.circleLabelsAt Kc y = ∅) :
    ∃ (U : Set W.Carrier) (O : Set (BoundaryAmbient BI (Fin P.cusp.count)))
      (φ : BoundaryStage.CircleFaceLabel Kc →
        BoundaryAmbient BI (Fin P.cusp.count) → ℝ),
      IsOpen U ∧ Bs.fibre 0 y ⊆ U ∧ IsOpen O ∧ y ∈ O ∧
      (∀ f ∈ BoundaryStage.circleLabelsAt Kc y, ContDiffOn ℝ ∞ (φ f) O ∧ φ f y = 0) ∧
      (∀ p ∈ Bs.source 0 ∩ U, p ∈ Kc.remainder ↔
        ∀ f ∈ BoundaryStage.circleLabelsAt Kc y, φ f (C.toChain.stageMap 0 p) ≤ 0) ∧
      (∀ f ∈ BoundaryStage.circleLabelsAt Kc y, ∀ p ∈ Kc.remainder ∩ U,
        p ∈ BoundaryStage.circleFaceSet Kc f ↔ φ f (C.toChain.stageMap 0 p) = 0) ∧
      (∀ p ∈ Bs.fibre 0 y, Surjective fun v : TangentSpace W.model p =>
        fun f : BoundaryStage.circleLabelsAt Kc y =>
          mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v)  := by
  have hFM : Bs.fibre 0 y ⊆ Kc.M₂ := BoundaryStage.circleFibre_subset_M₂ hsat hy
  have hFR : Bs.fibre 0 y ⊆ Kc.remainder := BoundaryStage.circleFibre_subset_remainder hsat hy
  have hdisj := BoundaryStage.fibre_disjoint_faces_of_labels_empty C h0 hFM hL
  have hFint : ∀ q ∈ Bs.fibre 0 y, q ∈ interior Kc.M₂ := by
    intro q hq
    rw [← self_sdiff_frontier]
    refine ⟨hFM hq, fun hqf => ?_⟩
    obtain ⟨ℓ, hℓ⟩ := exists_label_of_mem_frontier_M₂ C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm WF Z hrd hrd4 hrdc hprem hθ Kc hqf
      (hFM hq)
    exact Set.disjoint_left.mp (hdisj (Sum.inl ℓ)) hq hℓ
  have hFP : ∀ q ∈ Bs.fibre 0 y, q ∉ Kc.edgePiece := fun q hq hqP =>
    Set.disjoint_left.mp (hdisj (Sum.inr ())) hq (hRP ⟨hqP, hFR hq⟩)
  have hnone : ∀ f, f ∉ BoundaryStage.circleLabelsAt Kc y := fun f hf => by
    rw [hL] at hf
    exact Finset.notMem_empty f hf
  refine ⟨interior Kc.M₂ ∩ Kc.edgePieceᶜ, univ, fun _ _ => 0,
    isOpen_interior.inter hPe.isOpen_compl, fun q hq => ⟨hFint q hq, hFP q hq⟩, isOpen_univ,
    mem_univ y, fun f hf => absurd hf (hnone f), ?_, fun f hf => absurd hf (hnone f), ?_⟩
  · rintro p ⟨-, hpint, hpP⟩
    refine ⟨fun _ f hf => absurd hf (hnone f), fun _ => ?_⟩
    exact ⟨interior_subset hpint, fun hrel => hpP (relInterior_subset_right _ _ hrel)⟩
  · intro p _ wv
    exact ⟨0, funext fun f => absurd f.2 (hnone f.1)⟩





end BoundaryCircle

end DifferentialGeometry.Geometry.Collapse
