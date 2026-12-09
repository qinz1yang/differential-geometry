module

public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeFaceStructure
public import DifferentialGeometry.Topology.RelativeInterior.RelativeInteriorRemovalEdge
public import DifferentialGeometry.Topology.Attachment.ClosedCellConnected

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

section EdgePieces

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

section Pieces

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

abbrev edgeA
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (K₃ : SmoothCompactOneDomain C.slimBs) (Δ : ℝ) : Set X :=
  C.edgeCarrier K₃ ∩ Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ}

abbrev edgeOuterRegion
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (K₃ : SmoothCompactOneDomain C.slimBs) (Δ : ℝ) : Set X :=
  C.edgeCarrier K₃ \ Subtype.val '' interior
    (Subtype.val ⁻¹' C.edgeA K₃ Δ : Set (C.edgeCarrier K₃))

abbrev edgePieceOver
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (Δ : ℝ) (B : Set C.edgeBaseOpens) : Set X :=
  Subtype.val '' {x : C.edgeSource | C.edgeProj x ∈ B ∧ C.edgeHeight x ≤ 4 * Δ}

theorem edgePieceOver_disjoint
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    {B B' : Set C.edgeBaseOpens} (h : Disjoint B B') :
    Disjoint (C.edgePieceOver Δ B) (C.edgePieceOver Δ B') := by
  refine Set.disjoint_left.mpr fun y hy hy' => ?_
  obtain ⟨x, ⟨hxB, -⟩, rfl⟩ := hy
  obtain ⟨x', ⟨hxB', -⟩, hxx⟩ := hy'
  have : x' = x := Subtype.ext hxx
  subst this
  exact Set.disjoint_left.mp h hxB hxB'

theorem edgeCarrier_cover
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hcpt : IsCompact (C.edgeA K₃ Δ)) :
    IsCompact (C.edgeA K₃ Δ) ∧ IsCompact (C.edgeOuterRegion K₃ Δ) ∧
      C.edgeCarrier K₃ = C.edgeA K₃ Δ ∪ C.edgeOuterRegion K₃ Δ ∧
      C.edgeA K₃ Δ ∩ C.edgeOuterRegion K₃ Δ =
        C.edgeA K₃ Δ \ Subtype.val '' interior
          (Subtype.val ⁻¹' C.edgeA K₃ Δ : Set (C.edgeCarrier K₃)) ∧
      C.zeroUnion ∪ C.slimPiece K₃.carrier ∪ C.edgeA K₃ Δ ∪ C.edgeOuterRegion K₃ Δ =
        univ ∧
      Disjoint (interior C.zeroUnion) (interior (C.slimPiece K₃.carrier)) ∧
      Disjoint (interior C.zeroUnion) (interior (C.edgeA K₃ Δ)) ∧
      Disjoint (interior C.zeroUnion) (interior (C.edgeOuterRegion K₃ Δ)) ∧
      Disjoint (interior (C.slimPiece K₃.carrier)) (interior (C.edgeA K₃ Δ)) ∧
      Disjoint (interior (C.slimPiece K₃.carrier)) (interior (C.edgeOuterRegion K₃ Δ)) ∧
      Disjoint (interior (C.edgeA K₃ Δ)) (interior (C.edgeOuterRegion K₃ Δ)) := by
  obtain ⟨-, hSeq, -, hreg, -, hcollar, -⟩ :=
    C.slim_piece_facts hεr K₃ D₃ hD hKs hKF hDreg
  have hSM : C.slimPiece K₃.carrier ⊆ (interior C.zeroUnion)ᶜ := by
    rw [hSeq]
    exact inter_subset_left
  have hAM : C.edgeA K₃ Δ ⊆ C.edgeCarrier K₃ := inter_subset_left
  obtain ⟨hM₃c, hM₂, hAM₃, hcov, h1, h2, h3, h4, h5, h6⟩ :=
    DifferentialGeometry.Topology.relative_removal_third C.zeroUnion
      (C.slimPiece K₃.carrier) (C.edgeA K₃ Δ) (interior C.zeroUnion)ᶜ
      (C.edgeCarrier K₃) (C.edgeOuterRegion K₃ Δ) rfl rfl rfl hSM hreg hcollar hAM
  exact ⟨hcpt, hM₃c.isCompact, hM₂, hAM₃, hcov, h1, h2, h3, h4, h5, h6⟩

private theorem componentFamilies_cover_FD4
    {Y : Type*} [TopologicalSpace Y] {B : Set Y} {ι κ : Type*}
    (e : (ι ⊕ κ) ≃ Component B) :
    B = (⋃ i, (e (Sum.inl i)).1) ∪ ⋃ j, (e (Sum.inr j)).1 := by
  ext p
  constructor
  · intro hp
    obtain ⟨s, hs⟩ := e.surjective (Component.of hp)
    have hps : p ∈ (e s).1 := by
      rw [hs]
      exact mem_connectedComponentIn hp
    rcases s with i | j
    · exact Or.inl (mem_iUnion.mpr ⟨i, hps⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j, hps⟩)
  · rintro (hp | hp)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact (e (Sum.inl i)).subset hi
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      exact (e (Sum.inr j)).subset hj

private theorem image_family_cover_FD4
    {α β γ : Type*} {ι κ : Type*}
    (f : α → β) (p : α → γ) (q : α → Prop) {B : Set γ}
    (Ba : ι → Set γ) (Bc : κ → Set γ)
    (hB : B = (⋃ i, Ba i) ∪ ⋃ j, Bc j) :
    f '' {x | p x ∈ B ∧ q x} =
      (⋃ i, f '' {x | p x ∈ Ba i ∧ q x}) ∪
        ⋃ j, f '' {x | p x ∈ Bc j ∧ q x} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxq⟩, rfl⟩
    have hx' : p x ∈ (⋃ i, Ba i) ∪ ⋃ j, Bc j := hB ▸ hx
    rcases hx' with hx' | hx'
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
      exact Or.inl (mem_iUnion.mpr ⟨i, x, ⟨hi, hxq⟩, rfl⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
      exact Or.inr (mem_iUnion.mpr ⟨j, x, ⟨hj, hxq⟩, rfl⟩)
  · rintro (hy | hy)
    · obtain ⟨i, x, ⟨hxB, hxq⟩, rfl⟩ := mem_iUnion.mp hy
      exact ⟨x, ⟨hB.symm ▸ Or.inl (mem_iUnion.mpr ⟨i, hxB⟩), hxq⟩, rfl⟩
    · obtain ⟨j, x, ⟨hxB, hxq⟩, rfl⟩ := mem_iUnion.mp hy
      exact ⟨x, ⟨hB.symm ▸ Or.inr (mem_iUnion.mpr ⟨j, hxB⟩), hxq⟩, rfl⟩

theorem edge_pieces
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    (hcpt : IsCompact (C.edgeA K₃ Δ)) :
    ∃ (m l : ℕ) (Ba : Fin m → Set C.edgeBaseOpens) (Bc : Fin l → Set C.edgeBaseOpens),
      (∀ i, IsCompact (Ba i)) ∧ (∀ j, IsCompact (Bc j)) ∧
      Pairwise (Disjoint on Ba) ∧ Pairwise (Disjoint on Bc) ∧
      (∀ (i : Fin m) (j : Fin l), Disjoint (Ba i) (Bc j)) ∧
      C.edgeC2 K₃ = (⋃ i, Ba i) ∪ ⋃ j, Bc j ∧
      (∀ i, IsCompact (C.edgePieceOver Δ (Ba i))) ∧
      (∀ j, IsCompact (C.edgePieceOver Δ (Bc j))) ∧
      C.edgeA K₃ Δ =
        (⋃ i, C.edgePieceOver Δ (Ba i)) ∪ ⋃ j, C.edgePieceOver Δ (Bc j) ∧
      Pairwise (Disjoint on fun i => C.edgePieceOver Δ (Ba i)) ∧
      Pairwise (Disjoint on fun j => C.edgePieceOver Δ (Bc j)) ∧
      (∀ (i : Fin m) (j : Fin l),
        Disjoint (C.edgePieceOver Δ (Ba i)) (C.edgePieceOver Δ (Bc j))) := by
  let _ := A.edgeChartedSpace1
  have _ : IsManifold (𝓡 1) ∞ (C.toChain.finalBase 1) := A.edge_isManifold1.1
  have hsat : C.edgeA K₃ Δ = Subtype.val '' {x : C.edgeSource | C.edgeProj x ∈
      C.edgeC2 K₃ ∧ C.edgeHeight x ≤ 4 * Δ} :=
    (C.edgeCompactDomain A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt).2.1
  have hpieceCompact : ∀ B : Set C.edgeBaseOpens,
      IsCompact B → IsCompact (C.edgePieceOver Δ B) :=
    (C.edgeBundleData A hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1).2.2.2.1
  refine Exists.imp (fun m hm => ?_)
    (C.edge_components A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD hKs hKF
      hDreg hdD hcpt)
  refine Exists.imp (fun l hl => ?_) hm
  obtain ⟨e, a, cc, -, ha, hra, hcc, hrc, -⟩ := hl
  have hBa : ∀ i, IsCompact (e (Sum.inl i)).1 := fun i => by
    rw [← hra i]
    exact isCompact_range (ha i).isEmbedding.continuous
  have hBc : ∀ j, IsCompact (e (Sum.inr j)).1 := fun j => by
    rw [← hrc j]
    exact isCompact_range (hcc j).isEmbedding.continuous
  have hdisj : ∀ s s', s ≠ s' → Disjoint (e s).1 (e s').1 := fun s s' h =>
    Component.disjoint_of_ne (fun h' => h (e.injective h'))
  have hunion : C.edgeC2 K₃ = (⋃ i, (e (Sum.inl i)).1) ∪ ⋃ j, (e (Sum.inr j)).1 :=
    componentFamilies_cover_FD4 e
  refine ⟨fun i => (e (Sum.inl i)).1, fun j => (e (Sum.inr j)).1, hBa, hBc,
    fun i i' h => hdisj _ _ (fun h' => h (Sum.inl_injective h')),
    fun j j' h => hdisj _ _ (fun h' => h (Sum.inr_injective h')),
    fun i j => hdisj _ _ (fun h' => Sum.inl_ne_inr h'), hunion,
    fun i => hpieceCompact _ (hBa i), fun j => hpieceCompact _ (hBc j), ?_,
    fun i i' h => C.edgePieceOver_disjoint (hdisj _ _ (fun h' => h (Sum.inl_injective h'))),
    fun j j' h => C.edgePieceOver_disjoint (hdisj _ _ (fun h' => h (Sum.inr_injective h'))),
    fun i j => C.edgePieceOver_disjoint (hdisj _ _ (fun h' => Sum.inl_ne_inr h'))⟩
  exact hsat.trans (image_family_cover_FD4
    (Subtype.val : C.edgeSource → X) C.edgeProj
    (fun x => C.edgeHeight x ≤ 4 * Δ)
    (fun i => (e (Sum.inl i)).1) (fun j => (e (Sum.inr j)).1) hunion)

end Pieces

end StageChainWithAdjustmentBound

end EdgePieces

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

section Disks

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

abbrev edgeHorizontal
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (K₃ : SmoothCompactOneDomain C.slimBs) (Δ : ℝ) : Set X :=
  frontier (C.edgeCarrier K₃) ∩ Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ}

abbrev edgeDisk
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (Δ : ℝ) (y : X) : Set X :=
  {z | C.toStageChainWithPlanes.cutQ 1 z = C.toStageChainWithPlanes.cutQ 1 y ∧
    C.toStageChainWithPlanes.edgeHeightGlobal z ≤ 4 * Δ}

abbrev edgeRim
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (Δ : ℝ) (y : X) : Set X :=
  {z | C.toStageChainWithPlanes.cutQ 1 z = C.toStageChainWithPlanes.cutQ 1 y ∧
    C.toStageChainWithPlanes.edgeHeightGlobal z = 4 * Δ}

theorem edge_horizontal_disks
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    (hcpt : IsCompact (C.edgeA K₃ Δ)) :
    (∀ y ∈ C.edgeHorizontal K₃ Δ, ∃ φ : ClosedCell 2 → X,
      IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧ range φ = C.edgeDisk Δ y ∧
        range (φ ∘ cellBoundaryInclusion 2) = C.edgeRim Δ y) ∧
    (∀ y ∈ C.edgeHorizontal K₃ Δ, C.edgeDisk Δ y ⊆ C.edgeHorizontal K₃ Δ) ∧
    C.edgeHorizontal K₃ Δ ⊆ C.edgeA K₃ Δ ∧
    (∀ y ∈ C.edgeHorizontal K₃ Δ, ∀ y' ∈ C.edgeHorizontal K₃ Δ,
      C.edgeDisk Δ y = C.edgeDisk Δ y' ∨
        Disjoint (C.edgeDisk Δ y) (C.edgeDisk Δ y')) ∧
    (∀ y ∈ C.edgeHorizontal K₃ Δ,
      C.edgeDisk Δ y ⊆ connectedComponentIn (frontier (C.edgeCarrier K₃)) y) ∧
    C.edgeHorizontal K₃ Δ = ⋃ y ∈ C.edgeHorizontal K₃ Δ, C.edgeDisk Δ y := by
  let _ := A.edgeChartedSpace1
  have _ : IsManifold (𝓡 1) ∞ (C.toChain.finalBase 1) := A.edge_isManifold1.1
  have hH := C.edge_frontier_H A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD hKs
    hKF hDreg hdD hcpt
  have hE1 := C.edgeCompactDomain A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
    hKs hKF hDreg hdD hcpt
  have hHeq : C.edgeHorizontal K₃ Δ = Subtype.val '' {x : C.edgeSource |
      C.edgeHeight x ≤ 4 * Δ ∧ C.edgeProj x ∈ frontier (C.edgeC2 K₃)} := hH
  have hpt : ∀ y ∈ C.edgeHorizontal K₃ Δ, ∃ x : C.edgeSource, (x : X) = y ∧
      C.edgeHeight x ≤ 4 * Δ ∧ C.edgeProj x ∈ frontier (C.edgeC2 K₃) := by
    intro y hy
    rw [hHeq] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, rfl, hx.1, hx.2⟩
  have hdisk : ∀ (x : C.edgeSource), C.edgeDisk Δ (x : X) =
      Subtype.val '' {x' : C.edgeSource | C.edgeProj x' = C.edgeProj x ∧
        C.edgeHeight x' ≤ 4 * Δ} := fun x =>
    (C.toStageChainWithPlanes.edgeDisk_eq hΔ2 (C.edgeProj x)).symm
  have hdisk_sub : ∀ y ∈ C.edgeHorizontal K₃ Δ,
      C.edgeDisk Δ y ⊆ C.edgeHorizontal K₃ Δ := by
    intro y hy
    obtain ⟨x, rfl, -, hxf⟩ := hpt y hy
    intro z hz
    rw [hdisk x] at hz
    obtain ⟨x', ⟨hx'1, hx'2⟩, rfl⟩ := hz
    rw [hHeq]
    exact ⟨x', ⟨hx'2, hx'1 ▸ hxf⟩, rfl⟩
  have hself : ∀ y ∈ C.edgeHorizontal K₃ Δ, y ∈ C.edgeDisk Δ y := by
    intro y hy
    obtain ⟨x, rfl, hxT, -⟩ := hpt y hy
    exact ⟨rfl, hxT⟩
  have hdiskmap : ∀ y ∈ C.edgeHorizontal K₃ Δ, ∃ φ : ClosedCell 2 → X,
      IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧ range φ = C.edgeDisk Δ y ∧
        range (φ ∘ cellBoundaryInclusion 2) = C.edgeRim Δ y := by
    intro y hy
    obtain ⟨x, rfl, -, -⟩ := hpt y hy
    have hw : ((C.edgeProj x : C.edgeBaseOpens) : C.toChain.finalBase 1).1 ∈
        C.edgeMarkedBase := ⟨(C.edgeProj x).1.2, (C.edgeProj x).2⟩
    obtain ⟨φ, hφ, hr, hrim⟩ := C.toStageChainWithPlanes.edgeBase_fibre_disk hΔ2 hc hϑ hε0 hε hμ hτ
      hσc hb hγc hγc1 hβc1 hw
    exact ⟨φ, hφ, hr, hrim⟩
  refine ⟨hdiskmap, hdisk_sub, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, rfl, hxT, hxf⟩ := hpt y hy
    have hsat : C.edgeA K₃ Δ = Subtype.val '' {x : C.edgeSource | C.edgeProj x ∈
        C.edgeC2 K₃ ∧ C.edgeHeight x ≤ 4 * Δ} := hE1.2.1
    rw [hsat]
    exact ⟨x, ⟨hE1.1.isClosed.frontier_subset hxf, hxT⟩, rfl⟩
  · intro y hy y' hy'
    by_cases hq : C.toStageChainWithPlanes.cutQ 1 y = C.toStageChainWithPlanes.cutQ 1 y'
    · left
      ext z
      simp only [Set.mem_ofPred_eq, hq]
    · right
      refine Set.disjoint_left.mpr fun z hz hz' => hq ?_
      exact hz.1.symm.trans hz'.1
  · intro y hy
    obtain ⟨φ, hφ, hr, -⟩ := hdiskmap y hy
    have hpre := (isPreconnected_range_closedCell hφ.isEmbedding.continuous).1
    rw [hr] at hpre
    exact hpre.subset_connectedComponentIn (hself y hy)
      (fun z hz => (hdisk_sub y hy hz).1)
  · refine Subset.antisymm (fun y hy => mem_iUnion₂.mpr ⟨y, hy, hself y hy⟩) ?_
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz
    exact hdisk_sub y hy hzy

end Disks

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
