module

public import DifferentialGeometry.Geometry.Fibration.StageChainCircleBundleBase
public import DifferentialGeometry.Geometry.Fibration.StageChainCutChoice
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeBaseExactApplications

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

def slimK₃
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) : DifferentialGeometry.Topology.SmoothCompactOneDomain C.slimBs :=
  (C.exists_slim_piece_decomposition hεr).choose

def slimD₃
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) : DifferentialGeometry.Topology.SmoothCompactOneDomain C.slimBs :=
  (C.exists_slim_piece_decomposition hεr).choose_spec.choose

theorem slimDomains_spec
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    (C.slimD₃ hεr).carrier = (C.slimK₃ hεr).carrier ∩ C.slimC3 ∧
      C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' (C.slimK₃ hεr).carrier :
          Set C.slimBs) ∧
      Disjoint ((C.slimK₃ hεr).carrier \ Subtype.val '' interior
          (Subtype.val ⁻¹' (C.slimK₃ hεr).carrier : Set C.slimBs))
        C.slimFacePoints ∧
      C.slimPiece (C.slimK₃ hεr).carrier =
        (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' (C.slimK₃ hεr).carrier ∧
      IsCompact (C.slimPiece (C.slimK₃ hεr).carrier) ∧
      C.zeroUnion ∪ C.slimPiece (C.slimK₃ hεr).carrier ∪
        ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' C.slimPiece (C.slimK₃ hεr).carrier :
            Set ↥(interior C.zeroUnion)ᶜ)) = univ := by
  have h := (C.exists_slim_piece_decomposition hεr).choose_spec.choose_spec
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem goodCutOn_C₁_sub
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) :
    C.toStageChainWithPlanes.cutC1 (C.slimK₃ hεr).carrier ⊆
      circleRatio P.toLocalChartAtlas ∩ C.toChain.finalBase 0 := by
  obtain ⟨-, hKs, -, hSeq, -⟩ := C.slimDomains_spec hεr
  have hM3 := C.outsideEdgeSetInterior_subset_circleBase hεr hσc hγ hγ1 (fun w hw => hKs (Or.inl hw)) hSeq
  rintro _ ⟨x, hx, rfl⟩
  exact (hM3 hx).symm

open Classical in
def goodCutOn
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) :
    StageChainCutChoice C.toStageChainWithPlanes where
  K₃ := C.slimK₃ hεr
  D₃ := C.slimD₃ hεr
  D₃_eq := (C.slimDomains_spec hεr).1
  K₃_req := (C.slimDomains_spec hεr).2.1
  K₃_faces := (C.slimDomains_spec hεr).2.2.1
  edgeBaseOpen := if C.toStageChainWithPlanes.cutC2 (C.slimK₃ hεr).carrier = ∅ then ∅ else
    edgeRatio P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections ∩ C.toChain.finalBase 1
  edgeBaseOpen_rel := by
    split_ifs
    · exact ⟨∅, isOpen_empty, empty_inter _⟩
    · exact ⟨_, isOpen_edgeRatio _, rfl⟩
  edgeBaseOpen_sub := by
    split_ifs with h
    · exact h.subset
    · intro w hw
      exact (C.toStageChainWithPlanes.cutC2_subset _ hw).symm
  edgeBaseOpen_empty := fun h => by simp only [h, ↓reduceIte]
  circleBaseOpen := circleRatio P.toLocalChartAtlas ∩ C.toChain.finalBase 0
  circleBaseOpen_rel := ⟨_, isOpen_circleRatio _, rfl⟩
  circleBaseOpen_sub := C.goodCutOn_C₁_sub hεr hσc hγ hγ1

theorem goodCutOn_circleBaseOpen
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) :
    (C.goodCutOn hεr hσc hγ hγ1).circleBaseOpen =
      circleRatio P.toLocalChartAtlas ∩ C.toChain.finalBase 0 :=
  rfl

theorem goodCutOn_facts
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) :
    (C.goodCutOn hεr hσc hγ hγ1).slimSet =
        (interior C.zeroUnion)ᶜ ∩
          C.slimMap ⁻¹' (C.goodCutOn hεr hσc hγ hγ1).K₃.carrier ∧
      IsCompact (C.goodCutOn hεr hσc hγ hγ1).slimSet ∧
      C.zeroUnion ∪ (C.goodCutOn hεr hσc hγ hγ1).slimSet ∪
        (C.goodCutOn hεr hσc hγ hγ1).M₂ = univ ∧
      (C.goodCutOn hεr hσc hγ hγ1).M₃ ⊆ {x | C.toStageChainWithPlanes.cutQ 0 x ∈
        C.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas} := by
  obtain ⟨-, hKs, -, hSeq, hSc, hcov⟩ := C.slimDomains_spec hεr
  have hslim := (C.goodCutOn hεr hσc hγ hγ1).slimSet_eq
  refine ⟨hslim.trans hSeq, hslim ▸ hSc, ?_,
    C.outsideEdgeSetInterior_subset_circleBase hεr hσc hγ hγ1 (fun w hw => hKs (Or.inl hw)) hSeq⟩
  rw [hslim]
  exact hcov

theorem goodCutOn_edgeBaseOpen
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) :
    (C.goodCutOn hεr hσc hγ hγ1).edgeBaseOpen ⊆ C.toStageChainWithPlanes.edgeMarkedBase := by
  intro w hw
  change w ∈ (if C.toStageChainWithPlanes.cutC2 (C.slimK₃ hεr).carrier = ∅ then ∅ else
    edgeRatio P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections ∩
      C.toChain.finalBase 1) at hw
  split_ifs at hw
  · exact absurd hw (notMem_empty w)
  · exact ⟨hw.2, hw.1⟩

theorem goodCutOn_edgeBaseOpen_eq
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hC₂ : (C.goodCutOn hεr hσc hγ hγ1).C₂ ≠ ∅) :
    (C.goodCutOn hεr hσc hγ hγ1).edgeBaseOpen = C.toStageChainWithPlanes.edgeMarkedBase := by
  refine (C.goodCutOn_edgeBaseOpen hεr hσc hγ hγ1).antisymm fun w hw => ?_
  change w ∈ (if C.toStageChainWithPlanes.cutC2 (C.slimK₃ hεr).carrier = ∅ then ∅ else
    edgeRatio P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections ∩ C.toChain.finalBase 1)
  have hC₂' : C.toStageChainWithPlanes.cutC2 (C.slimK₃ hεr).carrier ≠ ∅ := hC₂
  simp only [hC₂', ↓reduceIte]
  exact ⟨hw.2, hw.1⟩

theorem goodCutOn_edge_disk
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc' : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ (C.goodCutOn hεr hσc hγ hγ1).edgeBaseOpen) :
    ∃ φ : ClosedCell 2 → X, IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
      range φ = {x | C.toStageChainWithPlanes.cutQ 1 x = w ∧ EuclideanSpace.proj (0 : Fin 2)
          (gafHeightVector P.toLocalChartFamily P.zero (C.toChain.E x)) / C.toChain.scale x ≤
            4 * Δ} ∧
      range (φ ∘ cellBoundaryInclusion 2) = {x | C.toStageChainWithPlanes.cutQ 1 x = w ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
          (C.toChain.E x)) / C.toChain.scale x = 4 * Δ} :=
  C.toStageChainWithPlanes.edgeBase_fibre_disk hΔ2 hc hϑ hε0 hε hμ hτ hσc' hb hγc hγc1 hβc1
    (C.goodCutOn_edgeBaseOpen hεr hσc hγ hγ1 hw)

theorem goodCutOn_edge_local
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) (hΔ2 : 2 ≤ Δ)
    {x : X} (hx : C.toStageChainWithPlanes.cutQ 1 x ∈ (C.goodCutOn hεr hσc hγ hγ1).edgeBaseOpen)
    (hT : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
      (C.toChain.E x)) / C.toChain.scale x ≤ 4 * Δ) :
    x ∈ gafStageDomain5 P.toLocalChartAtlas 1 := by
  obtain ⟨-, k, hv, hu⟩ := C.goodCutOn_edgeBaseOpen hεr hσc hγ hγ1 hx
  have hV : x ∈ {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.toChain.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
        (C.toChain.E p)) / C.toChain.scale p ≤ 4 * Δ} :=
    Or.inr ⟨(C.toChain.scale_pos x).2, hT⟩
  obtain ⟨hball, hη, ht, -⟩ := C.toChain.stageTwo_ratio_localization hΔ2 k hv hu hV
  have hΔ0 : 0 < Δ := by linarith
  refine ⟨k, hball, ?_, ?_⟩
  · rw [abs_lt] at hη ⊢
    constructor <;> linarith [hη.1, hη.2]
  · change P.edge.smoothing x / ρ x < 5 * Δ
    linarith

theorem goodCutOn_circleSource
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) :
    (C.goodCutOn hεr hσc hγ hγ1).circleSource = (C.circleDomain : Set X) ∧
      (C.goodCutOn hεr hσc hγ hγ1).circleSource ⊆
        gafStageDomain5 P.toLocalChartAtlas 0 := by
  obtain ⟨⟨hB1, -⟩, -, hloc, -⟩ := C.circle_row hβ hd
  have heq : (C.goodCutOn hεr hσc hγ hγ1).circleSource =
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) ⁻¹'
        C.toChain.circleBase := by
    rw [hB1, inter_comm]
    rfl
  refine ⟨heq.trans (C.circleDomain_eq hβ hd).symm, fun x hx => ?_⟩
  rw [heq] at hx
  obtain ⟨i, hb, hco, -⟩ := hloc x hx
  exact ⟨i, hb, by linarith⟩

theorem goodCutOn_circle_fibre
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ (C.goodCutOn hεr hσc hγ hγ1).circleBaseOpen) :
    ∃ f : Circle → X, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E3) ∞ f ∧
      range f = C.toStageChainWithPlanes.cutQ 0 ⁻¹' {w} := by
  have hwB : w ∈ C.toChain.finalBase 0 := hw.2
  let cc : C.circleBaseOpens := ⟨⟨w, hwB⟩, hw.1⟩
  obtain ⟨f, hf, hr⟩ := C.circleProj_circle hβ hd cc
  exact ⟨f, hf, hr.trans (C.circleProj_fibre cc)⟩

end StageChainWithAdjustmentBound

attribute [local instance] dihedralTinyMetricSpace

theorem goodCutOn_dihedralTiny (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound
        (dihedralRowZe β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
        Kj Ξ Γ S eg c cw (1 / 100000)),
      C.zeroUnion ∪ (C.goodCutOn (by norm_num) (by norm_num) le_rfl
        (by norm_num)).slimSet ∪
        (C.goodCutOn (by norm_num) (by norm_num) le_rfl (by norm_num)).M₂ = univ := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, -⟩ :=
    exists_dihedral_chain_row Kj 0
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C,
    (C.goodCutOn_facts _ _ _ _).2.2.1⟩

end DifferentialGeometry.Geometry.Collapse
