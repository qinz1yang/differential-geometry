module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeBase
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainRemainderCircle
public import DifferentialGeometry.Geometry.Collapse.Fibration.SlimPieceDecomposition
public import DifferentialGeometry.Geometry.Collapse.Fibration.SlimRemainderExclusion
public import DifferentialGeometry.Geometry.Collapse.Fibration.DihedralZeroExclusion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

def edgeRatio (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs ζ Λz) :
    Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  {w | ∃ k : P.edge.finite_centres.toFinset,
    9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl k))) w ∧
    ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl k))) w‖ <
      4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl k))) w}

theorem isOpen_edgeRatio (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s'
    ε γc βc Lmax τ γ δ εr e T V vs ζ Λz) : IsOpen (edgeRatio P) := by
  rw [edgeRatio, ofPred_exists]
  refine isOpen_iUnion fun k => ?_
  exact (isOpen_lt continuous_const (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
      P.zero => ℝ²) (.inr (.inr (.inl k)))).continuous).inter
    (isOpen_lt (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl k)))).continuous.norm (continuous_const.mul (blockMarkerCLM
        (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inl k)))).continuous))

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

def cutQ (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (j : Fin 3) :
    X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  fun p => (gafStageQ P.toLocalChartFamily P.zero j).starProjection (C.toChain.E p)

def outsideZeroUnionInterior (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) : Set X :=
  (interior C.zeroUnion)ᶜ

def outsideSlimPieceInterior (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (Kb : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) : Set X :=
  C.outsideZeroUnionInterior \ Subtype.val '' interior (Subtype.val ⁻¹' C.slimPiece Kb : Set C.outsideZeroUnionInterior)

def edgeVertical (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) : Set X :=
  {p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.toChain.scale p ∧
    EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.toChain.E p)) /
      C.toChain.scale p ≤ 4 * Δ}

def edgeRegion (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) : Set X :=
  C.cutQ 1 ⁻¹' (C.toChain.finalBase 1 ∩ edgeRatio P) ∩ C.edgeVertical

def cutEdgeSet (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (Kb : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) : Set X :=
  C.outsideSlimPieceInterior Kb ∩ C.edgeRegion

def cutC2 (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (Kb : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) :
    Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  C.cutQ 1 '' C.cutEdgeSet Kb

def outsideEdgeSetInterior (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (Kb : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) : Set X :=
  C.outsideSlimPieceInterior Kb \
    Subtype.val '' interior (Subtype.val ⁻¹' C.cutEdgeSet Kb : Set (C.outsideSlimPieceInterior Kb))

def cutC1 (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (Kb : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) :
    Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  C.cutQ 0 '' C.outsideEdgeSetInterior Kb

theorem cutC2_subset (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (Kb : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) :
    C.cutC2 Kb ⊆ C.toChain.finalBase 1 ∩ edgeRatio P := fun _ ⟨_, hx, hxy⟩ =>
  hxy ▸ hx.2.1

end StageChainWithPlanes

structure StageChainCutChoice
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) : Type where
  K₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain C.slimBs
  D₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain C.slimBs
  D₃_eq : D₃.carrier = K₃.carrier ∩ C.slimC3
  K₃_req : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
    Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)
  K₃_faces : Disjoint (K₃.carrier \
    Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    C.slimFacePoints
  edgeBaseOpen : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
  edgeBaseOpen_rel : ∃ G, IsOpen G ∧ G ∩ C.toChain.finalBase 1 = edgeBaseOpen
  edgeBaseOpen_sub : C.cutC2 K₃.carrier ⊆ edgeBaseOpen
  edgeBaseOpen_empty : C.cutC2 K₃.carrier = ∅ → edgeBaseOpen = ∅
  circleBaseOpen : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
  circleBaseOpen_rel : ∃ G, IsOpen G ∧ G ∩ C.toChain.finalBase 0 = circleBaseOpen
  circleBaseOpen_sub : C.cutC1 K₃.carrier ⊆ circleBaseOpen

namespace StageChainCutChoice

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {C : StageChainWithPlanes P Kj Ξ Γ S eg c cw}

def slimSet (D : StageChainCutChoice C) : Set X :=
  C.slimMap ⁻¹' D.D₃.carrier

def edgeSource (D : StageChainCutChoice C) : Set X :=
  C.cutQ 1 ⁻¹' D.edgeBaseOpen

def circleSource (D : StageChainCutChoice C) : Set X :=
  C.cutQ 0 ⁻¹' D.circleBaseOpen

def C₂ (D : StageChainCutChoice C) :
    Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  C.cutC2 D.K₃.carrier

def C₁ (D : StageChainCutChoice C) :
    Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  C.cutC1 D.K₃.carrier

def M₂ (D : StageChainCutChoice C) : Set X :=
  C.outsideSlimPieceInterior D.K₃.carrier

def edgeSet (D : StageChainCutChoice C) : Set X :=
  C.cutEdgeSet D.K₃.carrier

def M₃ (D : StageChainCutChoice C) : Set X :=
  C.outsideEdgeSetInterior D.K₃.carrier

theorem slimSet_eq (D : StageChainCutChoice C) : D.slimSet = C.slimPiece D.K₃.carrier := by
  rw [slimSet, D.D₃_eq]
  rfl

theorem M₂_eq (D : StageChainCutChoice C) :
    D.M₂ = C.outsideZeroUnionInterior \ Subtype.val '' interior
      (Subtype.val ⁻¹' D.slimSet : Set C.outsideZeroUnionInterior) := by
  rw [slimSet_eq]
  rfl

theorem M₃_eq (D : StageChainCutChoice C) :
    D.M₃ = D.M₂ \ Subtype.val '' interior (Subtype.val ⁻¹' D.edgeSet : Set D.M₂) :=
  rfl

theorem edgeBaseOpen_subset (D : StageChainCutChoice C) :
    D.edgeBaseOpen ⊆ C.toChain.finalBase 1 := by
  obtain ⟨G, -, hG⟩ := D.edgeBaseOpen_rel
  rw [← hG]
  exact inter_subset_right

theorem circleBaseOpen_subset (D : StageChainCutChoice C) :
    D.circleBaseOpen ⊆ C.toChain.finalBase 0 := by
  obtain ⟨G, -, hG⟩ := D.circleBaseOpen_rel
  rw [← hG]
  exact inter_subset_right

theorem edgeSet_subset_source (D : StageChainCutChoice C) :
    D.edgeSet ⊆ D.edgeSource ∧ D.M₃ ⊆ D.circleSource :=
  ⟨fun x hx => D.edgeBaseOpen_sub ⟨x, hx, rfl⟩, fun x hx => D.circleBaseOpen_sub ⟨x, hx, rfl⟩⟩

end StageChainCutChoice

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {cadj : ℝ}

theorem outsideEdgeSetInterior_subset_circleBase (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) (hεr : εr < 1 / 2)
    (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    {Kb : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))}
    (hK : C.toChain.slimSlabImage ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' Kb : Set C.slimBs))
    (hsl : C.slimPiece Kb = (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' Kb) :
    C.toStageChainWithPlanes.outsideEdgeSetInterior Kb ⊆
      {x | C.toStageChainWithPlanes.cutQ 0 x ∈
        C.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas} := by
  have hzero : ∀ x ∈ C.toStageChainWithPlanes.outsideSlimPieceInterior Kb,
      x ∉ scaledSplittingStratum.{0, 0} ρ hρ β 0 :=
    fun x hx => C.toStageChainWithPlanes.not_mem_zero_stratum_of_mem_remainder hεr hx.1
  have hS : ∀ x ∈ C.toStageChainWithPlanes.outsideSlimPieceInterior Kb, ∀ k (hk : k ∈ P.slim.centres),
      dist x k < 9 * Δ * ρ k → 10 * Δ ≤ |(P.slim.centre k hk).coord x| :=
    fun q hq k hk hd => C.toStageChainWithPlanes.slim_far_of_relint hK
      (M₁ := C.toStageChainWithPlanes.outsideZeroUnionInterior) (fun p hp hpK => by rw [hsl]; exact ⟨hp, hpK⟩) hq hk hd
  refine C.remainder_subset_X₁ hσc hγ hγ1 hzero hS ?_
  rintro x ⟨hxM, hxT, k, hv, hu⟩
  have hV : x ∈ C.toStageChainWithPlanes.edgeVertical :=
    Or.inr ⟨(C.toChain.scale_pos x).2, le_of_lt hxT⟩
  obtain ⟨hW, h9, h4⟩ := C.toChain.stageTwo_mem_base k hv hu hV
  exact ⟨hxM, ⟨hW, k, h9, h4⟩, hV⟩

end StageChainWithAdjustmentBound

namespace StageChainWithAdjustmentBound

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem exists_cutChoice
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) :
    ∃ D : StageChainCutChoice C.toStageChainWithPlanes,
      D.slimSet = (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' D.K₃.carrier ∧
      IsCompact D.slimSet ∧ C.zeroUnion ∪ D.slimSet ∪ D.M₂ = univ ∧
      D.M₃ ⊆ {x | C.toStageChainWithPlanes.cutQ 0 x ∈
        C.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas} := by
  obtain ⟨K₃, D₃, hD, hKs, hKF, -, hSeq, hSc, -, -, -, -, -, -, hcov⟩ :=
    C.exists_slim_piece_decomposition hεr
  have hM3 := C.outsideEdgeSetInterior_subset_circleBase hεr hσc hγ hγ1 (fun w hw => hKs (Or.inl hw)) hSeq
  have hC1 : C.toStageChainWithPlanes.cutC1 K₃.carrier ⊆
      circleRatio P.toLocalChartAtlas ∩ C.toChain.finalBase 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hM3 hx).symm
  have hslim : C.slimMap ⁻¹' D₃.carrier = C.slimPiece K₃.carrier := by
    rw [hD]
    rfl
  by_cases hC2 : C.toStageChainWithPlanes.cutC2 K₃.carrier = ∅
  · refine ⟨⟨K₃, D₃, hD, hKs, hKF, ∅, ⟨∅, isOpen_empty, empty_inter _⟩, hC2.subset,
      fun _ => rfl, _, ⟨_, isOpen_circleRatio _, rfl⟩, hC1⟩, ?_, ?_, ?_, hM3⟩
    · change C.slimMap ⁻¹' D₃.carrier = _
      rw [hslim, hSeq]
    · change IsCompact (C.slimMap ⁻¹' D₃.carrier)
      rw [hslim]
      exact hSc
    · change C.zeroUnion ∪ C.slimMap ⁻¹' D₃.carrier ∪ _ = univ
      rw [hslim]
      exact hcov
  · refine ⟨⟨K₃, D₃, hD, hKs, hKF, edgeRatio _ ∩ C.toChain.finalBase 1,
      ⟨_, isOpen_edgeRatio _, rfl⟩, ?_, fun h => absurd h hC2, _,
      ⟨_, isOpen_circleRatio _, rfl⟩, hC1⟩, ?_, ?_, ?_, hM3⟩
    · intro w hw
      exact (C.toStageChainWithPlanes.cutC2_subset _ hw).symm
    · change C.slimMap ⁻¹' D₃.carrier = _
      rw [hslim, hSeq]
    · change IsCompact (C.slimMap ⁻¹' D₃.carrier)
      rw [hslim]
      exact hSc
    · change C.zeroUnion ∪ C.slimMap ⁻¹' D₃.carrier ∪ _ = univ
      rw [hslim]
      exact hcov

end StageChainWithAdjustmentBound

attribute [local instance] dihedralTinyMetricSpace

theorem cutChoice_dihedralTiny (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound
        (dihedralRowZe β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
        Kj Ξ Γ S eg c cw (1 / 100000)),
      Nonempty (StageChainCutChoice C.toStageChainWithPlanes) := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, -⟩ :=
    exists_dihedral_chain_row Kj 0
  obtain ⟨D, -⟩ := C.exists_cutChoice (by norm_num) (by norm_num) le_rfl (by norm_num)
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨D⟩⟩

end DifferentialGeometry.Geometry.Collapse
