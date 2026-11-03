module

public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeBaseExact
public import DifferentialGeometry.Geometry.Fibration.EdgeFibreDisk
public import DifferentialGeometry.Geometry.Fibration.StageChainRowsInhabitant
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterSharedModulus

@[expose] public section

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

section Kernel

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz}

namespace StageChainWithPlanes

theorem edgeBase_fibre_disk (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    {w : BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)}
    (hw : w ∈ Ĉ.edgeMarkedBase) :
    ∃ φ : ClosedCell 2 → X, IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
      range φ = {x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection
          (Ĉ.toChain.E x) = w ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
            L.toLocalChartFamily L.zero (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ} ∧
      range (φ ∘ cellBoundaryInclusion 2) = {x |
        (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) = w ∧
          EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
            (Ĉ.toChain.E x)) / Ĉ.toChain.scale x = 4 * Δ} := by
  obtain ⟨hW, k, hv, hu⟩ := hw
  obtain ⟨hmem, -, hu'⟩ := Ĉ.edgeBase_mem_patch hΔ2 k hW hv hu
  exact Ĉ.edgeFibre_disk hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 k hmem hu'

theorem edgeBase_subset_image (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) :
    Ĉ.edgeMarkedBase ⊆ (fun x => (gafStageQ L.toLocalChartFamily L.zero 1).starProjection
      (Ĉ.toChain.E x)) '' Ĉ.edgeTotal := by
  intro w hw
  obtain ⟨φ, -, hr, -⟩ := Ĉ.edgeBase_fibre_disk hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1
    hβc1 hw
  have hx : φ (closedCellCenter 2) ∈ range φ := mem_range_self _
  rw [hr] at hx
  obtain ⟨hπ, hT⟩ := hx
  have hmem : (gafStageQ L.toLocalChartFamily L.zero 1).starProjection
      (Ĉ.toChain.E (φ (closedCellCenter 2))) ∈ Ĉ.edgeMarkedBase := by
    rw [hπ]
    exact hw
  exact ⟨φ (closedCellCenter 2), ⟨hmem, Or.inr ⟨(Ĉ.toChain.scale_pos _).2, hT⟩⟩, hπ⟩

end StageChainWithPlanes

end Kernel

section FinalFamily

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem edgeBase_exact_row
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hΔ : 2 ≤ Δ) : type_of% (Ĉ.edgeBase_exact_row hΔ) :=
  Ĉ.edgeBase_exact_row hΔ

theorem edgeBase_fibre_disk
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hΔ2 : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ Ĉ.edgeMarkedBase) :
    ∃ φ : ClosedCell 2 → X, IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
      range φ = {x | (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (Ĉ.toChain.E x) = w ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
            P.toLocalChartFamily P.zero (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ} ∧
      range (φ ∘ cellBoundaryInclusion 2) = {x |
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (Ĉ.toChain.E x) = w ∧
          EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
            (Ĉ.toChain.E x)) / Ĉ.toChain.scale x = 4 * Δ} :=
  Ĉ.edgeBase_fibre_disk hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 hw

end FinalFamily

namespace ClosedStaticRegister

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}

theorem two_le_Δ (R : ClosedStaticRegister (earlyDataShared K) T) : 2 ≤ R.later.excl.Δ :=
  (by norm_num : (2 : ℝ) ≤ 10 ^ 6).trans ((le_max_left _ _).trans R.later.Δ_gt.le)

end ClosedStaticRegister

section Dihedral

attribute [local instance] dihedralTinyMetricSpace

theorem exists_edgeBase_exact_row_dihedralTiny (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound
        (dihedralRowZ β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
        Kj Ξ Γ S eg c cw (1 / 100000)),
      (dihedralRowZ β₂ γc Lmax σs ζ h).circle.centres = ∅ ∧
        (dihedralRowZ β₂ γc Lmax σs ζ h).edge.centres = ∅ ∧
        (dihedralRowZ β₂ γc Lmax σs ζ h).slim.centres = ∅ ∧
        type_of% (C.toStageChainWithPlanes.edgeBase_exact_row (by norm_num : (2 : ℝ) ≤ 1200)) := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, _⟩ :=
    exists_dihedralTiny_chain Kj
  refine ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ?_, ?_, ?_,
    C.toStageChainWithPlanes.edgeBase_exact_row (by norm_num : (2 : ℝ) ≤ 1200)⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact dihedralTiny_not_mem_stratum (dihedralTinyRowBeta_le h) (by decide) p
      ((dihedralRowZ β₂ γc Lmax σs ζ h).circle.centres_subset hp)
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact dihedralTiny_not_isEdgePoint (by norm_num) p
      ((dihedralRowZ β₂ γc Lmax σs ζ h).edge.strong p hp)
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact dihedralTiny_not_mem_stratum (dihedralTinyRowBeta_le h) (by decide) p
      ((dihedralRowZ β₂ γc Lmax σs ζ h).slim.centres_subset hp).1

end Dihedral

end DifferentialGeometry.Geometry.Collapse
