module

public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeBaseExactApplications

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold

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

theorem edge_disk_bundle_partial_row
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hΔ2 : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) :
    type_of% (C.toStageChainWithPlanes.edgeBase_exact_row hΔ2) ∧
    (∀ w ∈ C.toStageChainWithPlanes.edgeMarkedBase,
      ∃ φ : ClosedCell 2 → X, IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
        range φ = {x | (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
            (C.toChain.E x) = w ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
              P.toLocalChartFamily P.zero (C.toChain.E x)) / C.toChain.scale x ≤ 4 * Δ} ∧
        range (φ ∘ cellBoundaryInclusion 2) = {x |
          (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E x) = w ∧
            EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
              (C.toChain.E x)) / C.toChain.scale x = 4 * Δ}) ∧
    type_of% (C.toStageChainWithPlanes.edgeBase_subset_image hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1
      hβc1) ∧
    (∀ K' : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsCompact K' →
      IsCompact ({x | (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (C.toChain.E x) ∈ K'} ∩
        {x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
          (C.toChain.E x)) / C.toChain.scale x ≤ 4 * Δ})) ∧
    (∀ {M₂ Sx : Set X}, IsClosed M₂ →
      Sx ⊆ M₂ ∩ ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero
          (C.toChain.E p)) / C.toChain.scale p ≤ 4 * Δ}) →
      (∀ x ∈ Sx, ∃ j : P.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl j))) (C.toChain.E x) = ρ j.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl j))) (C.toChain.E x)‖ < 4 * Δ * ρ j.1) →
      (∀ x ∈ M₂ ∩ ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪
        {p | 0 < C.toChain.scale p ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
          P.toLocalChartFamily P.zero (C.toChain.E p)) / C.toChain.scale p ≤ 4 * Δ}),
        ∀ j ∈ P.edge.centres, x ∈ ball j (100 * Δ * ρ j) →
          |P.edge.coord j x| ≤ 401 / 100 * Δ → P.edge.smoothing x / ρ x ≤ 401 / 100 * Δ →
          x ∈ Sx) →
      IsCompact Sx) := by
  refine ⟨C.toStageChainWithPlanes.edgeBase_exact_row hΔ2, fun w hw => ?_,
    C.toStageChainWithPlanes.edgeBase_subset_image hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1,
    fun K' hK' => C.toChain.edgeSublevel_preimage_isCompact hK',
    fun {M₂ Sx} hM₂ hSK hwit hrepl => C.toChain.isCompact hM₂ hSK hwit hrepl⟩
  exact C.toStageChainWithPlanes.edgeBase_fibre_disk hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 hw

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
