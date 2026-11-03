module

public import DifferentialGeometry.Geometry.Fibration.EdgeRimFibre
public import DifferentialGeometry.Geometry.Fibration.CircleRemainderHalfSaturation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

namespace StageChainWithAdjustmentBound

theorem saturated_circle_half {cadj : ℝ}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) :
    ∃ K₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain Ĉ.slimBs,
      Ĉ.toChain.slimSlabImage ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs) ∧
      ∀ (Z M₁ M₂ A M₃ : Set X),
        Z = ⋃ k : P.zero.finite_centres.toFinset,
          zspDomain P.toLocalChartFamily P.zero k Ĉ.E → M₁ = (interior Z)ᶜ →
        M₂ = M₁ \ Subtype.val '' interior (Subtype.val ⁻¹' Ĉ.slimPiece K₃.carrier :
          Set M₁) →
        A = M₂ ∩ ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪
          {p | 0 < Ĉ.toChain.scale p ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
            P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
              (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) ∩
          {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
            blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) =
              ρ k.1 ∧
            ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
              4 * Δ * ρ k.1} →
        M₃ = M₂ \ Subtype.val '' interior (Subtype.val ⁻¹' A : Set M₂) →
        Subtype.val '' interior (Subtype.val ⁻¹' A : Set M₂) ⊆
          ({x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily
              P.zero (Ĉ.toChain.E x)) / Ĉ.toChain.scale x < 4 * Δ} ∩
            {x | ∃ k : P.toLocalChartFamily.edge.finite_centres.toFinset,
              blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
                (.inr (.inr (.inl k))) (Ĉ.toChain.E x) = ρ k.1 ∧
              ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
                (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ < 4 * Δ * ρ k.1}) →
        (∀ p ∈ M₂, (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
            P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E p) ∈
          Ĉ.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas →
          ∀ p', (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E p') =
            (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E p) → p' ∈ M₂) →
        ∀ p ∈ M₃, ∃ f : Circle → X, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E3) ∞ f ∧ p ∈ range f ∧
          range f ⊆ M₃ := by
  obtain ⟨K₃, hKs, hall⟩ := Ĉ.saturation_half hεr hσc hγ hγ1
  refine ⟨K₃, hKs, fun Z M₁ M₂ A M₃ hZ hM₁ hM₂ hA hM₃ hint hsat p hp => ?_⟩
  obtain ⟨hsd, hCB⟩ := hall Z M₁ M₂ A M₃ hZ hM₁ hM₂ hA hM₃ hint hsat
  have hpB : (gafStageQ P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero 0
      ).starProjection (Ĉ.toChain.E p) ∈ Ĉ.toChain.circleBase := by
    rw [(Ĉ.circle_row hβ hd).1.1]
    exact hCB ⟨p, hp, rfl⟩
  obtain ⟨f, hf, hrf⟩ := Ĉ.circleFibre_circle hβ hd hpB
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hrf]
    rfl
  · intro y hy
    rw [hrf] at hy
    have hy' : (gafStageQ P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero 0
        ).starProjection (Ĉ.toChain.E y) = (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E p) := hy
    rw [hsd]
    refine ⟨⟨p, hp, hy'.symm⟩, ?_⟩
    change (gafStageQ P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero 0
      ).starProjection (Ĉ.toChain.E y) ∈
      Ĉ.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas
    rw [hy']
    exact hCB ⟨p, hp, rfl⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
