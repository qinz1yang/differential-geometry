module

public import DifferentialGeometry.Geometry.Fibration.StageChainRemainderCircle
public import DifferentialGeometry.Geometry.Fibration.SlimRemainderExclusion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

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

theorem remainder_subset_X₁ {cadj : ℝ}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) :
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
        M₃ ⊆ {x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
            P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E x) ∈
          Ĉ.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas} := by
  obtain ⟨K₃, hKs, -, -, -, hSeq, -⟩ := Ĉ.exists_slim_piece hεr
  refine ⟨K₃, fun w hw => hKs (Or.inl hw), fun Z M₁ M₂ A M₃ hZ hM₁ hM₂ hA hM₃ => ?_⟩
  have hM₂₁ : M₂ ⊆ (interior Ĉ.zeroUnion)ᶜ := by
    intro x hx
    rw [hM₂, hM₁, hZ] at hx
    exact hx.1
  have hzero : ∀ x ∈ M₂, x ∉ scaledSplittingStratum.{0, 0} ρ hρ β 0 :=
    fun x hx => Ĉ.toStageChainWithPlanes.not_mem_zero_stratum_of_mem_remainder hεr (hM₂₁ hx)
  have hS : ∀ x ∈ M₂, ∀ k (hk : k ∈ P.slim.centres), dist x k < 9 * Δ * ρ k →
      10 * Δ ≤ |(P.slim.centre k hk).coord x| := by
    subst hZ hM₁ hM₂
    exact fun q hq k hk hd => Ĉ.toStageChainWithPlanes.slim_far_of_relint
      (fun w hw => hKs (Or.inl hw)) (M₁ := (interior Ĉ.zeroUnion)ᶜ)
      (fun p hp hpK => by rw [hSeq]; exact ⟨hp, hpK⟩) hq hk hd
  have hAx : M₂ ∩ ({x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
        P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero (Ĉ.toChain.E x)) /
        Ĉ.toChain.scale x < 4 * Δ} ∩
      {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
            P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
            P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
          4 * Δ * ρ k.1}) ⊆ A := by
    rintro x ⟨hxM, hxT, hxk⟩
    rw [hA]
    exact ⟨⟨hxM, Or.inr ⟨(Ĉ.toChain.scale_pos x).2, le_of_lt hxT⟩⟩, hxk⟩
  rw [hM₃]
  exact Ĉ.remainder_subset_X₁ hσc hγ hγ1 hzero hS hAx

end DifferentialGeometry.Geometry.Collapse
