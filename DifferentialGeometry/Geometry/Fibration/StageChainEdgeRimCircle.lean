module

public import DifferentialGeometry.Geometry.Fibration.StageChainCircleCover
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeInterior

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

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithPlanes

theorem rim_localization
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ) {p : X}
    (hp : p ∈ {x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) ∈
        Ĉ.toChain.finalBase 1 ∧
        ∃ k : L.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({x | L.edge.smoothing x / ρ x ≤ 7 / 20 * Δ} ∪ {x | 0 < Ĉ.toChain.scale x ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ}))
    (hT4 : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
      (Ĉ.toChain.E p)) / Ĉ.toChain.scale p = 4 * Δ) :
    ∃ k : L.toLocalChartFamily.edge.finite_centres.toFinset,
      p ∈ ball k.1 (100 * Δ * ρ k.1) ∧ |L.edge.coord k.1 p| < 5 * Δ ∧
        L.edge.smoothing p / ρ p < 5 * Δ ∧
        |EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero k
          (Ĉ.toChain.E p)) / ρ k.1| < 4 * Δ := by
  obtain ⟨-, k, hv, hu⟩ := Ĉ.edgeBase_ratio hp
  have hV : p ∈ {x | L.edge.smoothing x / ρ x ≤ 7 / 20 * Δ} ∪ {x | 0 < Ĉ.toChain.scale x ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ} :=
    Or.inr ⟨(Ĉ.toChain.scale_pos p).2, le_of_eq hT4⟩
  obtain ⟨hball, hη, ht, -⟩ := Ĉ.toChain.ratio_localization hΔ k hv hu hV
  have hmk : blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) (Ĉ.toChain.E p) = ρ k.1 :=
    Ĉ.edge_plateau k hball (by linarith)
      (by change L.edge.smoothing p / ρ p < 6 * Δ; linarith)
  have hrk := hρ k.1
  refine ⟨k, hball, by linarith, by linarith, ?_⟩
  rw [abs_div, abs_of_pos hrk, div_lt_iff₀ hrk]
  have h1 := abs_proj_zero_le_norm (blockVectorCLM (V := fun _ : GlobalBlockIndex
    L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E p))
  rw [hmk] at hu
  exact lt_of_le_of_lt h1 hu

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

theorem rim_mem_X₁_of_circle_ball {cadj : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    {p a : X} (ha : a ∈ P.circle.centres) (hpa : dist p a < 2 * ρ a) :
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
      C.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas :=
  C.circle_ball_mem_X₁ hγ hγ1 ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩ (mem_ball.mpr hpa)

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
