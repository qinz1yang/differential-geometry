module

public import DifferentialGeometry.Geometry.Fibration.StageChainMarkerPlateaus
public import DifferentialGeometry.Geometry.Fibration.StageChainReplacement

@[expose] public section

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

theorem stageQ_edge_repl
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (j : P.edge.finite_centres.toFinset)
    (z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hv : blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) z = ρ j.1)
    (hu : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) z‖ < 3 * Δ * ρ j.1) :
    blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inl j)))
        ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection z) = ρ j.1 ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inl j))) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection z)‖ /
          ρ j.1 < 3 * Δ := by
  refine ⟨(gafStageQ_edgeMarker P j z).trans hv, ?_⟩
  rw [gafStageQ_edgeVector P j z, div_lt_iff₀ (hρ j.1)]
  exact hu

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem edge_exact_marker (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (j : P.toLocalChartFamily.edge.finite_centres.toFinset) {q : X}
    (hζ : P.edge.cutoff j.1 q ≠ 0) (hη : |P.edge.coord j.1 q| < 6 * Δ)
    (ht : P.edge.smoothing q / ρ q < 6 * Δ) :
    blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inl j))) (C.toChain.E q) = ρ j.1 := by
  have hΔ : 0 < Δ := by linarith [abs_nonneg (P.edge.coord j.1 q)]
  have hball : q ∈ ball j.1 (100 * Δ * ρ j.1) :=
    cgpMarkerCutoff_ne_zero P.toLocalChartFamily (by linarith) (.inr (.inr j)) q hζ
  exact C.edge_plateau j hball hη ht

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
