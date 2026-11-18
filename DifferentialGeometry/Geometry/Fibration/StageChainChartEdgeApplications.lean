module

public import DifferentialGeometry.Geometry.Fibration.StageChainChartEdge
public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseValidity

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

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem edgePatch_existsUnique (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts C) (j : P.edge.finite_centres.toFinset) {a : ℝ}
    (ha : a ∈ ball (0 : ℝ) (11 / 2 * Δ)) :
    ∃! w, w ∈ C.edgePatch j ∧
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) w = a := by
  have hbij := (C.edge_chart_one_sheet R j).1
  obtain ⟨w, hw, hwa⟩ := hbij.surjOn ha
  exact ⟨w, ⟨hw, hwa⟩, fun w' hw' => hbij.injOn hw'.1 hw (hw'.2.trans hwa.symm)⟩

theorem edgePatch_compact_core (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts C) (j : P.edge.finite_centres.toFinset) :
    IsCompact (C.edgePatch j ∩
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) ⁻¹'
        closedBall 0 (4 * Δ)) := by
  have hΔ : 0 < Δ := by linarith [C.std.2.1]
  exact (C.edge_chart_one_sheet R j).2.2.choose_spec.2.2.2 _
    (closedBall_subset_ball (by linarith)) (isCompact_closedBall 0 _)

end StageChain

end DifferentialGeometry.Geometry.Collapse
