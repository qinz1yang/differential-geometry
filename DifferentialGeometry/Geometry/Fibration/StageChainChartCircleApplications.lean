module

public import DifferentialGeometry.Geometry.Fibration.StageChainChartCircle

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

theorem circlePatch_existsUnique (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts C) (j : P.toLocalChartFamily.circle.finite_centres.toFinset) {a : ℝ²}
    (ha : a ∈ ball (0 : ℝ²) (11 / 2 * 1)) :
    ∃! w, w ∈ C.circlePatch j ∧ ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) w = a := by
  obtain ⟨hbij, -⟩ := C.circle_chart_one_sheet R j
  obtain ⟨w, hw, hwa⟩ := hbij.surjOn ha
  exact ⟨w, ⟨hw, hwa⟩, fun w' hw' => hbij.injOn hw'.1 hw (hw'.2.trans hwa.symm)⟩

theorem circlePatch_compact_core (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts C) (j : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    IsCompact (C.circlePatch j ∩
      ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) ⁻¹' closedBall 0 4) := by
  obtain ⟨-, -, -, -, -, -, hK⟩ := C.circle_chart_one_sheet R j
  exact hK _ (closedBall_subset_ball (by norm_num)) (isCompact_closedBall 0 4)

end StageChain

end DifferentialGeometry.Geometry.Collapse
