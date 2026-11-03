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

theorem exists_bounded_preimage_line_fst :
    ∀ v ∈ LinearMap.range (LinearMap.inl ℝ ℝ ℝ), ∃ w : ℝ × ℝ,
      (LinearMap.inl ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ ℝ ℝ) w = v ∧ |w.1| + |w.2| ≤ 2 * ‖v‖ ∧
      ‖(LinearMap.inl ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ ℝ ℝ) w -
        (LinearMap.inl ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ ℝ ℝ) w‖ ≤ 0 * (|w.1| + |w.2|) := by
  have hL : Module.finrank ℝ (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) = 1 := by
    rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]
  refine DifferentialGeometry.Analysis.exists_bounded_preimage_line (e := 0) _ hL
    (LinearMap.inl ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ ℝ ℝ) (LinearMap.inl ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ ℝ ℝ)
    (fun w => ⟨w.1, rfl⟩) (fun w => |w.1| + |w.2|) (fun t w => ?_) ((1 : ℝ), (0 : ℝ)) (by simp) ?_
    (by simp)
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
    ring
  · norm_num [Prod.norm_def]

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
