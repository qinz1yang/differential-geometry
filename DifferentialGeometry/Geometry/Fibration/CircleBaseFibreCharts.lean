module

public import DifferentialGeometry.Geometry.Fibration.BaseImages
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

theorem finalBase_circle_point_chart (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts C) {y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hy : y ∈ C.finalBase 0) :
    ∃ (j : P.toLocalChartFamily.circle.finite_centres.toFinset)
      (ψ : ℝ² → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      ContDiffOn ℝ ∞ ψ (ball 0 (11 / 2 * 1)) ∧ ∃ b ∈ ball (0 : ℝ²) (11 / 2 * 1),
        ψ b = y ∧ ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) y = b := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp (C.finalBase_circle_cover hy)
  obtain ⟨ψ, hψ, -, hout⟩ := C.finalBase_circle_chart R j
  exact ⟨j, ψ, hψ, _, (hout y ⟨hy, hj⟩).1, (hout y ⟨hy, hj⟩).2, rfl⟩

theorem rf_circle_stage_point (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts C) {p : X} (hp : p ∈ C.carrier 0) :
    {q | q ∈ C.carrier 0 ∧ (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E q) =
        C.laterTransport 0 (C.stageMap 0 p)} =
      {q | q ∈ C.carrier 0 ∧ C.stageMap 0 q = C.stageMap 0 p} :=
  C.restricted_fiber_eq_stage_fiber R 0 hp.2

end StageChain

end DifferentialGeometry.Geometry.Collapse
