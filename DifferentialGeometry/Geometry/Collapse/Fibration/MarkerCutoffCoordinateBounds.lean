module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainWithAdjustmentBound
public import DifferentialGeometry.Geometry.Collapse.Fibration.SlimEdgeAxisMarkerBounds
public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseValidity

public section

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

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem marker_cutoff_and_coordinate_bounds (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    (∀ ℓ : ℝ, 1 ≤ ℓ → ∀ (i : RetainedMarkerIndex P.toLocalChartFamily) (p : X), ∀ t ∈ Icc (0 : ℝ) 1,
      9 / 10 * ρ (cgpMarkerCentre P.toLocalChartFamily i) <
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p)‖ ≤
        4 * ℓ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p) →
      0 < cgpMarkerCutoff P.toLocalChartFamily i p ∧
        p ∈ ball (cgpMarkerCentre P.toLocalChartFamily i)
          (cgpMarkerDomain P.toLocalChartFamily i * ρ (cgpMarkerCentre P.toLocalChartFamily i)) ∧
        ‖cgpCoord P.toLocalChartFamily P.zero (cgpMarkerTag P.toLocalChartFamily P.zero i) p‖ <
          401 / 100 * ℓ) ∧
    (∀ ℓ : ℝ, 1 ≤ ℓ → ∀ (i : RetainedMarkerIndex P.toLocalChartFamily) (p : X), ∀ t ∈ Icc (0 : ℝ) 1,
      9 / 10 * ρ (cgpMarkerCentre P.toLocalChartFamily i) <
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p) →
      ‖(axisCoordCLM.comp (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero =>
          ℝ²) (cgpMarkerTag P.toLocalChartFamily P.zero i)))
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p)‖ ≤
        4 * ℓ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p) →
      0 < cgpMarkerCutoff P.toLocalChartFamily i p ∧
        p ∈ ball (cgpMarkerCentre P.toLocalChartFamily i)
          (cgpMarkerDomain P.toLocalChartFamily i * ρ (cgpMarkerCentre P.toLocalChartFamily i)) ∧
        ‖axisCoordCLM
          (cgpCoord P.toLocalChartFamily P.zero (cgpMarkerTag P.toLocalChartFamily P.zero i) p)‖ <
          401 / 100 * ℓ) ∧
    (∀ (j : P.toLocalChartFamily.circle.finite_centres.toFinset) (p : X), ∀ t ∈ Icc (0 : ℝ) 1,
      9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inl j) ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl j)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p)‖ ≤
        4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl j)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p) →
      p ∈ ball j.1 (200 * ρ j.1) ∧
        ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 401 / 100 ∧
        P.toLocalChartFamily.circle.cutoff j.1 p = 1) ∧
    (∀ (j : P.toLocalChartFamily.slim.finite_centres.toFinset) (p : X), ∀ t ∈ Icc (0 : ℝ) 1,
      9 / 10 * ρ j.1 < gafSlimMarker P.toLocalChartFamily P.zero j
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p) →
      ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p)‖ ≤
        4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero j
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p) →
      p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.toLocalChartFamily.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| <
          401 / 100 * (10 ^ 5 * Δ) ∧
        P.toLocalChartFamily.slim.cutoff j.1 p = 1) ∧
    ∀ (j : P.toLocalChartFamily.edge.finite_centres.toFinset) (p : X), ∀ t ∈ Icc (0 : ℝ) 1,
      9 / 10 * ρ j.1 < gafEdgeMarker P.toLocalChartFamily P.zero j
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p) →
      ‖(axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p)‖ ≤
        4 * Δ * gafEdgeMarker P.toLocalChartFamily P.zero j
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p) →
      0 < P.toLocalChartFamily.edge.cutoff j.1 p ∧ p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.toLocalChartFamily.edge.coord j.1 p| < 401 / 100 * Δ :=
  ⟨fun _ hℓ i => C.toChain.coordinate_lt_of_ratio_on_segment C.c_two_lt hℓ i,
    fun _ hℓ i => C.toChain.axis_coordinate_lt_of_ratio_on_segment C.c_two_lt hℓ i,
    fun j => C.toChain.circle C.c_two_lt j,
    fun j => C.toChain.slim_axis C.c_two_lt j,
    fun j => C.toChain.edge_axis C.c_two_lt j⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
