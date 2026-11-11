module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.CircleSlimFibrePropertiesSlim
public import DifferentialGeometry.Geometry.Fibration.CircleSlimFibreIsotopy

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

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

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem circle_slim_local_triviality (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (hK : 5 ≤ K)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3) :
    type_of% (C.circle_and_slim_rows hβ hd hK oM) ∧
    (∀ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      type_of% (C.toStageChainWithPlanes.circle_piece C.c_two_lt hβ hd i) ∧
      type_of% (C.toChain.circle_chart_map C.c_two_lt hβ hd i) ∧
      type_of% (C.toChain.circle_local_trivial C.c_two_lt hβ hd i)) ∧
    (∀ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
      type_of% (C.toStageChainWithPlanes.slim_piece C.c_two_lt i) ∧
      type_of% (C.toChain.slim_chart_map C.c_two_lt i) ∧
      type_of% (C.toChain.slim_local_trivial C.c_two_lt i)) ∧
    (∀ w (hW : w ∈ C.toChain.finalBase 0)
      (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
      (hm : 9 / 10 * ρ i.1 < blockMarkerCLM
        (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w)
      (hr : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
        4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w),
      type_of% (C.toStageChainWithPlanes.circle_isotopy C.c_two_lt hβ hd w hW i hm hr)) ∧
    ∀ w (hW : w ∈ C.toChain.finalBase 2) (i : P.toLocalChartFamily.slim.finite_centres.toFinset)
      (hm : 9 / 10 * ρ i.1 < gafSlimMarker P.toLocalChartFamily P.zero i w)
      (hr : ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) w‖ <
        4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero i w),
      type_of% (C.toStageChainWithPlanes.slim_isotopy C.c_two_lt w hW i hm hr) :=
  ⟨C.circle_and_slim_rows hβ hd hK oM,
    fun i => ⟨C.toStageChainWithPlanes.circle_piece C.c_two_lt hβ hd i,
      C.toChain.circle_chart_map C.c_two_lt hβ hd i,
      C.toChain.circle_local_trivial C.c_two_lt hβ hd i⟩,
    fun i => ⟨C.toStageChainWithPlanes.slim_piece C.c_two_lt i,
      C.toChain.slim_chart_map C.c_two_lt i,
      C.toChain.slim_local_trivial C.c_two_lt i⟩,
    fun w hW i hm hr => C.toStageChainWithPlanes.circle_isotopy C.c_two_lt hβ hd w hW i hm hr,
    fun w hW i hm hr => C.toStageChainWithPlanes.slim_isotopy C.c_two_lt w hW i hm hr⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
