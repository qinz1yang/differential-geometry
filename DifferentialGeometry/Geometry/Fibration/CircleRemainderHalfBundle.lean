module

public import DifferentialGeometry.Geometry.Fibration.StageChainCircleBundle
public import DifferentialGeometry.Geometry.Fibration.EdgeRimFibre
public import DifferentialGeometry.Geometry.Fibration.CompactCircleRemainder
public import DifferentialGeometry.Geometry.Fibration.CircleRemainderFibreConstancy
public import DifferentialGeometry.Geometry.Fibration.CircleRemainderHalfSaturation
public import DifferentialGeometry.Geometry.Fibration.CircleSlimFibreIsotopy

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

theorem row_half {cadj : ℝ}
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM)
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) :
    type_of% (C.circle_remainder_partial_row hβ hd hεr hσc hγ hγ1) ∧
    type_of% (StageChainWithAdjustmentBound.circle_bundle P C hβ hd) ∧
    (∀ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      type_of% (C.toStageChainWithPlanes.circle_piece C.c_two_lt hβ hd i) ∧
      type_of% (C.toChain.circle_chart_map C.c_two_lt hβ hd i) ∧
      type_of% (C.toChain.circle_local_trivial C.c_two_lt hβ hd i)) ∧
    (∀ w (hW : w ∈ C.toChain.finalBase 0)
      (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
      (hm : 9 / 10 * ρ i.1 < blockMarkerCLM
        (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w)
      (hr : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
        4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w),
      type_of% (C.toStageChainWithPlanes.circle_isotopy C.c_two_lt hβ hd w hW i hm hr)) ∧
    type_of% (C.saturation_half hεr hσc hγ hγ1) ∧
    type_of% (C.remainder_compact hεr) ∧
    type_of% (C.rim_at_height_eq_whole_circle_fibre hβ hd) :=
  ⟨C.circle_remainder_partial_row hβ hd hεr hσc hγ hγ1, StageChainWithAdjustmentBound.circle_bundle P C hβ hd,
    fun i => ⟨C.toStageChainWithPlanes.circle_piece C.c_two_lt hβ hd i,
      C.toChain.circle_chart_map C.c_two_lt hβ hd i,
      C.toChain.circle_local_trivial C.c_two_lt hβ hd i⟩,
    fun w hW i hm hr => C.toStageChainWithPlanes.circle_isotopy C.c_two_lt hβ hd w hW i hm hr,
    C.saturation_half hεr hσc hγ hγ1, C.remainder_compact hεr,
    C.rim_at_height_eq_whole_circle_fibre hβ hd⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
