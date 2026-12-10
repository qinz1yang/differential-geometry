module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.CircleFamily
public import DifferentialGeometry.Geometry.Collapse.LocalExport.EdgeChart
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimChart
public import DifferentialGeometry.Geometry.Collapse.SlimFibreChartCore
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimProductModel
public import DifferentialGeometry.Geometry.Metric.Approximation.EdgePoint
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Comparison.Volume.Model

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Data

variable (X : Type u) [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X]

structure SlimCentre (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (β₁ Δ σs : ℝ) (K : ℕ) (j : X) where
  Z : Type
  [instZ : MetricSpace Z]
  z : Z
  factor_dist : ∀ y y' : Z, dist y y' ≤ 10 ^ 3 * Δ
  split : @KleinerLottApprox X (WithLp 2 (ℝ × Z)) (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ j
    (WithLp.toLp 2 ((0 : ℝ), z)) β₁
  zeroLevelChart :
    let hMc : CompleteSpace X := complete_of_compact
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
      scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g
    have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
    SlimZeroLevelChart gR hnR Δ σs split
  model :
    let hMc : CompleteSpace X := complete_of_compact
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    SlimProductModel zeroLevelChart.toSlimChart K

structure SlimFamily (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ) where
  centres : Set X
  finite_centres : centres.Finite
  centres_subset : centres ⊆ {p | p ∈ DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingStratum.{u, 0} ρ hρ β 1 ∧
    (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 ((0 : ℝ), z)) (β 1)))}
  disjoint_centres : centres.PairwiseDisjoint (fun j => ball j (Δ * ρ j / 3))
  covers : ∀ p ∈ DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingStratum.{u, 0} ρ hρ β 1,
    (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))) →
    ∃ j ∈ centres, ball p (Δ * ρ p) ⊆ ball j (2 * (Δ * ρ j))
  centre : (j : X) → j ∈ centres → SlimCentre X g hmetric ρ hρ (β 1) Δ σs K j
  multiplicity : ∀ x : X, ((centres ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))}).ncard : ℝ) ≤
    modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
      modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)

structure EdgeFamily (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ) (Δ σc μ b s b' s' ε γc βc : ℝ) where
  centres : Set X
  finite_centres : centres.Finite
  strong : ∀ j ∈ centres,
    @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) j Δ b s
  disjoint_centres : centres.PairwiseDisjoint (fun j => ball j (Δ * ρ j / 3))
  covers_strong : ∀ a : X,
    @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} X (mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))) a Δ b s →
    ∃ j ∈ centres, dist a j < Δ * ρ j
  covers_nonslim : ∀ p ∈ DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingStratum.{u, 0} ρ hρ β 1,
    ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))) →
    ∃ j ∈ centres, dist p j < 2 * Δ * ρ j
  multiplicity : ∀ x : X, ((centres ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))}).ncard : ℝ) ≤
    modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3
        (4 * (1 + 2 * 2000000 + 1 / 3)) /
      modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3 (1 / 3)
  smoothing : X → ℝ
  smoothing_nonneg : ∀ x, 0 ≤ smoothing x
  lipschitz_smoothing : LipschitzWith (Real.toNNReal (1 + ε)) smoothing
  smoothing_value : ∀ p ∈ centres, ∀ x, |smoothing x - infDist x (closure
    {y | @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} X (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y))) y Δ b' s'})| <
      μ * (Δ * ρ p)
  chart : (j : X) → j ∈ centres →
    let A : Set X := closure
      {y | @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} X (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y))) y Δ b' s'}
    let hMc : CompleteSpace X := complete_of_compact
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
      scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g
    have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
    EdgeChart gR hnR Δ σc μ b γc βc A (fun x => ρ x / ρ j) (fun x => smoothing x / ρ j)
  chart_center : ∀ j (hj : j ∈ centres),
    let hMc : CompleteSpace X := complete_of_compact
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    (chart j hj).center = j

structure LocalChartFamily (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc : ℝ) where
  contMDiff_scale : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ ρ
  lipschitz_scale : LipschitzWith (Real.toNNReal Λ) ρ
  circle : CircleFamily 𝓘(ℝ, E3) X ρ hρ β
  slim : SlimFamily X g hmetric ρ hρ β Δ σs K
  edge : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc
  exhaustion : ∀ x : X, x ∈ DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingStratum.{u, 0} ρ hρ β 0 ∨
    (∃ j ∈ circle.centres, x ∈ ball j (2 * ρ j)) ∨
    (∃ j ∈ slim.centres, x ∈ ball j (2 * (Δ * ρ j))) ∨
    ∃ j ∈ edge.centres, dist x j < 2 * Δ * ρ j

end Data

end DifferentialGeometry.Geometry.Collapse
