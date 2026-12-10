module

public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroModelBall
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCircleCore
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

universe uE uH u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section RegionCircle

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (X : Type u) [mX : MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

structure CircleFamilyOn (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ) (U₁ : Set X) where
  centres : Set X
  finite_centres : centres.Finite
  centres_subset : centres ⊆ U₁ ∩ scaledSplittingStratum.{u, 0} ρ hρ β 2
  disjoint_centres : centres.PairwiseDisjoint (fun p => ball p (ρ p / 3))
  covers : ∀ p ∈ U₁ ∩ scaledSplittingStratum.{u, 0} ρ hρ β 2, ∃ j ∈ centres,
    ball p (ρ p) ⊆ ball j (2 * ρ j)
  chart : (j : X) → j ∈ centres →
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    CircleChart I X
  chart_center : ∀ j (hj : j ∈ centres),
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    (chart j hj).center = j
  cutoff : X → X → ℝ
  contMDiff_cutoff : ∀ j ∈ centres, ContMDiff I 𝓘(ℝ, ℝ) ∞ (cutoff j)
  cutoff_mem_Icc : ∀ j ∈ centres, ∀ x, cutoff j x ∈ Icc (0 : ℝ) 1
  cutoff_eq_one : ∀ j (hj : j ∈ centres),
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    ∀ x ∈ ball j 200, ‖(chart j hj).coord x‖ ≤ 8 → cutoff j x = 1
  coord_lt_of_cutoff_ne_zero : ∀ j (hj : j ∈ centres),
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    ∀ x, cutoff j x ≠ 0 → x ∈ ball j 200 ∧ ‖(chart j hj).coord x‖ < 9
  tsupport_subset_domain : ∀ j (hj : j ∈ centres),
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    tsupport (cutoff j) ⊆ (diskPreimageOpens (ball (chart j hj).center 200) isOpen_ball
      (chart j hj).coord (chart j hj).contMDiffOn_coord.continuousOn 100 : Set X)
  plateau : ∀ j ∈ centres, ∀ x ∈ ball j (2 * ρ j), cutoff j x = 1
  tsupport_subset_ball : ∀ j ∈ centres, tsupport (cutoff j) ⊆ ball j (200 * ρ j)
  multiplicity : ∀ x : X, ((centres ∩ {j | x ∈ tsupport (cutoff j)}).ncard : ℝ) ≤
    modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
      modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)

end RegionCircle

section RegionData

variable (X : Type u) [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X]

structure SlimCentreOn (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (β₁ Δ σs : ℝ) (K : ℕ) (j : X) where
  Z : Type
  [instZ : MetricSpace Z]
  z : Z
  factor_dist : ∀ y y' : Z, dist y y' ≤ 10 ^ 3 * Δ
  split : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z)) (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ j
    (WithLp.toLp 2 ((0 : ℝ), z)) β₁
  zeroLevelChart :
    let hMc : CompleteSpace X := ‹CompleteSpace X›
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
    let hMc : CompleteSpace X := ‹CompleteSpace X›
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    SlimProductModel zeroLevelChart.toSlimChart K

structure SlimFamilyOn (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ) (U₁ : Set X) where
  centres : Set X
  finite_centres : centres.Finite
  centres_subset : centres ⊆ {p | p ∈ U₁ ∧ p ∈ scaledSplittingStratum.{u, 0} ρ hρ β 1 ∧
    (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 ((0 : ℝ), z)) (β 1)))}
  disjoint_centres : centres.PairwiseDisjoint (fun j => ball j (Δ * ρ j / 3))
  covers : ∀ p ∈ U₁ ∩ scaledSplittingStratum.{u, 0} ρ hρ β 1,
    (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))) →
    ∃ j ∈ centres, ball p (Δ * ρ p) ⊆ ball j (2 * (Δ * ρ j))
  centre : (j : X) → j ∈ centres → SlimCentreOn X g hmetric ρ hρ (β 1) Δ σs K j
  multiplicity : ∀ x : X, ((centres ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))}).ncard : ℝ) ≤
    modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
      modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)

structure EdgeFamilyOn (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ) (Δ σc μ b s b' s' ε γc βc : ℝ)
    (U₁ U₂ : Set X) where
  centres : Set X
  finite_centres : centres.Finite
  centres_subset : centres ⊆ U₁
  strong : ∀ j ∈ centres,
    @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) j Δ b s
  disjoint_centres : centres.PairwiseDisjoint (fun j => ball j (Δ * ρ j / 3))
  covers_strong : ∀ a ∈ U₁,
    @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} X (mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))) a Δ b s →
    ∃ j ∈ centres, dist a j < Δ * ρ j
  covers_nonslim : ∀ p ∈ U₂ ∩ scaledSplittingStratum.{u, 0} ρ hρ β 1,
    ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z))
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
    let hMc : CompleteSpace X := ‹CompleteSpace X›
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
    let hMc : CompleteSpace X := ‹CompleteSpace X›
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    (chart j hj).center = j

structure ChartFamilyOn (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc : ℝ) (U₁ U₂ : Set X) where
  contMDiff_scale : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ ρ
  lipschitz_scale : LipschitzWith (Real.toNNReal Λ) ρ
  circle : CircleFamilyOn 𝓘(ℝ, E3) X ρ hρ β U₁
  slim : SlimFamilyOn X g hmetric ρ hρ β Δ σs K U₁
  edge : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂
  exhaustion : ∀ x ∈ U₂, x ∈ scaledSplittingStratum.{u, 0} ρ hρ β 0 ∨
    (∃ j ∈ circle.centres, x ∈ ball j (2 * ρ j)) ∨
    (∃ j ∈ slim.centres, x ∈ ball j (2 * (Δ * ρ j))) ∨
    ∃ j ∈ edge.centres, dist x j < 2 * Δ * ρ j

structure ChartFamilyQOn (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax : ℝ) (U₁ U₂ : Set X)
    extends ChartFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc U₁ U₂ where
  circle_cutoff_eq : ∀ j (hj : j ∈ circle.centres),
    let c := circle.chart j hj
    let ζ := circle.cutoff j
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    ζ = c.formulaCutoff
  slim_cutoff_eq : ∀ j (hj : j ∈ slim.centres),
    let S := slim.centre j hj
    let P := S.zeroLevelChart
    letI := S.instZ
    let hMc : CompleteSpace X := ‹CompleteSpace X›
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    P.cutoff = P.toSlimChart.formulaCutoff
  sectional_buffer : ∀ L, 0 < L → L ≤ Lmax → ∀ p ∈ U₁, ∀ y ∈ ball p (L * ρ p),
    Comparison.SectionalBoundedBelowAt g y (-((L * ρ p) ^ 2)⁻¹)

structure ChartFamilyEOn (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ : ℝ) (U₁ U₂ : Set X)
    extends ChartFamilyQOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax U₁ U₂ where
  edge_coarse : ∀ j (hj : j ∈ edge.centres),
    let c := edge.chart j hj
    let A : Set X := closure
      {y | @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{u, 0} X (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y))) y Δ b' s'}
    let hMc : CompleteSpace X := ‹CompleteSpace X›
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    (c.Qn j = 0 ∧
      (∀ x ∈ ball j (200 * Δ), ∀ y ∈ ball j (200 * Δ),
        (|dist (c.Qn x) (c.Qn y) - dist x y| ≤ τ * Δ)) ∧
      (∀ x ∈ ball j (200 * Δ), 0 ≤ (c.Qn x).snd) ∧
      (∀ z : WithLp 2 (ℝ × ℝ), (|z.fst| ≤ 100 * Δ) → z.snd ∈ Icc 0 (100 * Δ) →
        ∃ x ∈ ball j (200 * Δ), dist (c.Qn x) z ≤ τ * Δ) ∧
      (∀ a ∈ A ∩ ball j (190 * Δ), (c.Qn a).snd ≤ τ * Δ) ∧
      (∀ t : ℝ, (|t| ≤ 100 * Δ) → ∃ a ∈ A ∩ ball j (190 * Δ),
        dist (c.Qn a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ))

structure CircleAdaptedCentreOn (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ) (γ : ℝ) (U₁ : Set X)
    (C : CircleFamilyOn 𝓘(ℝ, E3) X ρ hρ β U₁) (j : X) (hj : j ∈ C.centres) where
  Y : Type
  [instY : MetricSpace Y]
  a : Y
  split : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ² × Y)) (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ j
    (WithLp.toLp 2 ((0 : ℝ²), a)) (β 2)
  adapted :
    let c := C.chart j hj
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    ∀ x ∈ ball j 200, ‖c.coord x - (split.toFun x).fst‖ < γ
  lipschitz :
    let c := C.chart j hj
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    LipschitzOnWith (Real.toNNReal (1 + γ)) c.coord (ball j 200)
  test :
    let c := C.chart j hj
    let hMc : CompleteSpace X := ‹CompleteSpace X›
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
    ∀ x ∈ ball j 200, ∀ z ∈ ball j (201 * 10000), 201 < dist x z →
      ∀ w : TangentSpace 𝓘(ℝ, E3) x, gR.inner x w w = 1 →
      intrinsicGeodesic gR hnR x w (dist x z) = z →
      ‖mvfderiv (I := 𝓘(ℝ, E3)) c.coord x w -
        (dist x z)⁻¹ • ((split.toFun z).fst - (split.toFun x).fst)‖ < γ

end RegionData

section RegionZero

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type) [mM : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

structure ZeroModelFamilyOn (g : SmoothRiemannianMetric I M) (ρ : M → ℝ)
    (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ) {ι : Type} (N C : ι → Type) [∀ b, MetricSpace (N b)]
    [∀ b, ChartedSpace H (N b)] [∀ b, MetricSpace (C b)] (o : ∀ b, C b) (δ ε e T V : ℝ)
    (U₁ : Set M) where
  centres : Set M
  finite_centres : centres.Finite
  centres_subset : centres ⊆ U₁
  zero : (i : M) → i ∈ centres → ZeroModelBall I M g N C o δ ε e
  zero_center : ∀ i (hi : i ∈ centres), (zero i hi).center = i
  radius_mem : ∀ i (hi : i ∈ centres),
    T * ρ i ≤ (zero i hi).radius ∧ (zero i hi).radius ≤ V * ρ i
  disjoint : ∀ i (hi : i ∈ centres) j (hj : j ∈ centres), i ≠ j →
    Disjoint (ball i (zero i hi).radius) (ball j (zero j hj).radius)
  meets_stratum : ∀ i (hi : i ∈ centres),
    (ball i (zero i hi).radius ∩ scaledSplittingStratum.{0, 0} ρ hρ β 0).Nonempty
  covers_stratum : U₁ ∩ scaledSplittingStratum.{0, 0} ρ hρ β 0 ⊆
    ⋃ i, ⋃ (hi : i ∈ centres), ball i ((zero i hi).radius / 10)
  one_end : ∀ i (hi : i ∈ centres), ∀ K : Set (N (zero i hi).model), IsCompact K →
    ∀ a₁ a₂ : N (zero i hi).model,
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a₁) →
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a₂) →
      connectedComponentIn Kᶜ a₁ = connectedComponentIn Kᶜ a₂

end RegionZero

structure LocalChartFamilyWithZeroModelsOn (X : Type) [mX : MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ) (U₁ U₂ : Set X)
    extends ChartFamilyEOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ U₁ U₂ where
  circleAdapted : ∀ j (hj : j ∈ circle.centres),
    CircleAdaptedCentreOn X g hmetric ρ hρ β γ U₁ circle j hj
  N : X → Type
  C : X → Type
  [instMetricN : ∀ a, MetricSpace (N a)]
  [instChartedN : ∀ a, ChartedSpace E3 (N a)]
  [instMetricC : ∀ a, MetricSpace (C a)]
  o : ∀ a, C a
  zero : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁

section Closed

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

def CircleFamilyOn.ofClosed (C : CircleFamily 𝓘(ℝ, E3) X ρ hρ β) :
    CircleFamilyOn 𝓘(ℝ, E3) X ρ hρ β univ :=
  { C with
    centres_subset := fun _ hj => ⟨mem_univ _, C.centres_subset hj⟩
    covers := fun p hp => C.covers p hp.2 }

def SlimCentreOn.ofClosed {j : X} (S : SlimCentre X g hmetric ρ hρ (β 1) Δ σs K j) :
    SlimCentreOn X g hmetric ρ hρ (β 1) Δ σs K j :=
  { S with }

def SlimFamilyOn.ofClosed (S : SlimFamily X g hmetric ρ hρ β Δ σs K) :
    SlimFamilyOn X g hmetric ρ hρ β Δ σs K univ :=
  { S with
    centres_subset := fun _ hj => ⟨mem_univ _, (S.centres_subset hj).1, (S.centres_subset hj).2⟩
    covers := fun p hp => S.covers p hp.2
    centre := fun j hj => SlimCentreOn.ofClosed (S.centre j hj) }

def EdgeFamilyOn.ofClosed (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) :
    EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc univ univ :=
  { F with
    centres_subset := subset_univ _
    covers_strong := fun a _ ha => F.covers_strong a ha
    covers_nonslim := fun p hp => F.covers_nonslim p hp.2 }

def ZeroModelFamilyOn.ofClosed {ι : Type} {N C : ι → Type} [∀ a, MetricSpace (N a)]
    [∀ a, ChartedSpace E3 (N a)] [∀ a, MetricSpace (C a)] {o : ∀ a, C a}
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) :
    ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V univ :=
  { Z with
    centres_subset := subset_univ _
    covers_stratum := fun _ hx => Z.covers_stratum hx.2 }

def LocalChartFamilyWithZeroModelsOn.ofClosed
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V) :
    LocalChartFamilyWithZeroModelsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      univ univ where
  contMDiff_scale := P.contMDiff_scale
  lipschitz_scale := P.lipschitz_scale
  circle := CircleFamilyOn.ofClosed P.circle
  slim := SlimFamilyOn.ofClosed P.slim
  edge := EdgeFamilyOn.ofClosed P.edge
  exhaustion := fun x _ => P.exhaustion x
  circle_cutoff_eq := P.circle_cutoff_eq
  slim_cutoff_eq := P.slim_cutoff_eq
  sectional_buffer := fun L hL hLm p _ => P.sectional_buffer L hL hLm p
  edge_coarse := P.edge_coarse
  circleAdapted := fun j hj => { P.circleAdapted j hj with }
  N := P.N
  C := P.C
  instMetricN := P.instMetricN
  instChartedN := P.instChartedN
  instMetricC := P.instMetricC
  o := P.o
  zero :=
    letI := P.instMetricN
    letI := P.instChartedN
    letI := P.instMetricC
    ZeroModelFamilyOn.ofClosed P.zero

end Closed

end DifferentialGeometry.Geometry.Collapse
