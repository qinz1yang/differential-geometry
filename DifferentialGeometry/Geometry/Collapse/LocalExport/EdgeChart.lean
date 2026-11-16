module

public import DifferentialGeometry.Geometry.Collapse.EdgeReferenceChartApplications
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Metric.Approximation.EdgeDiskCoverage
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Sequences.EventualDiagonal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [mM : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

structure EdgeChart (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (Δ σ μ b γ β : ℝ) (A : Set M) (ρ F : M → ℝ) where
  center : M
  rho_center : ρ center = 1
  center_mem : center ∈ A
  Y : Type
  [instY : MetricSpace Y]
  q : Y
  split : KleinerLottApprox center (WithLp.toLp 2 ((0 : ℝ), q)) b
  Qn : M → WithLp 2 (ℝ × ℝ)
  Qn_fst : ∀ z, (Qn z).fst = (split.toFun z).fst
  coord : M → ℝ
  domain : Set M
  isOpen_domain : IsOpen domain
  closedBall_subset_domain : closedBall center (100 * Δ) ⊆ domain
  contMDiffOn_coord : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ coord domain
  coord_center : coord center = 0
  lipschitz : LipschitzWith (Real.toNNReal (1 + σ)) coord
  value : ∀ x ∈ ball center (100 * Δ), |coord x - (split.toFun x).fst| < μ * Δ
  test : ∀ x ∈ ball center (100 * Δ), ∀ x' ∈ ball center (1000 * Δ), 100 * Δ < dist x x' →
    ∀ w : TangentSpace I x, g.inner x w w = 1 →
    intrinsicGeodesic g hEnorm x w (dist x x') = x' →
    |mvfderiv (I := I) coord x w - ((split.toFun x').fst - (split.toFun x).fst) / dist x x'| < σ
  disk_subset : ball center (3 * Δ) ⊆ edgeDiskDomain center Δ (fun x => coord x.val) F ρ
  cutoff_eq_one : EqOn ((Subtype.val : ball center (100 * Δ) → M).extend
    (fun x => edgeCoordinateProfile (coord x.val / Δ) *
      edgeHeightProfile (F x.val / (Δ * ρ x.val))) 0) 1 (ball center (3 * Δ))
  collar : ∀ x ∈ ball center (100 * Δ), |coord x| ≤ 10 * Δ →
    Δ / 10 ≤ F x / ρ x → F x / ρ x ≤ 10 * Δ →
    ∃ hq : 99 / 100 ≤ ρ x ∧ ρ x ≤ 101 / 100,
      (letI := mM.rescale (ρ x)⁻¹ (inv_pos.mpr (lt_of_lt_of_le (by norm_num) hq.1));
        ∃ Φ : KleinerLottApprox x (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) β,
          ∀ y, Φ.toFun y = @planeComparisonMap M mM Qn center x Δ (ρ x) y) ∧
      let J := Comparison.Toponogov.edgeReferenceCoordinates ![coord, fun z => F z / ρ z]
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ J (ball x (300 * ρ x)) ∧
      (∀ y ∈ ball x (100 * ρ x), Function.Surjective (mvfderiv (I := I) J y)) ∧
      (∀ y ∈ ball x (100 * ρ x), ∀ z ∈ ball x (100 * ρ x),
        ‖J y - J z‖ ≤ (1 + γ) * (dist y z / ρ x)) ∧
      (∀ y ∈ ball x (100 * ρ x), infDist (J y) (ball (J x) 100) < 100 * γ) ∧
      (∀ v ∈ ball (J x) 100, ∃ y ∈ ball x (100 * ρ x), ‖J y - v‖ < 100 * γ) ∧
      ∀ y ∈ ball x (100 * ρ x), ∀ z ∈ ball x (100 * ρ x / γ), ρ x < dist y z →
        ∀ W : TangentSpace I y, g.inner y W W = 1 →
        intrinsicGeodesic g hEnorm y W (dist y z) = z →
        ‖ρ x • mvfderiv (I := I) J y W - (dist y z / ρ x)⁻¹ •
          (planeReferenceIsometry (planeComparisonMap Qn center x Δ (ρ x) z) -
            planeReferenceIsometry (planeComparisonMap Qn center x Δ (ρ x) y))‖ < γ

end DifferentialGeometry.Geometry.Collapse
