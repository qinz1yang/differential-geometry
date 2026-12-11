module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimChart
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.MinimizingDirections

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric WithLp
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

structure SlimProductModel {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {Δ σ : ℝ}
    {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
    {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}
    (c : SlimChart g hEnorm Δ σ α) (K : ℕ) where
  N : Type
  [instMetricN : MetricSpace N]
  [instChartedN : ChartedSpace H N]
  [instManifoldN : IsManifold I ∞ N]
  [instProperN : ProperSpace N]
  [instConnectedN : ConnectedSpace N]
  [instBundleN : RiemannianBundle (fun x : N => TangentSpace I x)]
  [instRiemannianN : IsRiemannianManifold I N]
  G : ContMDiffRiemannianMetric I ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 1) E (TangentSpace I : N → Type _)
  enorm : ∀ (x : N) (v : TangentSpace I x), ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x v v))
  sectional_nonneg : ∀ (x : N) (v w : TangentSpace I x), 0 ≤ G.sectionalCurvature x v w
  W : Type
  [instMetricW : MetricSpace W]
  [instCompactW : CompactSpace W]
  factor_dist : ∀ a b : W, dist a b ≤ 10 ^ 3 * Δ
  e : N ≃ᵢ WithLp 2 (ℝ × W)
  V : ∀ x : N, TangentSpace I x
  vertical : ∀ x, G.finiteMinimizingDirectionsTo
    {e.symm (toLp 2 ((e x).fst + 2 * (10 ^ 6 * Δ), (e x).snd))} x = {V x}
  dt_vertical : ∀ x, mvfderiv I (fun y => (e y).fst) x (V x) = 1
  j : PartialDiffeomorph I I N M K
  q : N
  q_mem : q ∈ j.source
  j_q : j q = p
  t_q : (e q).fst = 0
  cylinder_subset : {x | |(e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ)} ⊆ j.source
  cylinder : ∀ x, |(e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) →
    j x ∈ ball p (10 ^ 6 * Δ) ∧ |c.coord (j x) - (e x).fst| < 2 * (Δ / 100) ∧
    3 / 4 < mvfderiv I (fun y => c.coord (j y)) x (V x) ∧
    ∀ u ∈ Icc (0 : ℝ) 1,
      3 / 4 < (1 - u) * 1 + u * mvfderiv I (fun y => c.coord (j y)) x (V x) ∧
      (|(1 - u) * (e x).fst + u * c.coord (j x)| ≤ 9 / 10 * (10 ^ 6 * Δ) →
        |(e x).fst| < 9 / 10 * (10 ^ 6 * Δ) + 2 * (Δ / 100))
  fibres : ∀ y ∈ ball p (10 ^ 6 * Δ), |c.coord y| ≤ 9 / 10 * (10 ^ 6 * Δ) →
    ∃ x, |(e x).fst| < 93 / 100 * (10 ^ 6 * Δ) ∧ j x = y

end DifferentialGeometry.Geometry.Collapse
