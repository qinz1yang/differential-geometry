module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimChart

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

structure SlimZeroLevelChart (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm g) (Δ σ : ℝ)
    {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
    (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β)
    extends SlimChart g hEnorm Δ σ α where
  zeroLevel_connected : ConnectedSpace {x // x ∈ ball p (10 ^ 6 * Δ) ∧ coord x = 0}
  zeroLevel_type :
    Nonempty ({x // x ∈ ball p (10 ^ 6 * Δ) ∧ coord x = 0} ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
      Nonempty ({x // x ∈ ball p (10 ^ 6 * Δ) ∧ coord x = 0} ≃ₜ
        (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

end DifferentialGeometry.Geometry.Collapse
