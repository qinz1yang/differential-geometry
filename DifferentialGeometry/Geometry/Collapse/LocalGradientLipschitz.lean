module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.UniformSpace.Dini
public import DifferentialGeometry.Geometry.Comparison.RiemannianOutwardPoint
public import DifferentialGeometry.Geometry.Comparison.VectorAdaptedStability
public import DifferentialGeometry.Geometry.Comparison.GradientLipschitz
public import DifferentialGeometry.Geometry.Metric.TangentNorm

@[expose] public section

set_option autoImplicit false

noncomputable section
open Bundle Manifold Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]


theorem vector_adapted_metric_clauses_riemannian (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {x : M} {J χ : M → EuclideanSpace ℝ (Fin 2)} {γ : ℝ}
    (hχx : χ x = 0)
    (hχL : ∀ y ∈ ball x 100, ∀ z ∈ ball x 100, dist (χ y) (χ z) ≤ (1 + γ / 4) * dist y z)
    (hχI : ∀ y ∈ ball x 100, infDist (χ y) (ball (0 : EuclideanSpace ℝ (Fin 2)) 100) ≤
      100 * (γ / 4))
    (hχI' : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 100, infDist w (χ '' ball x 100) ≤
      100 * (γ / 4))
    (hD : ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → ∀ y ∈ ball x 300,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun w => inner ℝ e (J w - χ w)) y)
    (hgrad : ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → ∀ y ∈ ball x 300,
      Real.sqrt (g.inner y (gradFun g (fun w => inner ℝ e (J w - χ w)) y)
        (gradFun g (fun w => inner ℝ e (J w - χ w)) y)) ≤ γ / 100) :
    (∀ y ∈ ball x 100, ∀ z ∈ ball x 100, dist (J y) (J z) ≤ (1 + γ) * dist y z) ∧
      (∀ y ∈ ball x 100, infDist (J y) (ball (J x) 100) ≤ 100 * γ) ∧
      ∀ w ∈ ball (J x) 100, infDist w (J '' ball x 100) ≤ 100 * γ := by
  have h300 : (3 : ℝ) * 100 = 300 := by norm_num
  refine DifferentialGeometry.Geometry.Comparison.vector_adapted_metric_clauses_of_perturbation
    hχx hχL hχI hχI' fun y hy z hz => ?_
  exact DifferentialGeometry.Geometry.Metric.norm_sub_le_of_gradFun_inner_le_on_ball g hEnorm (D := fun w => J w - χ w) (R := 100)
    (by rw [h300]; exact hD) (by rw [h300]; exact hgrad) hy hz

end DifferentialGeometry.Geometry.Collapse
