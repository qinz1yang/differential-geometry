module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Scaling
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative


open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.TensorField.Coordinates.Field

universe uE uH u

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

theorem tensor02CovDerivNormWith_pullback_scale (g : SmoothRiemannianMetric I M) (c : ℝ)
    (hc : 0 < c) (ψ : M ≃ₘ⟮I, I⟯ M)
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (q : ℕ) (x : M) :
    Bounds.tensor02CovDerivNormWith q (Metric.Convergence.pullbackTensor02FieldCross ψ A)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (scaleMetric c hc g) ψ)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (scaleMetric c hc g) ψ) x =
      (Real.sqrt c)⁻¹ ^ (q + 2) *
        Real.sqrt (TensorInner.FiberMetric.normSq0S g (ψ x) (2 + q) (iterCov g 2 A q (ψ x))) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
    Metric.Convergence.tensor02CovDerivNormWith_pullbackTensor02FieldCross,
    tensor02CovDerivNormWith_scaleMetric g g c c hc hc A q (ψ x)]
  obtain ⟨basis, hON⟩ := TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g (ψ x)
  rw [Convergence.CovariantDerivative.Norm.tensor02CovDerivNormWith_eq_iterCov (I := I) A g q basis
    (TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON)]


end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
