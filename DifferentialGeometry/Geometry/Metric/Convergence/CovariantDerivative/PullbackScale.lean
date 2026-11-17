module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Scaling
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle

universe uE uH u

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

theorem tensor02CovDerivNormWith_pullback_scale (g : SmoothRiemannianMetric I M) (c : ℝ)
    (hc : 0 < c) (ψ : M ≃ₘ⟮I, I⟯ M)
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (q : ℕ) (x : M) :
    tensor02CovDerivNormWith q (Metric.Convergence.pullbackTensor02FieldCross ψ A)
        (Diffeomorph.pullbackMetric (scaleMetric c hc g) ψ)
        (Diffeomorph.pullbackMetric (scaleMetric c hc g) ψ) x =
      (Real.sqrt c)⁻¹ ^ (q + 2) *
        Real.sqrt (normSq0S g (ψ x) (2 + q) (iterCov g 2 A q (ψ x))) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [← Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
    Metric.Convergence.tensor02CovDerivNormWith_pullbackTensor02FieldCross,
    tensor02CovDerivNormWith_scaleMetric g g c c hc hc A q (ψ x)]
  obtain ⟨basis, hON⟩ := Tensor0SBundle.exists_orthonormal_basis (I := I) g (ψ x)
  rw [tensor02CovDerivNormWith_eq_iterCov (I := I) A g q basis
    (Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g basis hON)]

end CheegerGromovCompactness
end DifferentialGeometry
