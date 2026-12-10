module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.OpenRestriction
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Restriction

public section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm

open DifferentialGeometry.Geometry.TensorField.Coordinates.Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem tensor02CovDerivNormWith_eq_of_eventuallyEq
    (gcov gnorm : SmoothRiemannianMetric I M)
    (A B : Tensor0SField (I := I) (M := M) (n := ∞) 2) (a : ℕ) (x : M)
    (hAB : ∀ᶠ y in 𝓝 x, A y = B y) :
    Bounds.tensor02CovDerivNormWith a A gcov gnorm x =
      Bounds.tensor02CovDerivNormWith a B gcov gnorm x := by
  obtain ⟨V, hV, hopen, hx⟩ := mem_nhds_iff.mp hAB
  let U : TopologicalSpace.Opens M := ⟨V, hopen⟩
  have heq : restrictOpen0S (I := I) 2 (V := U) A =
      restrictOpen0S (I := I) 2 (V := U) B := by
    ext y v
    exact congrArg (fun T => T v) (hV y.property)
  have hA := covDerivOfField_restrictOpen gcov U
    (restrictOpen0S (I := I) 2 (V := U) A) A (fun _ _ => rfl) a ⟨x, hx⟩
  have hB := covDerivOfField_restrictOpen gcov U
    (restrictOpen0S (I := I) 2 (V := U) B) B (fun _ _ => rfl) a ⟨x, hx⟩
  have hderiv : covDerivOfField gcov A a x = covDerivOfField gcov B a x := by
    ext v
    rw [← hA v, ← hB v, heq]
  unfold Bounds.tensor02CovDerivNormWith
  rw [tensor02_cov_deriv_eq_cov_deriv_of_field, tensor02_cov_deriv_eq_cov_deriv_of_field,
    hderiv]

end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm
