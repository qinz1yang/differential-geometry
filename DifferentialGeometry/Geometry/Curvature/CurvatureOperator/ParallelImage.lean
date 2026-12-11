module

public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Kernel
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.EndomorphismNaturality

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace E] [T2Space M] in
theorem is_parallel_image_of_is_parallel_kernel
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (A : ∀ x : M,
      (TangentSpace I x [⋀^Fin 2]→L[Real] Real) →L[Real]
        TangentSpace I x [⋀^Fin 2]→L[Real] Real)
    (hA : ∀ x,
      (twoFormMetricData (I := I) g x).IsSymmetric (A x).toLinearMap)
    (hker : IsParallelContinuousAlternatingSubmoduleFamily g
      (fun x => (A x).ker)) :
    IsParallelContinuousAlternatingSubmoduleFamily g
      (fun x => (A x).range) := by
  intro γ hγ a b hab
  let e := ParallelTransport.Construction.parallelTransportLinearEquivBetween
    (I := I) g γ hγ hab
  let F := e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
    (ι := Fin 2) (F := Real)
  let basisA := Module.finBasis Real (TangentSpace I (γ a))
  let _ : FiniteDimensional Real
      (TangentSpace I (γ a) [⋀^Fin 2]→L[Real] Real) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2) basisA)
      |>.finiteDimensional_of_finite
  let basisB := Module.finBasis Real (TangentSpace I (γ b))
  let _ : FiniteDimensional Real
      (TangentSpace I (γ b) [⋀^Fin 2]→L[Real] Real) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2) basisB)
      |>.finiteDimensional_of_finite
  change Submodule.map F.toLinearMap ((A (γ a)).range) = (A (γ b)).range
  rw [(hA (γ a)).range_eq_orthogonal_ker,
    (hA (γ b)).range_eq_orthogonal_ker]
  calc
    Submodule.map F.toLinearMap
        ((twoFormMetricData (I := I) g (γ a)).orthogonal
          ((A (γ a)).ker)) =
      (twoFormMetricData (I := I) g (γ b)).orthogonal
        (Submodule.map F.toLinearMap ((A (γ a)).ker)) := by
      apply MetricFiberData.map_orthogonal_of_inner_eq
      intro u v
      apply twoFormMetricData_inner_congrLeft
      intro X Y
      exact ParallelTransport.Construction.parallelTransportLinearEquivBetween_inner
        (I := I) g γ hγ hab X Y
    _ = (twoFormMetricData (I := I) g (γ b)).orthogonal
        ((A (γ b)).ker) := by
      rw [hker γ hγ hab]

end DifferentialGeometry.Geometry.Curvature
