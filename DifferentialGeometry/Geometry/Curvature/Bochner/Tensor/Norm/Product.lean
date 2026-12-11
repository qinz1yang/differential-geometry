module

public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm.BochnerIdentity

public section

open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm


noncomputable section

open scoped Manifold ContDiff BigOperators Topology


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem tensorNormBochnerSplit_mc {s : ℕ}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (Xb : Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (hfields : SmoothBasisFieldsAt (I := I) basis Xb)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaT : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (hA : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov T nablaT)
    (h2 : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) cov nablaT nabla2T)
    (du : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1)
    (normSecond : (y : M) ->
      TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (hdu : DuFieldRealizes (I := I)
      (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y s (T y)) du)
    (hHess : HessianRealizesNablaDuAt (I := I) cov du normSecond x) :
    metricTrace0S2InBasis (I := I) basis gInv (normSecond x) Fin.elim0 =
      2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
            (metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2T x)) (T x) +
        2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (nablaT x) := by
  have _ : SmoothBasisFieldsAt (I := I) basis Xb := hfields
  exact laplacian_normSq_eq_two_inner_traceNablaSq_add_two_normCovGrad
    (I := I) cov g hmc basis gInv hinv T nablaT nabla2T hA h2 du normSecond hdu hHess

end


end DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm
