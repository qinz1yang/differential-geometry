module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Evolution.Solution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.PositiveRicci
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciPinching

public section

open DifferentialGeometry.Geometry.Curvature.DimensionThree

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open scoped _root_.Manifold ContDiff BigOperators
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem pinchEigen3Unordered_of_pinchTensor_nonneg
    [Module.Finite ℝ E]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {delta t : Real} {x : M}
    {l1 l2 l3 : Real}
    {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    (horth : DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
      (I := I) (S.metric t) x basis)
    (hdiag : DifferentialGeometry.Geometry.Curvature.RicciDiagAt
      (I := I) (S.ricciAt t x) (S.scalar t x) l1 l2 l3 basis)
    (hric :
      DifferentialGeometry.Analysis.Parabolic.TwoTensorNonnegativeAt (I := I) (M := M)
        (DifferentialGeometry.Analysis.Parabolic.twoTensorSecToFamily (I := I) (M := M) S.ricci t)
          x)
    (hpinch :
      DifferentialGeometry.Analysis.Parabolic.TwoTensorNonnegativeAt (I := I) (M := M)
        (pinchTensor (I := I) (M := M)
          (fun t : Real => S.metric t)
          (DifferentialGeometry.Analysis.Parabolic.twoTensorSecToFamily (I := I) (M := M) S.ricci)
          S.scalar delta t) x)
    (hdelta0 : 0 <= delta) :
    DifferentialGeometry.Geometry.Curvature.PinchEigen3Unordered l1 l2 l3 delta := by
  refine pinchEigen3Unordered_of_ricci_nonneg_and_shifted_pinch
    (I := I) (M := M) horth hdiag ?_ ?_ hdelta0
  · intro v
    simpa [DifferentialGeometry.Analysis.Parabolic.twoTensorSecToFamily] using
      hric v
  · intro v
    simpa [pinchTensor, DifferentialGeometry.Analysis.Parabolic.twoTensorSecToFamily,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
      using hpinch v

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem cubic_reaction_sub_pinching_term_nonneg_at
    [Module.Finite ℝ E]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {delta epsilon t : Real} {x : M}
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (hdelta0 : 0 <= delta)
    (hepsilon : epsilon <= 2 * delta ^ 2)
    (hric :
      DifferentialGeometry.Analysis.Parabolic.TwoTensorNonnegativeAt
        (I := I) (M := M)
        (DifferentialGeometry.Analysis.Parabolic.twoTensorSecToFamily (I := I) (M := M) S.ricci t)
          x)
    (hpinch :
      DifferentialGeometry.Analysis.Parabolic.TwoTensorNonnegativeAt
        (I := I) (M := M)
        (pinchTensor (I := I) (M := M)
          (fun t : Real => S.metric t)
          (DifferentialGeometry.Analysis.Parabolic.twoTensorSecToFamily (I := I) (M := M) S.ricci)
          S.scalar delta t) x) :
    0 <=
      cubicQ S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (ricciCube (I := I) S) t x
        - epsilon * DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t x *
          traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) t x := by
  classical
  rcases DifferentialGeometry.Geometry.Curvature.ricciEigen3 (I := I) (S.metric t)
      (S.ricciAt t x) hdim (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt_symm (I := I) S t x) with
    ⟨basis, l1, l2, l3, horth, hdiag0⟩
  have hScalarTrace :
      DifferentialGeometry.Geometry.Curvature.ScalarRealizesRicciTraceAt (I := I)
        (S.scalar t x) (S.ricciAt t x) DifferentialGeometry.Geometry.Curvature.delta3 basis := by
    have htr := scalarRealizesRicciTraceAt_delta3 (I := I) (S.metric t)
      (S.ricciAt t x) horth
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply] using htr
  have hscalar :
      S.scalar t x = DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 :=
    scalar_eq_of_scalarRealizesRicciTraceAt_of_ricciDiagAt (I := I) hScalarTrace hdiag0
  have hscalarMetric :
      DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I)
          (S.metric t) (S.ricciAt t x) =
        DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 := by
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply] using hscalar
  have hdiag :
      DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
        (S.scalar t x) l1 l2 l3 basis := by
    exact ⟨hscalar, hdiag0.2⟩
  have hctx :
      DifferentialGeometry.Geometry.Curvature.PinchEigen3Unordered l1 l2 l3 delta :=
    pinchEigen3Unordered_of_pinchTensor_nonneg
      (I := I) (M := M) S horth hdiag hric hpinch hdelta0
  have hcube :
      ricciCube (I := I) S t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 l1 l2 l3 := by
    simpa [ricciCube] using
      (ricciCubeInv_diag (I := I) (S.metric t) horth hdiag0)
  have hinv :
      MetricInverseInBasis (I := I) (S.metric t) x basis
        DifferentialGeometry.Geometry.Curvature.delta3 :=
    DifferentialGeometry.Geometry.Curvature.orthonormal_invBasis3 (I := I)
      (S.metric t) basis horth
  have hnorm :
      DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenNormSq3 l1 l2 l3 := by
    have hinner :
        ricciNormAt (I := I) (S.ricciAt t x) basis =
          DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t x := by
      simpa [DifferentialGeometry.Geometry.Metric.Family.ricciNorm] using
        (ricciNorm_inner (I := I) (S.metric t)
          (S.ricciAt t x) basis hinv)
    have hdiagNorm :
        ricciNormAt (I := I) (S.ricciAt t x) basis =
          DifferentialGeometry.Geometry.Curvature.ricciEigenNormSq3 l1 l2 l3 :=
      ricciNormAt_diag (I := I) hdiag0
    rw [← hinner]
    exact hdiagNorm
  have hq :=
    DifferentialGeometry.Geometry.Curvature.PinchEigen3Unordered.q_sub_nonneg hctx hepsilon
  have hq_fields :
      0 <=
        cubicQAt
            (DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3)
            (DifferentialGeometry.Geometry.Curvature.ricciEigenNormSq3 l1 l2 l3)
            (DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 l1 l2 l3) -
          epsilon * DifferentialGeometry.Geometry.Curvature.ricciEigenNormSq3 l1 l2 l3 *
            traceFreeRicciNormSqAt
              (DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3)
              (DifferentialGeometry.Geometry.Curvature.ricciEigenNormSq3 l1 l2 l3) := by
    simpa [cubicQ_eigen, trace_free_ricci_norm_sq_eigenvalues] using hq
  simpa [cubicQ, traceFreeRicciNormSq, traceFreeRicciNormSqOf,
    traceFreeRicciNormSqAtOf, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply,
    hscalarMetric, hnorm, hcube] using hq_fields

end DifferentialGeometry.RicciFlow
