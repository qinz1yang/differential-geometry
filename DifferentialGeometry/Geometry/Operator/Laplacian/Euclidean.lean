module

public import DifferentialGeometry.Geometry.Operator.Laplacian.Coordinates
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Dual

public section

noncomputable section
open Bundle Manifold Set
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff BigOperators Matrix

namespace DifferentialGeometry.Geometry

private lemma euclidean_chartHessian_apply
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → ℝ} {z : E} (hF : ContDiffAt ℝ 2 F z)
    (i j : Fin (Module.finrank ℝ E)) :
    chartHessianTensor (I := 𝓘(ℝ, E)) (euclideanMetric (E := E)) z F i j z =
      fderiv ℝ (fderiv ℝ F) z (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i)
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E j) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simp only [chartHessianTensor_def, chartChristoffel_euclideanMetric,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero,
    chartIteratedPartialDeriv_def,
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv]
  rw [extChartAt_model_space_eq_id]
  simp only [PartialEquiv.refl_coe, id_eq]
  have hscalar : DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE
      (I := 𝓘(ℝ, E)) z F = F := by
    funext y
    simp [DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE_def]
  rw [hscalar]
  change (fderiv ℝ (fun y => fderiv ℝ F y (chartModelBasis E j)) z)
      (chartModelBasis E i) = _
  rw [fderiv_clm_apply hfd (differentiableAt_const _)]
  simp

private lemma euclidean_laplacian_chart_formula
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → ℝ} {z : E} (hF : ContDiffAt ℝ 2 F z) :
    laplacian (leviCivitaConnection (euclideanMetric (E := E))) (euclideanMetric (E := E)) F z =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := 𝓘(ℝ, E)) (euclideanMetric (E := E)) z z i j *
          fderiv ℝ (fderiv ℝ F) z
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i)
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E j) := by
  have h := laplacian_comp_extChartAt (I := 𝓘(ℝ, E))
    (euclideanMetric (E := E)) z (mem_chart_source E z) hF
  rw [extChartAt_model_space_eq_id] at h
  simp only [chartInvGramOnE_def, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, PartialEquiv.refl_symm, Function.comp_id, id_eq,
    chartChristoffel_euclideanMetric, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, sub_zero] at h
  simpa only [euclidean_chartHessian_apply hF] using h

theorem laplacian_euclideanMetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → ℝ} {z : E} (hF : ContDiffAt ℝ 2 F z) :
    laplacian (leviCivitaConnection (euclideanMetric (E := E))) (euclideanMetric (E := E)) F z =
      Laplacian.laplacian F z := by
  let I := 𝓘(ℝ, E)
  let g := euclideanMetric (E := E)
  let hbase : z ∈ (trivializationAt E (TangentSpace I) z).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' z
  let B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I z) :=
    Coordinates.Frame.chartBasisFamily (I := I) z hbase
  let GInv : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => chartInvGramMatrix (I := I) g z z i j
  have hB : ∀ i, B i = DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber
      (I := I) z i z := by
    intro i
    exact Coordinates.Frame.chartBasisFamily_apply (I := I) z hbase i
  have hB_model : ∀ i, B i = DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i := by
    intro i
    rw [hB i, chartBasisVecFiber_self,
      DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis_apply,
      DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_symm_apply]
  have hgram : ∀ k l, g.inner z (B k) (B l) =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g z z k l := by
    intro k l
    rw [hB k, hB l]
    exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply
      (I := I) g z z k l).symm
  have hinv : MetricInverseInBasis (I := I) g z B GInv := by
    intro i j
    constructor
    · simp only [hgram, GInv]
      rw [← Matrix.mul_apply, chartInvGramMatrix_mul_chartGramMatrix
        (I := I) g z hbase, Matrix.one_apply]
    · simp only [hgram, GInv]
      rw [← Matrix.mul_apply, chartGramMatrix_mul_chartInvGramMatrix
        (I := I) g z hbase, Matrix.one_apply]
  let H : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ F) z
  let A : E →ₗ[ℝ] E := (InnerProductSpace.continuousLinearMapOfBilin H).toLinearMap
  have hHA : ∀ u v : E, inner ℝ (A u) v = H u v := by
    intro u v
    change inner ℝ ((InnerProductSpace.continuousLinearMapOfBilin H) u) v = H u v
    exact InnerProductSpace.continuousLinearMapOfBilin_apply H u v
  have htrace : LinearMap.trace ℝ (TangentSpace I z) A =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        GInv i j * H (B i) (B j) := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.linearMap_trace_eq_sum_inv_inner_apply (I := I) g z B GInv hinv A]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun r => GInv i j * r) (by
      change inner ℝ (A (B i)) (B j) = H (B i) (B j)
      exact hHA (B i) (B j))
  have htrace_std : LinearMap.trace ℝ (TangentSpace I z) A =
      ∑ i : Fin (Module.finrank ℝ E),
        H (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) := by
    change LinearMap.trace ℝ E A =
      ∑ i : Fin (Module.finrank ℝ E),
        H (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)
    rw [LinearMap.trace_eq_sum_inner A (stdOrthonormalBasis ℝ E)]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm, hHA]
  rw [euclidean_laplacian_chart_formula hF]
  simp_rw [← hB_model]
  change (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      GInv i j * H (B i) (B j)) = Laplacian.laplacian F z
  rw [← htrace, htrace_std]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  rfl

end DifferentialGeometry.Geometry
