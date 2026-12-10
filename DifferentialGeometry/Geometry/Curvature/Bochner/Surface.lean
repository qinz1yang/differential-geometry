module

public import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.CoordinateFormula
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceRicciAlgebra
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Inequality
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Curvature

noncomputable section

open _root_.Bundle Filter MeasureTheory
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global
open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff BigOperators Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] [T2Space M]

local instance surfaceSquaresMeasurable : MeasurableSpace M := borel M
local instance surfaceSquaresBorel : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] in
theorem surfaceEntropy_hessian_norm_eq_chart
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (x : M) :
    normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x) =
      chartHessFrobeniusSq (I := I) g f x := by
  classical
  let hbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x
  let cbasis : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x) :=
    chartBasisFamily (I := I) x hbase
  let cgInv : Fin (Module.finrank Real E) → Fin (Module.finrank Real E) → Real :=
    fun i j => chartInvGramMatrix (I := I) g x x i j
  have hcinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x cbasis cgInv := by
    intro i j
    constructor
    · have hmatrix := congrArg (fun A => A i j)
        (chartInvGramMatrix_mul_chartGramMatrix (I := I) g x hbase)
      simpa [Matrix.mul_apply, Matrix.one_apply, cbasis, cgInv,
        chartBasisFamily_apply] using hmatrix
    · have hmatrix := congrArg (fun A => A i j)
        (chartGramMatrix_mul_chartInvGramMatrix (I := I) g x hbase)
      simpa [Matrix.mul_apply, Matrix.one_apply, cbasis, cgInv,
        chartBasisFamily_apply] using hmatrix
  have hcb : ∀ i : Fin (Module.finrank Real E),
      cbasis i = centeredChartTangentBasis (I := I) x i := by
    intro i
    have hb : cbasis i = chartBasisVecFiber (I := I) x i x :=
      chartBasisFamily_apply (I := I) x hbase i
    rw [hb]
    exact chartBasisVecFiber_self (I := I) x i
  have hvec : ∀ i j : Fin (Module.finrank Real E),
      (fun a : Fin 2 => cbasis (if a = 0 then i else j)) = vec2 (cbasis i) (cbasis j) := by
    intro i j
    funext a
    fin_cases a <;> simp [vec2]
  have hcomp : ∀ i j : Fin (Module.finrank Real E),
      hessTensorAt (I := I) g f x (vec2 (cbasis i) (cbasis j)) =
        chartHessianTensor (I := I) g x f i j x := by
    intro i j
    rw [hessTensorAt_apply, hcb i, hcb j]
    rw [hessFun_eq_cov_grad (I := I) g f.contMDiff x
      (centeredChartTangentBasis (I := I) x i)
      (centeredChartTangentBasis (I := I) x j)]
    rw [← chartHessianTensor_eq_inner_cov_gradFun_basis_of_matrix_identity
      (I := I) g f.contMDiff x
      (chartHessianMatrixIdentity_holds (I := I) g f.contMDiff x) i j]
  rw [normSq0S_eq_coord (I := I) g x 2 cbasis cgInv hcinv
    (hessTensorAt (I := I) g f x)]
  unfold coordInner0S
  simp only [tensor0SComponent_apply]
  rw [chartHessFrobeniusSq_def, sum_fin_two_eq_sum_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [sum_fin_two_eq_sum_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have hprod :
      (∏ a : Fin 2, cgInv ((fun a' : Fin 2 => if a' = 0 then i else j) a)
        ((fun a' : Fin 2 => if a' = 0 then k else l) a)) = cgInv i k * cgInv j l := by
    rw [Fin.prod_univ_two]
    simp
  rw [hprod, hvec i j, hvec k l, hcomp i j, hcomp k l]

omit [CompleteSpace E] [IsManifold I 1 M] [T2Space M] in
private theorem surfaceSquares_gradient_pair_continuous
    (g : SmoothRiemannianMetric I M) (f h : C^∞⟮I, M; Real⟯) :
    Continuous (fun x : M => g.inner x (gradFun (I := I) g f x)
      (gradFun (I := I) g h x)) := by
  exact (contMDiff_g_inner_of_smooth_sections (I := I) g
    (gradG (I := I) g f) (gradG (I := I) g h)).continuous

private theorem surfaceSquares_bochner_pointwise
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank Real E = 2)
    (f : C^∞⟮I, M; Real⟯) (x : M) :
    normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x) =
      (1 / 2 : Real) * ΔG (I := I) g
        ⟨normGradSqFun (I := I) g f, normGradSqFun_contMDiff g f.contMDiff⟩ x -
      (1 / 2 : Real) * (metricScalarAt (I := I) g x * normGradSqFun (I := I) g f x) -
      g.inner x (gradFun (I := I) g f x)
        (gradFun (I := I) g (ΔG (I := I) g f) x) := by
  let dimensionPositive : NeZero (Module.finrank Real E) := ⟨by rw [hdim]; decide⟩
  have hb := bochner_pointwise_half_grad_normSq_of_boundaryless (I := I) g f.contMDiff x
  rw [← surfaceEntropy_hessian_norm_eq_chart g f x,
    DifferentialGeometry.Geometry.Curvature.ricciTensor_apply_of_finrank_two g hdim] at hb
  change (1 / 2 : Real) * ΔG (I := I) g
      ⟨normGradSqFun (I := I) g f, normGradSqFun_contMDiff g f.contMDiff⟩ x =
    normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x) +
      (metricScalarAt (I := I) g x / 2) * normGradSqFun (I := I) g f x +
      g.inner x (gradFun (I := I) g f x)
        (gradFun (I := I) g (ΔG (I := I) g f) x) at hb
  linarith

section ClosedSurface

variable [CompactSpace M]

theorem integral_laplacian_sq_eq_integral_hessian_sq_add_half_scalar_grad_sq
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank Real E = 2)
    (f : C^∞⟮I, M; Real⟯) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    (∫ x, (ΔG (I := I) g f x) ^ 2 ∂μ) =
      (∫ x, normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x) ∂μ) +
        (1 / 2 : Real) * ∫ x, metricScalarAt (I := I) g x *
          normGradSqFun (I := I) g f x ∂μ := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let finiteVolume : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let n : C^∞⟮I, M; Real⟯ :=
    ⟨normGradSqFun (I := I) g f, normGradSqFun_contMDiff g f.contMDiff⟩
  let d : C^∞⟮I, M; Real⟯ := ⟨ΔG (I := I) g f, Δ_g_contMDiff g f⟩
  have hLint : Integrable (ΔG (I := I) g n) μ :=
    (Δ_g_contMDiff g n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRint : Integrable (fun x : M => metricScalarAt (I := I) g x *
      normGradSqFun (I := I) g f x) μ :=
    ((metricScalar_smooth g).continuous.mul
      (normGradSqFun_continuous g f.contMDiff)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hPint : Integrable (fun x : M => g.inner x (gradFun (I := I) g f x)
      (gradFun (I := I) g (ΔG (I := I) g f) x)) μ :=
    (surfaceSquares_gradient_pair_continuous g f d).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hLapzero : (∫ x, ΔG (I := I) g n x ∂μ) = 0 :=
    integral_divergence_eq_zero_of_compact (I := I) g (gradG (I := I) g n)
  have hPair : (∫ x, g.inner x (gradFun (I := I) g f x)
      (gradFun (I := I) g (ΔG (I := I) g f) x) ∂μ) =
      -(∫ x, (ΔG (I := I) g f x) ^ 2 ∂μ) := by
    calc
      (∫ x, g.inner x (gradFun (I := I) g f x)
          (gradFun (I := I) g (ΔG (I := I) g f) x) ∂μ) =
          ∫ x, g.inner x (gradFun (I := I) g (ΔG (I := I) g f) x)
            (gradFun (I := I) g f x) ∂μ := by
        exact integral_congr_ae (Eventually.of_forall (fun x => g.symm x _ _))
      _ = -(∫ x, ΔG (I := I) g f x * ΔG (I := I) g f x ∂μ) :=
        Analysis.Integration.DivergenceTheorem.Green.green_first_integral_inner_grad_eq_neg_integral_smul_laplacian (I := I)
          g d.contMDiff f.contMDiff (HasCompactSupport.of_compactSpace _)
      _ = -(∫ x, (ΔG (I := I) g f x) ^ 2 ∂μ) := by simp only [pow_two]
  have hIntegral :
      (∫ x, normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x) ∂μ) =
      ∫ x, (1 / 2 : Real) * ΔG (I := I) g n x -
        (1 / 2 : Real) * (metricScalarAt (I := I) g x * normGradSqFun (I := I) g f x) -
        g.inner x (gradFun (I := I) g f x)
          (gradFun (I := I) g (ΔG (I := I) g f) x) ∂μ :=
    integral_congr_ae (Eventually.of_forall (surfaceSquares_bochner_pointwise g hdim f))
  have hsplit := integral_sub
    ((hLint.const_mul (1 / 2 : Real)).sub (hRint.const_mul (1 / 2 : Real))) hPint
  simp only [Pi.sub_apply] at hsplit
  rw [hsplit,
    integral_sub (hLint.const_mul (1 / 2 : Real)) (hRint.const_mul (1 / 2 : Real)),
    integral_const_mul,
    integral_const_mul, hLapzero, hPair] at hIntegral
  change (∫ x, (ΔG (I := I) g f x) ^ 2 ∂μ) =
    (∫ x, normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x) ∂μ) +
      (1 / 2 : Real) * ∫ x, metricScalarAt (I := I) g x *
        normGradSqFun (I := I) g f x ∂μ
  linarith

end ClosedSurface

end

end DifferentialGeometry.Geometry.Curvature
