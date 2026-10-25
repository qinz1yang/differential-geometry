import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
import DifferentialGeometry.Analysis.Integration.Measure.Family.Basic
import DifferentialGeometry.Analysis.Sobolev.Approximation.Density.FirstOrder
import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.BanachManifold
import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartBound
import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartIdentity
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.Basic
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Equivalence.Basic
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp.Basic
import DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Subcritical
import DifferentialGeometry.Analysis.Sobolev.Manifold.Measure.UniformChartComparison
import DifferentialGeometry.Analysis.Sobolev.Manifold.Morrey.Basic
import DifferentialGeometry.External.DeGiorgi.SobolevPoincare
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Metric.Comparison.BallMonotonicity
import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
import DifferentialGeometry.Analysis.Multilinear.Curry.Basic
import DifferentialGeometry.Analysis.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Geometry.TensorField.Product.Basis

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Equivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

local notation "EuclN_E" =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma sq_partials_scalarOnE_le_norm_fderiv_scalarOnE_sq
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (α : M) (f : M → ℝ) (y : E) :
    (∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) k
            (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
              (I := I) α f) y)^2) ≤
      (∑ k : Fin (Module.finrank ℝ E),
        ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖^2) *
          ‖fderiv ℝ
            (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
              (I := I) α f) y‖^2 := by
  classical
  let _ := g
  have h_each : ∀ k,
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv
          (E := E) k
          (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
            (I := I) α f) y)^2 ≤
        ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖^2 *
          ‖fderiv ℝ
            (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
              (I := I) α f) y‖^2 := by
    intro k
    have hop_le := (fderiv ℝ
        (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
          (I := I) α f) y).le_opNorm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)
    have hsq_le : (DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) k
            (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
              (I := I) α f) y)^2 ≤
          (‖fderiv ℝ
            (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
              (I := I) α f) y‖ * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖)^2 := by
      unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
      have habs : |(fderiv ℝ
            (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
              (I := I) α f) y) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)| ≤
          ‖fderiv ℝ
            (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
              (I := I) α f) y‖ * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖ := by
        have h_norm_eq : ‖(fderiv ℝ
            (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
              (I := I) α f) y) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)‖ =
            |(fderiv ℝ
              (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
                (I := I) α f) y) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)| :=
          Real.norm_eq_abs _
        rw [← h_norm_eq]
        exact hop_le
      have h_sq_abs :
          ((fderiv ℝ
              (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
                (I := I) α f) y) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k))^2 =
          |(fderiv ℝ
              (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
                (I := I) α f) y) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)|^2 := by
        rw [sq_abs]
      rw [h_sq_abs]
      have hABS_nn : 0 ≤ |(fderiv ℝ
            (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
              (I := I) α f) y) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)| := abs_nonneg _
      have hRHS_nn : 0 ≤ ‖fderiv ℝ
          (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
            (I := I) α f) y‖ * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      exact pow_le_pow_left₀ hABS_nn habs 2
    refine hsq_le.trans ?_
    rw [mul_pow]
    rw [mul_comm]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => h_each k)).trans ?_
  rw [← Finset.sum_mul]

noncomputable def toEuclideanBasisSqSum : ℝ :=
  ∑ k : Fin (Module.finrank ℝ E),
    ‖(toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)‖^2

lemma toEuclideanBasisSqSum_nonneg :
    (0 : ℝ) ≤ toEuclideanBasisSqSum (E := E) :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

omit [IsManifold I ∞ M] in
private lemma chartSmoothExt_toEuclidean_eq_scalarOnE
    (α : M) (f : M → ℝ) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
        (I := I) (M := M) α f
        ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y) =
      DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
        (I := I) α f y := by
  classical
  unfold DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
  have hsymm : (toEuclidean (E := E)).symm
      ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y) = y :=
    (toEuclidean (E := E)).symm_apply_apply y
  simp only [hsymm, hy, ite_true]
  rfl

omit [IsManifold I ∞ M] in
lemma sq_partials_scalarOnE_le_chartSmoothExt_fderiv
    [I.Boundaryless]
    (α : M) {f : M → ℝ}
    (h_smooth_ext : ContDiff ℝ ∞
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
          (I := I) (M := M) α f)) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    (∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) k
            (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
              (I := I) α f) y)^2) ≤
      toEuclideanBasisSqSum (E := E) *
        ‖fderiv ℝ
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
            (I := I) (M := M) α f)
          ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y)‖^2 := by
  classical
  have h_target_open : IsOpen (extChartAt I α).target :=
    isOpen_extChartAt_target (I := I) α
  have h_target_nhds : (extChartAt I α).target ∈ 𝓝 y :=
    h_target_open.mem_nhds hy
  have h_eqf : (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
      (I := I) α f) =ᶠ[𝓝 y]
      ((DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
        (I := I) (M := M) α f) ∘
        (fun z : E => (toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) z)) := by
    filter_upwards [h_target_nhds] with z hz
    exact (chartSmoothExt_toEuclidean_eq_scalarOnE (I := I) (M := M) α f hz).symm
  have h_fderiv_eq : fderiv ℝ
      (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
        (I := I) α f) y =
      fderiv ℝ
        ((DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
          (I := I) (M := M) α f) ∘
          (fun z : E => (toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) z)) y :=
    h_eqf.fderiv_eq
  have h_ChartSmoothExt_diffAt : DifferentiableAt ℝ
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
        (I := I) (M := M) α f)
      ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y) :=
    h_smooth_ext.differentiable (by simp) _
  have h_TE_diffAt : DifferentiableAt ℝ
      (fun z : E => (toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) z) y :=
    (toEuclidean (E := E) : E ≃L[ℝ] EuclN_E).differentiable.differentiableAt
  have h_fderiv_comp : fderiv ℝ
      ((DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
        (I := I) (M := M) α f) ∘
        (fun z : E => (toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) z)) y =
      (fderiv ℝ
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
          (I := I) (M := M) α f)
        ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y)).comp
        (fderiv ℝ
          (fun z : E => (toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) z) y) :=
    fderiv_comp y h_ChartSmoothExt_diffAt h_TE_diffAt
  have h_TE_fderiv : fderiv ℝ
      (fun z : E => (toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) z) y =
      ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) :
        E →L[ℝ] EuclN_E) :=
    (toEuclidean (E := E) : E ≃L[ℝ] EuclN_E).fderiv
  rw [h_TE_fderiv] at h_fderiv_comp
  have h_each : ∀ k,
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv
          (E := E) k
          (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
            (I := I) α f) y)^2 ≤
        ‖fderiv ℝ
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
            (I := I) (M := M) α f)
          ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y)‖^2 *
        ‖(toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)‖^2 := by
    intro k
    have h_partial_eq :
        DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) k
            (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
              (I := I) α f) y =
          (fderiv ℝ
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
              (I := I) (M := M) α f)
            ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y))
              ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E)
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)) := by
      unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
      rw [h_fderiv_eq, h_fderiv_comp]
      rfl
    rw [h_partial_eq]
    have h_op_bound :
        ‖(fderiv ℝ
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
              (I := I) (M := M) α f)
            ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y))
            ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E)
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k))‖ ≤
          ‖fderiv ℝ
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
              (I := I) (M := M) α f)
            ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y)‖ *
          ‖(toEuclidean (E := E) : E ≃L[ℝ] EuclN_E)
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)‖ :=
      (fderiv ℝ
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
          (I := I) (M := M) α f)
        ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y)).le_opNorm _
    have h_lhs_norm : ‖(fderiv ℝ
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
          (I := I) (M := M) α f)
        ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y))
        ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E)
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k))‖ =
        |((fderiv ℝ
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
            (I := I) (M := M) α f)
          ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y))
          ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E)
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)))| :=
      Real.norm_eq_abs _
    rw [h_lhs_norm] at h_op_bound
    have h_sq_abs :
        ((fderiv ℝ
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
            (I := I) (M := M) α f)
          ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y))
            ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E)
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)))^2 =
        |((fderiv ℝ
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
              (I := I) (M := M) α f)
            ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y))
            ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E)
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)))|^2 :=
      (sq_abs _).symm
    rw [h_sq_abs]
    have h_op_nn : 0 ≤ ‖fderiv ℝ
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
          (I := I) (M := M) α f)
        ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y)‖ *
        ‖(toEuclidean (E := E) : E ≃L[ℝ] EuclN_E)
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h_abs_nn :
        0 ≤ |((fderiv ℝ
              (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
                (I := I) (M := M) α f)
              ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E) y))
              ((toEuclidean (E := E) : E ≃L[ℝ] EuclN_E)
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)))| :=
      abs_nonneg _
    have h_pow_le := pow_le_pow_left₀ h_abs_nn h_op_bound 2
    refine h_pow_le.trans ?_
    rw [mul_pow]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => h_each k)).trans ?_
  unfold toEuclideanBasisSqSum
  rw [← Finset.mul_sum]
  rw [mul_comm]

omit [IsManifold I ∞ M] in
lemma chartSmoothExt_eq_zero_off_image_tsupport_local
    (α : M) {f : M → ℝ} {y : EuclN_E}
    (hy_off : y ∉ (toEuclidean (E := E)) ''
        ((extChartAt I α) '' (tsupport f))) :
    DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
        (I := I) (M := M) α f y = 0 := by
  classical
  by_cases hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target
  · have hsymm_source : (extChartAt I α).symm
        ((toEuclidean (E := E)).symm y) ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target hy_target
    have hxsupp : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∉ tsupport f := by
      intro hin
      apply hy_off
      refine ⟨(toEuclidean (E := E)).symm y, ?_, ?_⟩
      · refine ⟨(extChartAt I α).symm ((toEuclidean (E := E)).symm y), hin, ?_⟩
        exact (extChartAt I α).right_inv hy_target
      · exact (toEuclidean (E := E)).apply_symm_apply y
    have hf_zero : f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) = 0 :=
      image_eq_zero_of_notMem_tsupport hxsupp
    change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
              f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
            else (0 : ℝ)) = 0
    rw [ite_eq_left hy_target, hf_zero]
  · change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
              f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
            else (0 : ℝ)) = 0
    rw [ite_eq_right hy_target]

lemma wkpNorm_chartSmoothExt_pou_mul_le_wkpNormChart
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (α : M) {q : ℝ≥0∞} (hq_one : 1 ≤ q) (u : M → ℝ) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 q
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
          (I := I) (M := M) α
          (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) ≤
      wkpNormChart (I := I) (M := M) 1 q u := by
  classical
  have h_ae :
      DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
          (I := I) (M := M) α
          (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) x * u x)
        =ᵐ[volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)]
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u := by
    refine (MeasureTheory.ae_restrict_iff'
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_measurableSet
        (I := I) (M := M) α)).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro y hy
    have hsymm_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_eq_preimage_symm
        (I := I) (M := M)] at hy
      exact hy
    change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
        (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) x * u x)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
      else (0 : ℝ)) =
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y
    rw [ite_eq_left hsymm_target]
    rfl
  have h_eq :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 q
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartSmoothExt
            (I := I) (M := M) α
            (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) x * u x))
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) =
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 q
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
            (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u)
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
      (d := Module.finrank ℝ E) hq_one
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
        (I := I) (M := M) α) h_ae
  rw [h_eq]
  let _ := g
  unfold wkpNormChart
  exact ENNReal.le_tsum (f := fun β : M =>
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) 1 q
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) β u)
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) β)) α

end Equivalence
end Sobolev
end Analysis
end DifferentialGeometry
