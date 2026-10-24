import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Cases
import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Family.Basic
import DifferentialGeometry.Geometry.Bundle.ContinuousLinearMapSection.Basic
import DifferentialGeometry.Geometry.Connection.ChartFrame.ChartMetric
import DifferentialGeometry.Geometry.Connection.ChartFrame.ChartSection
import DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Local
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Connection.Realization.TensorNabla
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Basic
import DifferentialGeometry.Geometry.Curvature.Riemann.Ricci
import DifferentialGeometry.Geometry.Metric.Comparison.BallMonotonicity
import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.Riemannian
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Bundle.InnerProduct
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Bundle.SectionRegularity
import DifferentialGeometry.Geometry.Operator.Hessian.TraceFormula
import DifferentialGeometry.Analysis.Multilinear.Curry.Basic
import DifferentialGeometry.Analysis.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Geometry.TensorField.Product.Basis

noncomputable section

open scoped Manifold ContDiff Topology
open Bundle CovariantDerivative
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

noncomputable def tensor0SChartESectionRepr (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) : Tensor0SModel s ℝ E :=
  (trivializationAt (Tensor0SModel s ℝ E)
      (fun y : M => Tensor0SSpace s I y) α).continuousLinearMapAt ℝ b (T b)

omit [CompleteSpace E] [T2Space M] in
@[simp] lemma tensor0SChartE_section_repr_apply (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) :
    tensor0SChartESectionRepr (I := I) s α T b =
      (trivializationAt (Tensor0SModel s ℝ E)
          (fun y : M => Tensor0SSpace s I y) α).continuousLinearMapAt ℝ b (T b) :=
  rfl

omit [CompleteSpace E] [T2Space M] in
lemma tensor0SChartE_section_repr_add (s : ℕ) (α : M)
    (T₁ T₂ : Π b : M, Tensor0SSpace s I b) :
    tensor0SChartESectionRepr (I := I) s α (T₁ + T₂) =
      tensor0SChartESectionRepr (I := I) s α T₁ +
        tensor0SChartESectionRepr (I := I) s α T₂ := by
  funext b
  unfold tensor0SChartESectionRepr
  change (trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).continuousLinearMapAt ℝ b
        ((T₁ + T₂) b) = _
  change (trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).continuousLinearMapAt ℝ b
        (T₁ b + T₂ b) = _
  exact map_add _ (T₁ b) (T₂ b)

omit [CompleteSpace E] [T2Space M] in
lemma tensor0SChartE_section_repr_smul (s : ℕ) (α : M) (c : ℝ)
    (T : Π b : M, Tensor0SSpace s I b) :
    tensor0SChartESectionRepr (I := I) s α (c • T) =
      c • tensor0SChartESectionRepr (I := I) s α T := by
  funext b
  unfold tensor0SChartESectionRepr
  change (trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).continuousLinearMapAt ℝ b
        ((c • T) b) = _
  change (trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).continuousLinearMapAt ℝ b
        (c • T b) = _
  exact map_smul _ c (T b)

noncomputable def tensor0SChartFiberFromModel (s : ℕ) (α : M) (b : M) :
    Tensor0SModel s ℝ E →L[ℝ] Tensor0SSpace s I b :=
  (trivializationAt (Tensor0SModel s ℝ E)
      (fun y : M => Tensor0SSpace s I y) α).symmL ℝ b

noncomputable def tensor0SIntrinsicChartCLM (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) :
    TangentSpace I b →L[ℝ] Tensor0SSpace s I b :=
  (tensor0SChartFiberFromModel (I := I) s α b).comp
    ((fderiv ℝ
        (tensor0SChartESectionRepr (I := I) s α T ∘ (extChartAt I α).symm)
        (extChartAt I α b)).comp
      (trivToE (I := I) α b))

omit [CompleteSpace E] [T2Space M] in
lemma tensor0SIntrinsicChartCLM_apply (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) (v : TangentSpace I b) :
    tensor0SIntrinsicChartCLM (I := I) s α T b v =
      tensor0SChartFiberFromModel (I := I) s α b
        (fderiv ℝ
          (tensor0SChartESectionRepr (I := I) s α T ∘ (extChartAt I α).symm)
          (extChartAt I α b) (trivToE (I := I) α b v)) := by
  classical
  unfold tensor0SIntrinsicChartCLM
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

omit [CompleteSpace E] [T2Space M] in
lemma tensor0SIntrinsicChartCLM_add_section (s : ℕ) (α : M)
    (T₁ T₂ : Π b : M, Tensor0SSpace s I b) (b : M)
    (h₁ : DifferentiableAt ℝ
      (tensor0SChartESectionRepr (I := I) s α T₁ ∘ (extChartAt I α).symm)
      (extChartAt I α b))
    (h₂ : DifferentiableAt ℝ
      (tensor0SChartESectionRepr (I := I) s α T₂ ∘ (extChartAt I α).symm)
      (extChartAt I α b)) :
    tensor0SIntrinsicChartCLM (I := I) s α (T₁ + T₂) b =
      tensor0SIntrinsicChartCLM (I := I) s α T₁ b +
        tensor0SIntrinsicChartCLM (I := I) s α T₂ b := by
  classical
  have hsum_pull :
      (tensor0SChartESectionRepr (I := I) s α (T₁ + T₂) ∘
          (extChartAt I α).symm) =
        (tensor0SChartESectionRepr (I := I) s α T₁ ∘
            (extChartAt I α).symm) +
          (tensor0SChartESectionRepr (I := I) s α T₂ ∘
            (extChartAt I α).symm) := by
    funext y
    exact congrFun (tensor0SChartE_section_repr_add (I := I) s α T₁ T₂)
      ((extChartAt I α).symm y)
  have hfd : fderiv ℝ
        (tensor0SChartESectionRepr (I := I) s α (T₁ + T₂) ∘
          (extChartAt I α).symm) (extChartAt I α b) =
      fderiv ℝ
          (tensor0SChartESectionRepr (I := I) s α T₁ ∘
            (extChartAt I α).symm) (extChartAt I α b) +
        fderiv ℝ
          (tensor0SChartESectionRepr (I := I) s α T₂ ∘
            (extChartAt I α).symm) (extChartAt I α b) := by
    rw [hsum_pull]
    exact fderiv_add h₁ h₂
  unfold tensor0SIntrinsicChartCLM
  rw [hfd]
  ext v
  rw [add_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [add_apply, map_add]

omit [CompleteSpace E] [T2Space M] in
lemma tensor0SIntrinsicChartCLM_smul_section (s : ℕ) (α : M)
    (c : ℝ) (T : Π b : M, Tensor0SSpace s I b) (b : M)
    (hT : DifferentiableAt ℝ
      (tensor0SChartESectionRepr (I := I) s α T ∘ (extChartAt I α).symm)
      (extChartAt I α b)) :
    tensor0SIntrinsicChartCLM (I := I) s α (c • T) b =
      c • tensor0SIntrinsicChartCLM (I := I) s α T b := by
  classical
  have hsmul_pull :
      (tensor0SChartESectionRepr (I := I) s α (c • T) ∘
          (extChartAt I α).symm) =
        c • (tensor0SChartESectionRepr (I := I) s α T ∘
          (extChartAt I α).symm) := by
    funext y
    exact congrFun (tensor0SChartE_section_repr_smul (I := I) s α c T)
      ((extChartAt I α).symm y)
  have hfd : fderiv ℝ
        (tensor0SChartESectionRepr (I := I) s α (c • T) ∘
          (extChartAt I α).symm) (extChartAt I α b) =
      c • fderiv ℝ
          (tensor0SChartESectionRepr (I := I) s α T ∘
            (extChartAt I α).symm) (extChartAt I α b) := by
    rw [hsmul_pull]
    exact fderiv_const_smul hT c
  unfold tensor0SIntrinsicChartCLM
  rw [hfd]
  ext v
  rw [smul_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [smul_apply, map_smul]

variable
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

noncomputable def tensor0SChartChristoffelCorrection (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) :
    TangentSpace I b →L[ℝ] Tensor0SSpace s I b :=
  (Tensor0SNabla.tensor0SCovariantDerivative I M s cov T) b -
    tensor0SIntrinsicChartCLM (I := I) s α T b

omit [CompleteSpace E] in
lemma tensor0SChartChristoffelCorrection_def (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) :
    tensor0SChartChristoffelCorrection (I := I) cov s α T b =
      (Tensor0SNabla.tensor0SCovariantDerivative I M s cov T) b -
        tensor0SIntrinsicChartCLM (I := I) s α T b := rfl

omit [CompleteSpace E] in
theorem tensor0SCovariantDerivative_chart_decomp (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) :
    (Tensor0SNabla.tensor0SCovariantDerivative I M s cov T) b =
      tensor0SIntrinsicChartCLM (I := I) s α T b +
        tensor0SChartChristoffelCorrection (I := I) cov s α T b := by
  classical
  rw [tensor0SChartChristoffelCorrection_def]
  abel

omit [CompleteSpace E] in
theorem tensor0SCovariantDerivative_chart_decomp_apply (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) (v : TangentSpace I b) :
    (Tensor0SNabla.tensor0SCovariantDerivative I M s cov T) b v =
      tensor0SIntrinsicChartCLM (I := I) s α T b v +
        tensor0SChartChristoffelCorrection (I := I) cov s α T b v := by
  classical
  rw [tensor0SCovariantDerivative_chart_decomp (I := I) cov s α T b]
  rw [add_apply]

omit [CompleteSpace E] in
theorem tensor0SCovariantDerivative_chart_decomp_vectorField
    (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b)
    (X : Π b : M, TangentSpace I b) (b : M) :
    (Tensor0SNabla.tensor0SCovariantDerivative I M s cov T) b (X b) =
      tensor0SIntrinsicChartCLM (I := I) s α T b (X b) +
        tensor0SChartChristoffelCorrection (I := I) cov s α T b (X b) :=
  tensor0SCovariantDerivative_chart_decomp_apply (I := I) cov s α T b (X b)

end Connection
end Geometry
end DifferentialGeometry

end
