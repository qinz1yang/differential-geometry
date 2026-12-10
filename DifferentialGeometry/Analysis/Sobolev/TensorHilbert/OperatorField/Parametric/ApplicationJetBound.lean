module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.Finset.SDiff
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Interval.Finset.Nat
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.ParametricJetBound

public section


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
theorem app_jet_sq_split
    (g : SmoothRiemannianMetric I M) (b c j : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g 0 b)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (j + 1)) (B D : ℕ → ℝ)
    (hΦ : ∀ i ∈ S, ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ).toSection x) ≤ B i)
    (hW : ∀ i ∈ Finset.range (j + 1) \ S, ∀ x : M,
      ∑ l ∈ Finset.range (j + 1 - i),
          riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W).toSection x) ≤ D i) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 c j
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c Φ W)‖ ^ 2 ≤
      diagonalGridGrowthFactor (E := E) j *
        (∑ i ∈ S, B i * ∑ l ∈ Finset.range (j + 1 - i),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W‖ ^ 2 +
          ∑ i ∈ Finset.range (j + 1) \ S, D i *
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ‖ ^ 2) := by
  classical
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  have hWint : ∀ l : ℕ, MeasureTheory.Integrable (fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W).toSection x)) μ := fun l =>
    Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g 0 (b + l)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W)
  have hCint : ∀ i : ℕ, MeasureTheory.Integrable (fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ).toSection x)) μ := fun i =>
    Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g b (c + i)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ)
  set F : M → ℝ := fun x => diagonalGridGrowthFactor (E := E) j *
    (∑ i ∈ S, B i * ∑ l ∈ Finset.range (j + 1 - i),
        riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W).toSection x) +
      ∑ i ∈ Finset.range (j + 1) \ S, D i *
        riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ).toSection x)) with hF_def
  have hF_int : MeasureTheory.Integrable F μ := by
    rw [hF_def]
    exact ((MeasureTheory.integrable_finsetSum S (fun i _ =>
        (MeasureTheory.integrable_finsetSum (Finset.range (j + 1 - i))
          (fun l _ => hWint l)).const_mul (B i))).add
      (MeasureTheory.integrable_finsetSum (Finset.range (j + 1) \ S)
        (fun i _ => (hCint i).const_mul (D i)))).const_mul _
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 (c + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 c j
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c Φ W)).toSection x) ≤ F x := by
    intro x
    refine le_trans
      (DifferentialGeometry.Analysis.Spectral.operatorFieldApplication_iteratedCovGrad_diagonalProductGrid_le
        (I := I) (M := M) g b c Φ W j x) ?_
    rw [hF_def]
    refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) j)
    rw [← Finset.sum_sdiff hS]
    have hdiff : (∑ i ∈ Finset.range (j + 1) \ S,
        riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ).toSection x) *
          ∑ l ∈ Finset.range (j + 1 - i),
            riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W).toSection x)) ≤
        ∑ i ∈ Finset.range (j + 1) \ S, D i *
          riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ).toSection x) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      rw [mul_comm (D i)]
      exact mul_le_mul_of_nonneg_left (hW i hi x)
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g b (c + i) x _)
    have hin : (∑ i ∈ S,
        riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ).toSection x) *
          ∑ l ∈ Finset.range (j + 1 - i),
            riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W).toSection x)) ≤
        ∑ i ∈ S, B i * ∑ l ∈ Finset.range (j + 1 - i),
          riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W).toSection x) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      exact mul_le_mul_of_nonneg_right (hΦ i hi x)
        (Finset.sum_nonneg (fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (b + l) x _))
    linarith only [hdiff, hin]
  have hnorm := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g 0 (c + j)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 c j
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c Φ W)) F hF_int hpt
  refine le_trans hnorm (le_of_eq ?_)
  rw [hF_def, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add
      (MeasureTheory.integrable_finsetSum S (fun i _ =>
        (MeasureTheory.integrable_finsetSum (Finset.range (j + 1 - i))
          (fun l _ => hWint l)).const_mul (B i)))
      (MeasureTheory.integrable_finsetSum (Finset.range (j + 1) \ S)
        (fun i _ => (hCint i).const_mul (D i)))]
  apply congrArg (fun z : ℝ => diagonalGridGrowthFactor (E := E) j * z)
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [MeasureTheory.integral_finsetSum S (fun i _ =>
      (MeasureTheory.integrable_finsetSum (Finset.range (j + 1 - i))
        (fun l _ => hWint l)).const_mul (B i))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum (Finset.range (j + 1 - i))
        (fun l _ => hWint l)]
    apply congrArg (fun z : ℝ => B i * z)
    exact Finset.sum_congr rfl (fun l _ => by
      rw [SmoothCcTensor.norm_def,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
          (I := I) (M := M) g 0 (b + l)])
  · rw [MeasureTheory.integral_finsetSum (Finset.range (j + 1) \ S)
      (fun i _ => (hCint i).const_mul (D i))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [MeasureTheory.integral_const_mul]
    apply congrArg (fun z : ℝ => D i * z)
    rw [SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g b (c + i)]

end Sobolev
end Analysis
end DifferentialGeometry

end
