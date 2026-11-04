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
import all Mathlib.Data.FunLike.Basic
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

@[expose] public section

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem app_jet_sq_split
    (g : SmoothRiemannianMetric I M) (b c j : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g 0 b)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (j + 1)) (B D : ℕ → ℝ)
    (hΦ : ∀ i ∈ S, ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
          ((iteratedCovGrad (I := I) g b c i Φ).toSection x) ≤ B i)
    (hW : ∀ i ∈ Finset.range (j + 1) \ S, ∀ x : M,
      ∑ l ∈ Finset.range (j + 1 - i),
          riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
            ((iteratedCovGrad (I := I) g 0 b l W).toSection x) ≤ D i) :
    ‖iteratedCovGrad (I := I) g 0 c j
        (operatorFieldApply (I := I) (M := M) g b c Φ W)‖ ^ 2 ≤
      diagonalGridGrowthFactor (E := E) j *
        (∑ i ∈ S, B i * ∑ l ∈ Finset.range (j + 1 - i),
            ‖iteratedCovGrad (I := I) g 0 b l W‖ ^ 2 +
          ∑ i ∈ Finset.range (j + 1) \ S, D i *
            ‖iteratedCovGrad (I := I) g b c i Φ‖ ^ 2) := by
  classical
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  have hWint : ∀ l : ℕ, MeasureTheory.Integrable (fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
        ((iteratedCovGrad (I := I) g 0 b l W).toSection x)) μ := fun l =>
    integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g 0 (b + l)
      (iteratedCovGrad (I := I) g 0 b l W)
  have hCint : ∀ i : ℕ, MeasureTheory.Integrable (fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
        ((iteratedCovGrad (I := I) g b c i Φ).toSection x)) μ := fun i =>
    integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g b (c + i)
      (iteratedCovGrad (I := I) g b c i Φ)
  set F : M → ℝ := fun x => diagonalGridGrowthFactor (E := E) j *
    (∑ i ∈ S, B i * ∑ l ∈ Finset.range (j + 1 - i),
        riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
          ((iteratedCovGrad (I := I) g 0 b l W).toSection x) +
      ∑ i ∈ Finset.range (j + 1) \ S, D i *
        riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
          ((iteratedCovGrad (I := I) g b c i Φ).toSection x)) with hF_def
  have hF_int : MeasureTheory.Integrable F μ := by
    rw [hF_def]
    exact ((MeasureTheory.integrable_finsetSum S (fun i _ =>
        (MeasureTheory.integrable_finsetSum (Finset.range (j + 1 - i))
          (fun l _ => hWint l)).const_mul (B i))).add
      (MeasureTheory.integrable_finsetSum (Finset.range (j + 1) \ S)
        (fun i _ => (hCint i).const_mul (D i)))).const_mul _
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 (c + j) x
          ((iteratedCovGrad (I := I) g 0 c j
            (operatorFieldApply (I := I) (M := M) g b c Φ W)).toSection x) ≤ F x := by
    intro x
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_comp_diagonalProductGrid_le
        (I := I) (M := M) g b c Φ W j x) ?_
    rw [hF_def]
    refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) j)
    rw [← Finset.sum_sdiff hS]
    have hdiff : (∑ i ∈ Finset.range (j + 1) \ S,
        riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
            ((iteratedCovGrad (I := I) g b c i Φ).toSection x) *
          ∑ l ∈ Finset.range (j + 1 - i),
            riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
              ((iteratedCovGrad (I := I) g 0 b l W).toSection x)) ≤
        ∑ i ∈ Finset.range (j + 1) \ S, D i *
          riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
            ((iteratedCovGrad (I := I) g b c i Φ).toSection x) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      rw [mul_comm (D i)]
      exact mul_le_mul_of_nonneg_left (hW i hi x)
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g b (c + i) x _)
    have hin : (∑ i ∈ S,
        riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
            ((iteratedCovGrad (I := I) g b c i Φ).toSection x) *
          ∑ l ∈ Finset.range (j + 1 - i),
            riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
              ((iteratedCovGrad (I := I) g 0 b l W).toSection x)) ≤
        ∑ i ∈ S, B i * ∑ l ∈ Finset.range (j + 1 - i),
          riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
            ((iteratedCovGrad (I := I) g 0 b l W).toSection x) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      exact mul_le_mul_of_nonneg_right (hΦ i hi x)
        (Finset.sum_nonneg (fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (b + l) x _))
    linarith only [hdiff, hin]
  have hnorm := normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g 0 (c + j)
    (iteratedCovGrad (I := I) g 0 c j
      (operatorFieldApply (I := I) (M := M) g b c Φ W)) F hF_int hpt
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
        tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
          (I := I) (M := M) g 0 (b + l)])
  · rw [MeasureTheory.integral_finsetSum (Finset.range (j + 1) \ S)
      (fun i _ => (hCint i).const_mul (D i))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [MeasureTheory.integral_const_mul]
    apply congrArg (fun z : ℝ => D i * z)
    rw [SmoothCcTensor.norm_def,
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g b (c + i)]

theorem app_jet_of_bdd
    (g : SmoothRiemannianMetric I M) (b c : ℕ) {α : Type*}
    (Φ : α → SmoothCcTensor g b c) (K : Set α) (B : ℕ → ℝ)
    (hB_nn : ∀ i, 0 ≤ B i)
    (hB : ∀ i t, t ∈ K → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
        ((iteratedCovGrad (I := I) g b c i (Φ t)).toSection x) ≤ B i) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ t, t ∈ K → ∀ (W : SmoothCcTensor g 0 b) (j : ℕ),
        ‖iteratedCovGrad (I := I) g 0 c j
            (operatorFieldApply (I := I) (M := M) g b c (Φ t) W)‖ ≤
          C j * ∑ l ∈ Finset.range (j + 1),
            ‖iteratedCovGrad (I := I) g 0 b l W‖ := by
  exact exists_forall_iteratedCovGrad_operatorFieldApply_le_of_fiberNormSq_bounds
    (I := I) (M := M) g b c Φ K B hB_nn hB

theorem param_app_jet
    (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : ℝ → SmoothCcTensor g b c) {S K : Set ℝ}
    (hK : IsCompact K) (hKS : K ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel b c ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel b c ℝ E)
        (E := fun z : M => TensorRSSpace b c I z) p.1
        ((Φ p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S)) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ t, t ∈ K → ∀ (W : SmoothCcTensor g 0 b) (j : ℕ),
        ‖iteratedCovGrad (I := I) g 0 c j
            (operatorFieldApply (I := I) (M := M) g b c (Φ t) W)‖ ≤
          C j * ∑ l ∈ Finset.range (j + 1),
            ‖iteratedCovGrad (I := I) g 0 b l W‖ := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_forall_iteratedCovGrad_operatorFieldApply_le
      (I := I) (M := M) g b c Φ hK hKS hjoint
  exact ⟨C, hC, hbound⟩

end Sobolev
end Analysis
end DifferentialGeometry

end
