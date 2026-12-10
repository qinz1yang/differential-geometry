module

public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Recast
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantSumCross
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.MeasureTheory.Measure.CompleteLattice
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def metricJetComparisonConstant (n m : ℕ) (Λ P : ℝ) : ℝ :=
  Real.sqrt ((m : ℝ) * Real.sqrt (Λ ^ n)) * P

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem metric_iteratedCovGrad_norm_le_sum
    (g g₀ : SmoothRiemannianMetric I M) {Λ P : ℝ}
    (hEq : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) Set.univ g g₀ Λ)
    (hP : 0 ≤ P) (m J : ℕ) (r s : ℕ)
    (hpt : ∀ (T : SmoothCcTensor g₀ r s) {j : ℕ}, j ≤ J → ∀ x : M,
      Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j (T.recast (g' := g))).toSection x)) ≤
        P * ∑ k ∈ Finset.range m,
          Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ r (s + k) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ r s k T).toSection x))) :
    ∀ (T : SmoothCcTensor g₀ r s) {j : ℕ}, j ≤ J →
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j (T.recast (g' := g))‖ ≤
        metricJetComparisonConstant (Module.finrank ℝ E) m Λ P *
          ∑ k ∈ Finset.range m, ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ r s k T‖ := by
  classical
  intro T j hj
  set P' : ℝ := P with hPdef
  set c : ℝ := Real.sqrt (Λ ^ Module.finrank ℝ E) with hcdef
  have hcnn : 0 ≤ c := by rw [hcdef]; exact Real.sqrt_nonneg _
  set μB := riemannianVolumeMeasure (I := I) (M := M) g with hμB
  set μ0 := riemannianVolumeMeasure (I := I) (M := M) g₀ with hμ0
  set A : SmoothCcTensor g r (s + j) :=
    DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j (T.recast (g' := g)) with hA
  set b : ℕ → ℝ := fun k => ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ r s k T‖ with hb
  have hbnn : ∀ k, 0 ≤ b k := fun k => norm_nonneg _
  set R : ℕ → M → ℝ := fun k x =>
    riemannianFiberNormSq (I := I) (M := M) g₀ r (s + k) x
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ r s k T).toSection x) with hR
  have hRnn : ∀ k x, 0 ≤ R k x := fun k x =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ r (s + k) x _
  set F : M → ℝ := fun x => (m : ℝ) * P' ^ 2 * ∑ k ∈ Finset.range m, R k x with hF
  have hFnn : ∀ x, 0 ≤ F x := by
    intro x
    have hsum : (0 : ℝ) ≤ ∑ k ∈ Finset.range m, R k x :=
      Finset.sum_nonneg (fun k _ => hRnn k x)
    have h2 : (0 : ℝ) ≤ (m : ℝ) * P' ^ 2 := by positivity
    exact mul_nonneg h2 hsum
  have hpt' : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r (s + j) x (A.toSection x) ≤ F x := by
    intro x
    have h := hpt T hj x
    have hLnn : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
        (A.toSection x) := riemannianFiberNormSq_nonneg (I := I) (M := M) g r (s + j) x _
    have hcs : (∑ k ∈ Finset.range m, Real.sqrt (R k x)) ^ 2 ≤
        (m : ℝ) * ∑ k ∈ Finset.range m, R k x := by
      have hch := sq_sum_le_card_mul_sum_sq (s := Finset.range m)
        (f := fun k => Real.sqrt (R k x))
      rw [Finset.card_range] at hch
      have hsq : ∑ k ∈ Finset.range m, Real.sqrt (R k x) ^ 2 =
          ∑ k ∈ Finset.range m, R k x :=
        Finset.sum_congr rfl (fun k _ => Real.sq_sqrt (hRnn k x))
      rw [hsq] at hch
      exact_mod_cast hch
    have hsq2 : riemannianFiberNormSq (I := I) (M := M) g r (s + j) x (A.toSection x) ≤
        (P' * ∑ k ∈ Finset.range m, Real.sqrt (R k x)) ^ 2 := by
      have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt hLnn] at hp
    have hstep : (P' * ∑ k ∈ Finset.range m, Real.sqrt (R k x)) ^ 2 ≤ F x := by
      have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg P')
      calc (P' * ∑ k ∈ Finset.range m, Real.sqrt (R k x)) ^ 2
          = P' ^ 2 * (∑ k ∈ Finset.range m, Real.sqrt (R k x)) ^ 2 := by ring
        _ ≤ P' ^ 2 * ((m : ℝ) * ∑ k ∈ Finset.range m, R k x) := hmul
        _ = F x := by rw [hF]; ring
    exact le_trans hsq2 hstep
  have hIntA : Integrable
      (fun x => riemannianFiberNormSq (I := I) (M := M) g r (s + j) x (A.toSection x)) μB :=
    Analysis.Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g r (s + j) A
  have hIntR : ∀ k, Integrable (R k) μ0 := fun k =>
    Analysis.Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ r (s + k) _
  have hIntF0 : Integrable F μ0 := by
    rw [hF]
    exact (integrable_finsetSum (Finset.range m) (fun k _ => hIntR k)).const_mul
      ((m : ℝ) * P' ^ 2)
  have hmeasle : μB ≤ ENNReal.ofReal c • μ0 :=
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.volumeMeasure_cross_le (I := I) g g₀ hEq).2
  have hIntFs : Integrable F (ENNReal.ofReal c • μ0) :=
    hIntF0.smul_measure ENNReal.ofReal_ne_top
  have hIntFB : Integrable F μB := hIntFs.mono_measure hmeasle
  have hnormA : ‖A‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
        (A.toSection x) ∂μB := by
    rw [SmoothCcTensor.norm_def (I := I) (M := M) A, hμB]
    exact Analysis.Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g r (s + j) A
  have hnormB : ∀ k, b k ^ 2 = ∫ x, R k x ∂μ0 := by
    intro k
    rw [hb, hR, hμ0]
    simp only
    rw [SmoothCcTensor.norm_def (I := I) (M := M)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ r s k T)]
    exact Analysis.Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ r (s + k) (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ r s k T)
  have hIF0 : ∫ x, F x ∂μ0 =
      (m : ℝ) * P' ^ 2 * ∑ k ∈ Finset.range m, b k ^ 2 := by
    rw [hF, MeasureTheory.integral_const_mul]
    congr 1
    rw [MeasureTheory.integral_finsetSum (Finset.range m) (fun k _ => hIntR k)]
    exact (Finset.sum_congr rfl (fun k _ => hnormB k)).symm
  have hchain : ‖A‖ ^ 2 ≤
      c * ((m : ℝ) * P' ^ 2 * ∑ k ∈ Finset.range m, b k ^ 2) := by
    rw [hnormA]
    calc
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
          (A.toSection x) ∂μB
          ≤ ∫ x, F x ∂μB := MeasureTheory.integral_mono hIntA hIntFB hpt'
      _ ≤ ∫ x, F x ∂(ENNReal.ofReal c • μ0) :=
        MeasureTheory.integral_mono_measure hmeasle
          (Filter.Eventually.of_forall hFnn) hIntFs
      _ = c * ∫ x, F x ∂μ0 := by
        rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hcnn,
          smul_eq_mul]
      _ = c * ((m : ℝ) * P' ^ 2 * ∑ k ∈ Finset.range m, b k ^ 2) := by rw [hIF0]
  have hsumsq : ∑ k ∈ Finset.range m, b k ^ 2 ≤
      (∑ k ∈ Finset.range m, b k) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => hbnn k)
  have hSnn : (0 : ℝ) ≤ ∑ k ∈ Finset.range m, b k :=
    Finset.sum_nonneg (fun k _ => hbnn k)
  have hfinal : ‖A‖ ^ 2 ≤
      (metricJetComparisonConstant (Module.finrank ℝ E) m Λ P *
        ∑ k ∈ Finset.range m, b k) ^ 2 := by
    have hexp :
        (metricJetComparisonConstant (Module.finrank ℝ E) m Λ P *
          ∑ k ∈ Finset.range m, b k) ^ 2 =
            (m : ℝ) * c * P ^ 2 * (∑ k ∈ Finset.range m, b k) ^ 2 := by
      rw [metricJetComparisonConstant, ← hPdef, ← hcdef, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) * c)]
    rw [hexp]
    have hstep : c * ((m : ℝ) * P' ^ 2 * ∑ k ∈ Finset.range m, b k ^ 2) ≤
        (m : ℝ) * c * P' ^ 2 * (∑ k ∈ Finset.range m, b k) ^ 2 := by
      have hcoef : (0 : ℝ) ≤ (m : ℝ) * P' ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsumsq hcoef]
    exact le_trans hchain hstep
  have hKnn : (0 : ℝ) ≤
      metricJetComparisonConstant (Module.finrank ℝ E) m Λ P *
        ∑ k ∈ Finset.range m, b k :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hP) hSnn
  have hsqrt := Real.sqrt_le_sqrt hfinal
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hKnn] at hsqrt

end DifferentialGeometry
