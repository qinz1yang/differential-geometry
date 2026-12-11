module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeContinuity.CurvatureJetPolynomialContinuity
public import DifferentialGeometry.Geometry.Metric.Variation.TerminalTimeDerivative
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.MonoidAlgebra.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Evolution.Curvature

open _root_.Bundle _root_.Manifold Filter DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

def mixedCurvatureTensor
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : Analysis.TimeInterval.RealTimeInterval) (p q : ℕ) (t : ℝ) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (4 + p) I x :=
  DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin S.metric D.carrier
    (fun s => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S s p x) q t

def mixedCurvatureNorm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : Analysis.TimeInterval.RealTimeInterval) (p q : ℕ) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt (normSq0S (I := I) (S.metric t) x (4 + p) (mixedCurvatureTensor S D p q t x))

omit [SigmaCompactSpace M] in
@[simp] theorem mixedCurvatureTensor_zero {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (p : ℕ) (t : ℝ) (x : M) :
    mixedCurvatureTensor S D p 0 t x = DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t p x := rfl

theorem mixedCurvature_polynomial_terminal_of_regular
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (p : ℕ) {a b : ℝ} (hab : a < b) (hcarrier : D.carrier = Set.Iic b)
    (hreg : Set.Ioo a b ⊆ D.regular)
    {n : ℕ} (P : (q : ℕ) → (Fin (4 + p) → Fin n) →
      MvPolynomial (CurvatureJetPolynomialVariable n (p + 2 * q)) ℝ)
    (x : M) (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hP : ∀ q, ∀ t ∈ Set.Ioo a b,
      DifferentiableAt ℝ (fun s => mixedCurvatureTensor S D p q s x) t ∧
      ∀ slots, DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis (mixedCurvatureTensor S D p q t x) slots =
        MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * q) t basis) (P q slots)) :
    ∀ q, DifferentiableWithinAt ℝ (fun s => mixedCurvatureTensor S D p q s x) (Set.Iic b) b ∧
      ∀ slots, DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis (mixedCurvatureTensor S D p q b x) slots =
        MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * q) b basis) (P q slots) := by
  let A : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (4 + p) I x := fun q t => mixedCurvatureTensor S D p q t x
  let B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (4 + p) I x := fun q t =>
    tensorOfPolynomialComponents basis (P q) (curvatureJetPolynomialValues S (p + 2 * q) t basis)
  have hslab : Set.Icc a b ⊆ D.carrier := by
    rw [hcarrier]
    exact fun _ ht => ht.2
  have hB (q : ℕ) : ContinuousWithinAt (B q) (Set.Iio b) b :=
    Compactness.Metric.TimeContinuity.solution_curvatureJetPolynomialTensor_continuousWithinAt_terminal S hS hab hslab hreg
      (p + 2 * q) basis (P q)
  have heq (q : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo a b) : B q t = A q t :=
    tensorOfPolynomialComponents_eq_of_components basis (P q)
      (curvatureJetPolynomialValues S (p + 2 * q) t basis) (A q t) (hP q t ht).2
  have hA0 : ContinuousWithinAt (A 0) (Set.Iio b) b := by
    simpa only [A, mixedCurvatureTensor_zero] using
      (solution_nablaKRm04_continuousWithinAt_terminal S hS hab hslab hreg p x)
  have hzeroB : B 0 b = A 0 b :=
    tendsto_nhds_unique (hB 0)
      (hA0.tendsto.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hab)
        fun t ht => heq 0 t ht).symm)
  have hzero (t : ℝ) (ht : t ∈ Set.Ioc a b) : B 0 t = DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t p x := by
    rcases lt_or_eq_of_le ht.2 with htb | rfl
    · simpa only [A, mixedCurvatureTensor_zero] using heq 0 t ⟨ht.1, htb⟩
    · simpa only [A, mixedCurvatureTensor_zero] using hzeroB
  have hcor (q : ℕ) : ContinuousWithinAt
      (fun t => covariantEndomorphismAction0S (B q t) (ricciSharp (S.metric t) x))
      (Set.Iio b) b :=
    Compactness.Metric.TimeContinuity.solution_metricTimeCorrection_continuousWithinAt_terminal S hS hab hslab basis (hB q)
  have hderiv (q : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      HasDerivAt (B q)
        (B (q + 1) t - covariantEndomorphismAction0S (B q t) (ricciSharp (S.metric t) x)) t := by
    have hdA : HasDerivAt (A q) (deriv (A q) t) t := (hP q t ht).1.hasDerivAt
    have hcar : D.carrier ∈ 𝓝 t := by
      rw [hcarrier]
      exact Iic_mem_nhds ht.2
    have hnext : A (q + 1) t = deriv (A q) t +
        covariantEndomorphismAction0S (A q t) (ricciSharp (S.metric t) x) := by
      change derivWithin (A q) D.carrier t +
        covariantEndomorphismAction0S (A q t) (ricciSharp (S.metric t) x) = _
      exact congrArg (fun T : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (4 + p) I x =>
        T + covariantEndomorphismAction0S (A q t) (ricciSharp (S.metric t) x))
        (derivWithin_of_mem_nhds hcar)
    have hval : deriv (A q) t = B (q + 1) t -
        covariantEndomorphismAction0S (B q t) (ricciSharp (S.metric t) x) := by
      rw [heq (q + 1) t ht, heq q t ht, hnext]
      exact (add_sub_cancel_right _ _).symm
    have hdB := hdA.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => heq q s hs)
    rwa [hval] at hdB
  have htower := DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin_eq_of_terminal_tower S.metric
    (fun t => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t p x) B hab hzero hB hcor hderiv
  intro q
  obtain ⟨hvalue, hdiff⟩ := htower q b ⟨hab, le_rfl⟩
  have hvalue' : mixedCurvatureTensor S D p q b x = B q b := by
    simpa only [mixedCurvatureTensor, hcarrier] using hvalue
  refine ⟨?_, fun slots => ?_⟩
  · simpa only [mixedCurvatureTensor, hcarrier] using hdiff
  · calc
      DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis (mixedCurvatureTensor S D p q b x) slots =
          DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis (B q b) slots :=
        congrArg (fun T => DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis T slots) hvalue'
      _ = _ := component0S_tensorOfPolynomialComponents basis (P q)
        (curvatureJetPolynomialValues S (p + 2 * q) b basis) slots

theorem mixedCurvature_polynomial_terminal_of_regular_Icc
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (p : ℕ) {c a b : ℝ} (hca : c ≤ a) (hab : a < b) (hcarrier : D.carrier = Set.Icc c b)
    (hreg : Set.Ioo a b ⊆ D.regular)
    {n : ℕ} (P : (q : ℕ) → (Fin (4 + p) → Fin n) →
      MvPolynomial (CurvatureJetPolynomialVariable n (p + 2 * q)) ℝ)
    (x : M) (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hP : ∀ q, ∀ t ∈ Set.Ioo a b,
      DifferentiableAt ℝ (fun s => mixedCurvatureTensor S D p q s x) t ∧
      ∀ slots, DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis (mixedCurvatureTensor S D p q t x) slots =
        MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * q) t basis) (P q slots)) :
    ∀ q, DifferentiableWithinAt ℝ (fun s => mixedCurvatureTensor S D p q s x) (Set.Icc c b) b ∧
      ∀ slots, DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis (mixedCurvatureTensor S D p q b x) slots =
        MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * q) b basis) (P q slots) := by
  let A : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (4 + p) I x := fun q t => mixedCurvatureTensor S D p q t x
  let B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (4 + p) I x := fun q t =>
    tensorOfPolynomialComponents basis (P q) (curvatureJetPolynomialValues S (p + 2 * q) t basis)
  have hslab : Set.Icc a b ⊆ D.carrier := by
    rw [hcarrier]
    exact fun _ ht => ⟨hca.trans ht.1, ht.2⟩
  have hB (q : ℕ) : ContinuousWithinAt (B q) (Set.Iio b) b :=
    Compactness.Metric.TimeContinuity.solution_curvatureJetPolynomialTensor_continuousWithinAt_terminal S hS hab hslab hreg
      (p + 2 * q) basis (P q)
  have heq (q : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo a b) : B q t = A q t :=
    tensorOfPolynomialComponents_eq_of_components basis (P q)
      (curvatureJetPolynomialValues S (p + 2 * q) t basis) (A q t) (hP q t ht).2
  have hA0 : ContinuousWithinAt (A 0) (Set.Iio b) b := by
    simpa only [A, mixedCurvatureTensor_zero] using
      (solution_nablaKRm04_continuousWithinAt_terminal S hS hab hslab hreg p x)
  have hzeroB : B 0 b = A 0 b :=
    tendsto_nhds_unique (hB 0)
      (hA0.tendsto.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hab)
        fun t ht => heq 0 t ht).symm)
  have hzero (t : ℝ) (ht : t ∈ Set.Ioc a b) : B 0 t = DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t p x := by
    rcases lt_or_eq_of_le ht.2 with htb | rfl
    · simpa only [A, mixedCurvatureTensor_zero] using heq 0 t ⟨ht.1, htb⟩
    · simpa only [A, mixedCurvatureTensor_zero] using hzeroB
  have hcor (q : ℕ) : ContinuousWithinAt
      (fun t => covariantEndomorphismAction0S (B q t) (ricciSharp (S.metric t) x))
      (Set.Iio b) b :=
    Compactness.Metric.TimeContinuity.solution_metricTimeCorrection_continuousWithinAt_terminal S hS hab hslab basis (hB q)
  have hderiv (q : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      HasDerivAt (B q)
        (B (q + 1) t - covariantEndomorphismAction0S (B q t) (ricciSharp (S.metric t) x)) t := by
    have hdA : HasDerivAt (A q) (deriv (A q) t) t := (hP q t ht).1.hasDerivAt
    have hcar : D.carrier ∈ 𝓝 t := by
      rw [hcarrier]
      exact Icc_mem_nhds (hca.trans_lt ht.1) ht.2
    have hnext : A (q + 1) t = deriv (A q) t +
        covariantEndomorphismAction0S (A q t) (ricciSharp (S.metric t) x) := by
      change derivWithin (A q) D.carrier t +
        covariantEndomorphismAction0S (A q t) (ricciSharp (S.metric t) x) = _
      exact congrArg (fun T : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (4 + p) I x =>
        T + covariantEndomorphismAction0S (A q t) (ricciSharp (S.metric t) x))
        (derivWithin_of_mem_nhds hcar)
    have hval : deriv (A q) t = B (q + 1) t -
        covariantEndomorphismAction0S (B q t) (ricciSharp (S.metric t) x) := by
      rw [heq (q + 1) t ht, heq q t ht, hnext]
      exact (add_sub_cancel_right _ _).symm
    have hdB := hdA.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => heq q s hs)
    rwa [hval] at hdB
  have htower := DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin_eq_of_terminal_tower_Icc S.metric
    (fun t => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t p x) B hca hab hzero hB hcor hderiv
  intro q
  obtain ⟨hvalue, hdiff⟩ := htower q b ⟨hab, le_rfl⟩
  have hvalue' : mixedCurvatureTensor S D p q b x = B q b := by
    simpa only [mixedCurvatureTensor, hcarrier] using hvalue
  refine ⟨?_, fun slots => ?_⟩
  · simpa only [mixedCurvatureTensor, hcarrier] using hdiff
  · calc
      DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis (mixedCurvatureTensor S D p q b x) slots =
          DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis (B q b) slots :=
        congrArg (fun T => DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis T slots) hvalue'
      _ = _ := component0S_tensorOfPolynomialComponents basis (P q)
        (curvatureJetPolynomialValues S (p + 2 * q) b basis) slots

end DifferentialGeometry.RicciFlow.Evolution.Curvature

end
