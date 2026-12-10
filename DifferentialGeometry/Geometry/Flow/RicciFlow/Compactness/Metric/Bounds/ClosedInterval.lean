module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Raising
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedIntervalDerivative
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import DifferentialGeometry.Geometry.Metric.Family.CurvatureBounds

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds

open Set _root_.Bundle
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section FixedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem metric_uniform_equivalent_on_closed_interval_of_solution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b t₀ A : ℝ} (hab : a < b) (hcarrier : Icc a b ⊆ D.carrier)
    (hregular : Ioo a b ⊆ D.regular) (ht₀ : t₀ ∈ Icc a b)
    {K : Set M} (hA : 0 ≤ A)
    (hquad : ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ v : TangentSpace I x,
      |S.ricciAt t x (vec2 v v)| ≤ A * (S.metric t).inner x v v) :
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow K a b (S.metric t₀)
      (fun _ t => S.metric t) (fun t => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor 1 A t t₀) := by
  intro _ t ht
  have hfactor : 1 ≤ DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor 1 A t t₀ := by
    simp only [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor, one_mul]
    exact Real.one_le_exp (by positivity)
  refine ⟨hfactor, fun x hx v => ?_⟩
  have hderiv : ∀ r ∈ Icc a b,
      ∃ d : ℝ,
        HasDerivWithinAt (fun u => (S.metric u).inner x v v) d (Icc a b) r ∧
          |d| ≤ (2 * A) * (S.metric r).inner x v v := by
    intro r hr
    refine ⟨-2 * S.ricciAt r x (vec2 v v), ?_, ?_⟩
    · exact metric_inner_hasDerivWithinAt_on_closed_interval S hS hab hcarrier hregular hr x v v
    · rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      calc
        2 * |S.ricciAt r x (vec2 v v)|
            ≤ 2 * (A * (S.metric r).inner x v v) :=
          mul_le_mul_of_nonneg_left (hquad r hr x hx v) (by norm_num)
        _ = (2 * A) * (S.metric r).inner x v v := by ring
  have hupper := inner_le_exp_mul_inner_of_abs_deriv_le
    (fun u => S.metric u) x v hderiv ht ht₀
  have hlower := inner_le_exp_mul_inner_of_abs_deriv_le
    (fun u => S.metric u) x v hderiv ht₀ ht
  have hfac : (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor 1 A t t₀)⁻¹ =
      Real.exp (-(2 * A * |t - t₀|)) := by
    rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor, one_mul, ← Real.exp_neg]
  constructor
  · rw [hfac]
    have h := hlower
    rw [abs_sub_comm t₀ t] at h
    have hmul := mul_le_mul_of_nonneg_left h
      (Real.exp_pos (-(2 * A * |t - t₀|))).le
    calc
      Real.exp (-(2 * A * |t - t₀|)) * (S.metric t₀).inner x v v
          ≤ Real.exp (-(2 * A * |t - t₀|)) *
              (Real.exp (2 * A * |t - t₀|) *
                (S.metric t).inner x v v) := hmul
      _ = (S.metric t).inner x v v := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · simpa only [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor, one_mul] using hupper

end FixedManifold

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.FlowCurvatureBoundedOnCompactWindows.metric_equiv_on_closed_interval
    (X : Foundations.PointedFlowSeq (I := I)) (hcurv : Foundations.FlowCurvatureBoundedOnCompactWindows X)
    {a b t₀ : ℝ} (hab : a < b) (hcarrier : Icc a b ⊆ X.D.carrier)
    (hregular : Ioo a b ⊆ X.D.regular) (ht₀ : t₀ ∈ Icc a b) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k : ℕ,
      letI : TopologicalSpace (X.term k).M := (X.term k).topology
      letI : ChartedSpace H (X.term k).M := (X.term k).charted
      letI : T2Space (X.term k).M := (X.term k).t2
      letI : IsManifold I ∞ (X.term k).M := (X.term k).smooth
      letI : SigmaCompactSpace (X.term k).M := (X.term k).sigmaCompact
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow univ a b ((X.term k).S.metric t₀)
        (fun _ t => (X.term k).S.metric t) (fun _ => B) := by
  obtain ⟨C, _, hC⟩ := hcurv.bound_on_window a b hcarrier
  let A : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt C
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let B : ℝ := Real.exp (2 * A * (b - a))
  have hB : 1 ≤ B := Real.one_le_exp
    (mul_nonneg (mul_nonneg (by norm_num) hA) (sub_nonneg.mpr hab.le))
  refine ⟨B, hB, fun k => ?_⟩
  let : TopologicalSpace (X.term k).M := (X.term k).topology
  let : ChartedSpace H (X.term k).M := (X.term k).charted
  let : T2Space (X.term k).M := (X.term k).t2
  let : IsManifold I ∞ (X.term k).M := (X.term k).smooth
  let : SigmaCompactSpace (X.term k).M := (X.term k).sigmaCompact
  have hquad := DifferentialGeometry.Geometry.Metric.Family.twoTensorQuadBound_of_solutions (fun _ => (X.term k).S)
    univ a b C (fun _ t ht x _ => hC k t ht x)
  have hEq := metric_uniform_equivalent_on_closed_interval_of_solution
    (X.term k).S (X.term k).isSolution hab hcarrier hregular ht₀ hA
    (fun t ht x hx v => hquad.2 0 t ht x hx v)
  intro i t ht
  apply DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_of_le (hEq i t ht)
  simp only [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor, one_mul]
  apply Real.exp_le_exp.mpr
  have hdist : |t - t₀| ≤ b - a := abs_le.mpr ⟨by linarith [ht.1, ht₀.2],
    by linarith [ht.2, ht₀.1]⟩
  exact mul_le_mul_of_nonneg_left hdist (mul_nonneg (by norm_num) hA)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds

end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_uniform_metric_equivalence_on_closed_interval_of_curvature_bound
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) {a b R : ℝ} (hab : a < b)
    (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hcurv : ∀ t ∈ Icc a b, ∀ x : M,
      normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc a b,
      MetricUniformEquivalentOn (I := I) univ (S.metric a) (S.metric t) C := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let A : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt R
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  let C : ℝ := Real.exp (2 * A * (b - a))
  have hC : 1 ≤ C := Real.one_le_exp
    (mul_nonneg (mul_nonneg (by norm_num) hA) (sub_nonneg.mpr hab.le))
  have hquad := DifferentialGeometry.Geometry.Metric.Family.twoTensorQuadBound_of_solutions (I := I) (fun _ => S) univ a b R
    (fun _ t ht x _ => hcurv t ht x)
  have hEq := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.metric_uniform_equivalent_on_closed_interval_of_solution
    S hS hab hcarrier hregular (left_mem_Icc.mpr hab.le) hA
    (fun t ht x hx v => hquad.2 0 t ht x hx v)
  refine ⟨C, hC, fun t ht => ?_⟩
  apply DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_of_le (hEq 0 t ht)
  simp only [metricEquivalenceFactor, one_mul]
  apply Real.exp_le_exp.mpr
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (mul_nonneg (by norm_num) hA)

end DifferentialGeometry.RicciFlow
