module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Raising
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.UniformEquivalence
public import DifferentialGeometry.Geometry.Metric.Family.CurvatureBounds

public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.FlowCurvatureBoundedOnCompactWindows


open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]



omit [I.Boundaryless] in
theorem metricEquiv_open
    {a b : Real} (h0 : (0 : Real) ∈ Set.Ioo a b)
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = Analysis.TimeInterval.RealTimeInterval.openInterval a b 0 h0)
    (hcurv : FlowCurvatureBoundedOnCompactWindows (I := I) X) (n : Nat) :
    let beta := Analysis.TimeInterval.RealTimeInterval.openWindowLeft a 0 n
    let psi := Analysis.TimeInterval.RealTimeInterval.openWindowRight b 0 n
    ∃ A Bmax : Real, 0 ≤ A ∧ 1 ≤ Bmax ∧
      (∀ t : Real, t ∈ Set.Icc beta psi →
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor 1 A t 0 ≤ Bmax) ∧
      ∀ k : Nat,
        letI : TopologicalSpace (X.term k).M := (X.term k).topology
        letI : ChartedSpace H (X.term k).M := (X.term k).charted
        letI : T2Space (X.term k).M := (X.term k).t2
        letI : IsManifold I ∞ (X.term k).M := (X.term k).smooth
        letI : SigmaCompactSpace (X.term k).M := (X.term k).sigmaCompact
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) Set.univ beta psi
          ((X.term k).S.metric 0)
          (fun _ t => (X.term k).S.metric t)
          (fun t => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor 1 A t 0) := by
  dsimp only
  let beta := Analysis.TimeInterval.RealTimeInterval.openWindowLeft a 0 n
  let psi := Analysis.TimeInterval.RealTimeInterval.openWindowRight b 0 n
  have hzeroWindow : (0 : Real) ∈ Set.Icc beta psi := by
    simpa only [beta, psi, Analysis.TimeInterval.RealTimeInterval.openWindow] using
      Analysis.TimeInterval.RealTimeInterval.initial_mem_window h0 n
  have hbetaPsi : beta ≤ psi := hzeroWindow.1.trans hzeroWindow.2
  have hcarrier : Set.Icc beta psi ⊆ X.D.carrier := by
    intro t ht
    rw [hD]
    exact Analysis.TimeInterval.RealTimeInterval.openWindow_subset h0 n ht
  have hregular : Set.Icc beta psi ⊆ X.D.regular := by
    intro t ht
    rw [hD]
    exact Analysis.TimeInterval.RealTimeInterval.openWindow_subset h0 n ht
  obtain ⟨C, hC, hcurvC⟩ := hcurv.bound_on_window beta psi hcarrier
  let A : Real := (Module.finrank Real E : Real) ^ 2 * Real.sqrt C
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  let timeRadius : Real := |beta| + |psi|
  have hRadius : 0 ≤ timeRadius := by
    dsimp only [timeRadius]
    positivity
  let Bmax : Real := Real.exp (2 * A * timeRadius)
  have hBmax : 1 ≤ Bmax := by
    dsimp only [Bmax]
    exact Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hA) hRadius)
  have habs : ∀ t : Real, t ∈ Set.Icc beta psi → |t| ≤ timeRadius := by
    intro t ht
    have hbeta0 : beta ≤ 0 := hzeroWindow.1
    have hzeroPsi : 0 ≤ psi := hzeroWindow.2
    by_cases ht0 : t ≤ 0
    · dsimp only [timeRadius]
      rw [abs_of_nonpos ht0, abs_of_nonpos hbeta0, abs_of_nonneg hzeroPsi]
      have hneg : -t ≤ -beta := neg_le_neg ht.1
      linarith
    · have hzeroT : 0 ≤ t := le_of_not_ge ht0
      dsimp only [timeRadius]
      rw [abs_of_nonneg hzeroT, abs_of_nonpos hbeta0, abs_of_nonneg hzeroPsi]
      have hnegBeta : 0 ≤ -beta := neg_nonneg.mpr hbeta0
      have htPsi : t ≤ psi := ht.2
      linarith
  have hB : ∀ t : Real, t ∈ Set.Icc beta psi →
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor 1 A t 0 ≤ Bmax := by
    intro t ht
    rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor]
    simp only [one_mul, sub_zero]
    dsimp only [Bmax]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (habs t ht)
      (mul_nonneg (by norm_num) hA)
  refine ⟨A, Bmax, hA, hBmax, hB, ?_⟩
  intro k
  let : TopologicalSpace (X.term k).M := (X.term k).topology
  let : ChartedSpace H (X.term k).M := (X.term k).charted
  let : T2Space (X.term k).M := (X.term k).t2
  let : IsManifold I ∞ (X.term k).M := (X.term k).smooth
  let : SigmaCompactSpace (X.term k).M := (X.term k).sigmaCompact
  let Sseq : Nat → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := (X.term k).M) :=
    fun _ => (X.term k).S
  have hSseq : ∀ i : Nat, DifferentialGeometry.RicciFlow.IsSolutionOn (I := I) (Sseq i) _ :=
    fun _ => (X.term k).isSolution
  have hquad := DifferentialGeometry.Geometry.Metric.Family.twoTensorQuadBound_of_solutions (I := I) Sseq Set.univ
    beta psi C (fun _ t ht x _ => by
      simpa only [PointedFlowData.rmNormSq, Sseq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
        hcurvC k t ht x)
  have hequiv0 : ∀ i : Nat,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) Set.univ
        ((X.term k).S.metric 0) ((Sseq i).metric 0) 1 := by
    intro i
    refine ⟨le_rfl, ?_⟩
    intro x _ v
    simp only [Sseq, inv_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hequiv := Compactness.Metric.Bounds.metric_uniform_equivalent_on_window_of_solutions (I := I)
    Sseq hSseq Set.univ beta psi 0 1 A ((X.term k).S.metric 0)
    hregular hzeroWindow le_rfl hA hequiv0 hquad.2
  simpa only [Sseq] using hequiv




end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.FlowCurvatureBoundedOnCompactWindows
