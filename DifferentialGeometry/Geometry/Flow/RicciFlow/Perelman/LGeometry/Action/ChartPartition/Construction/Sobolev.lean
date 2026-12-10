module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.Sobolev
public import DifferentialGeometry.Analysis.Calculus.Manifold.RiemannianAbsolutelyContinuous
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Curve.ChartPartition

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter MeasureTheory Set
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped _root_.Manifold ContDiff Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RegularSpace M] [PreconnectedSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_timeH1_chart_partition_of_intervalIntegrable_lRegularizedLagrangian
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hSc : ScalarContinuousOn (I := I) (M := M) S D)
    (T a b : ℝ) (hab : a ≤ b) (alpha : ℝ → M)
    (hAC : let _ : PseudoMetricSpace M := (S.metric T).toPseudoMetricSpace;
      AbsolutelyContinuousOnInterval alpha a b)
    (hLag : IntervalIntegrable (lRegularizedLagrangian S T alpha) volume a b)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (p : Fin m → M)
      (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i)),
      t 0 = a ∧ Monotone t ∧ t (Fin.last m) = b ∧
      (∀ i, MapsTo alpha (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source) ∧
      (∀ i, EqOn (u i).toFun (fun r ↦ extChartAt I (p i) (alpha (t i.castSucc + r)))
        (Icc 0 (partitionIntervalLength t i))) ∧
      ∀ i, (u i).deriv =ᵐ[timeMeasure (partitionIntervalLength t i)]
        deriv (fun r ↦ extChartAt I (p i) (alpha (t i.castSucc + r))) := by
  let _ : PseudoMetricSpace M := (S.metric T).toPseudoMetricSpace
  let cg : ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
    (S.metric T).toContinuousRiemannianMetric
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let _ : IsRiemannianManifold I M := ⟨fun _ _ ↦ rfl⟩
  refine exists_timeH1_chart_partition_of_absolutelyContinuous hab
    (AbsolutelyContinuousOnInterval.manifold hAC) ?_
  intro A B hAB hsub p hsrc
  exact exists_timeH1_extChartAt_of_intervalIntegrable_lRegularizedLagrangian S hMet hSc T A B hAB
    alpha p (hAC.mono (by simpa only [uIcc_of_le hAB, uIcc_of_le hab] using hsub)) hsrc
    (hLag.mono_set (by simpa only [uIcc_of_le hAB, uIcc_of_le hab] using hsub))
    (fun s hs ↦ hreg s (hsub hs))

end DifferentialGeometry.RicciFlow.Perelman

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Filter MeasureTheory Set
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped _root_.Manifold ContDiff Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_timeH1_chart_partition_of_absolutelyContinuousOnInterval
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hSc : ScalarContinuousOn (I := I) (M := M) S D)
    (T a b : ℝ) (hab : a ≤ b) (alpha : ℝ → M)
    (hAC : Manifold.absolutelyContinuousOnInterval I alpha a b)
    (hLag : IntervalIntegrable (lRegularizedLagrangian S T alpha) volume a b)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.carrier) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (p : Fin m → M)
      (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i)),
      t 0 = a ∧ Monotone t ∧ t (Fin.last m) = b ∧
      (∀ i, MapsTo alpha (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source) ∧
      (∀ i, EqOn (u i).toFun (fun r ↦ extChartAt I (p i) (alpha (t i.castSucc + r)))
        (Icc 0 (partitionIntervalLength t i))) ∧
      ∀ i, (u i).deriv =ᵐ[timeMeasure (partitionIntervalLength t i)]
        deriv (fun r ↦ extChartAt I (p i) (alpha (t i.castSucc + r))) := by
  refine exists_timeH1_chart_partition_of_absolutelyContinuous hab hAC ?_
  intro A B hAB hsub p hsrc
  exact exists_timeH1_extChartAt_of_absolutelyContinuousOnInterval S hMet hSc T A B hAB alpha p
    (Manifold.absolutelyContinuousOnInterval_mono hAC
      (by simpa only [uIcc_of_le hAB, uIcc_of_le hab] using hsub)) hsrc
    (hLag.mono_set (by simpa only [uIcc_of_le hAB, uIcc_of_le hab] using hsub))
    (fun s hs ↦ hreg s (hsub hs))

end DifferentialGeometry.RicciFlow.Perelman
