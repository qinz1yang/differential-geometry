module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs

public section

set_option autoImplicit false


namespace DifferentialGeometry.RicciFlow.Perelman

open Filter MeasureTheory Set
open scoped _root_.Manifold ContDiff _root_.Topology


universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem lRegularizedSpeedSq_nonneg
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (s : Real) : 0 ≤ lRegularizedSpeedSq S T alpha s := by
  unfold lRegularizedSpeedSq
  by_cases hzero : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s = 0
  · rw [hzero]
    simp
  · exact ((S.metric (T - s ^ 2)).pos (alpha s) _ hzero).le

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem lRegularizedAction_add
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (a b c : Real)
    (hab : IntervalIntegrable (lRegularizedLagrangian S T alpha) volume a b)
    (hbc : IntervalIntegrable (lRegularizedLagrangian S T alpha) volume b c) :
    lRegularizedAction S T alpha a b + lRegularizedAction S T alpha b c =
      lRegularizedAction S T alpha a c := by
  exact intervalIntegral.integral_add_adjacent_intervals hab hbc

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem lRegularizedAction_sum
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) {t : ℕ → Real} {n : ℕ}
    (hint : ∀ k < n,
      IntervalIntegrable (lRegularizedLagrangian S T alpha) volume (t k) (t (k + 1))) :
    (∑ k ∈ Finset.range n, lRegularizedAction S T alpha (t k) (t (k + 1))) =
      lRegularizedAction S T alpha (t 0) (t n) := by
  exact intervalIntegral.sum_integral_adjacent_intervals hint

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem lRegularizedAction_congr
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha beta : Real → M) (a b : Real)
    (h : Set.EqOn alpha beta (Set.uIoo a b)) :
    lRegularizedAction S T alpha a b = lRegularizedAction S T beta a b := by
  unfold lRegularizedAction
  apply intervalIntegral.integral_congr_ae
  filter_upwards
    [MeasureTheory.Measure.ae_ne MeasureTheory.volume (max a b)]
      with s hsmax hs
  change s ∈ Set.Ioc (min a b) (max a b) at hs
  have hsIoo : s ∈ Set.Ioo (min a b) (max a b) :=
    ⟨hs.1, lt_of_le_of_ne hs.2 hsmax⟩
  have hev : alpha =ᶠ[𝓝 s] beta := by
    filter_upwards [Ioo_mem_nhds hsIoo.1 hsIoo.2] with r hr
    exact h (by simpa only [Set.uIoo] using hr)
  have hval : alpha s = beta s := hev.self_of_nhds
  have hmf :
      mfderiv 𝓘(Real, Real) I alpha s =
        mfderiv 𝓘(Real, Real) I beta s :=
    Filter.EventuallyEq.mfderiv_eq (I := 𝓘(Real, Real)) (I' := I) hev
  have hvel : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta s := by
    with_unfolding_all exact
      (congrArg (fun L => L (1 : Real)) hmf)
  simp only [lRegularizedLagrangian]
  rw [hval, hvel]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem lRegularizedAction_const
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (p : M) (a b : ℝ) :
    lRegularizedAction S T (fun _ => p) a b =
      ∫ s in a..b, 2 * s ^ 2 * S.scalar (T - s ^ 2) p := by
  have hv (s : ℝ) : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun _ : ℝ => p) s = 0 := by
    simp only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity, mfderiv_const]
    rfl
  simp only [lRegularizedAction, lRegularizedLagrangian, hv, map_zero, mul_zero, zero_add]

end DifferentialGeometry.RicciFlow.Perelman
