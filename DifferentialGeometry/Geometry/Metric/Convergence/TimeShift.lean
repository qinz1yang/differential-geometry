module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
public import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem of_tendsto_time
    {g : ℕ → ℝ → SmoothRiemannianMetric I M} {G : ℝ → SmoothRiemannianMetric I M}
    (R : SmoothRiemannianMetric I M) {a b s : ℝ}
    (hconv : MetricCInfConvergenceOnCompacts (fun n => g n s) (G s) R)
    (hlip : ∀ p : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ n, ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b,
      ∀ q : ℕ, q ≤ p → ∀ x : M,
        metricDerivNorm q (g n t) (g n t') R x ≤ L * |t - t'|)
    {time : ℕ → ℝ} (htime : ∀ n, time n ∈ Icc a b) (hs : s ∈ Icc a b)
    (hlim : Tendsto time atTop (𝓝 s)) :
    MetricCInfConvergenceOnCompacts (fun n => g n (time n)) (G s) R := by
  intro K hK p ε hε
  obtain ⟨L, hL0, hL⟩ := hlip p
  obtain ⟨N, hN⟩ := hconv K hK p (ε / 4) (by positivity)
  have hzero : Tendsto (fun n => L * |time n - s|) atTop (𝓝 0) := by
    simpa using (hlim.sub_const s).abs.const_mul L
  obtain ⟨N', hN'⟩ := eventually_atTop.mp
    (hzero.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)))
  refine ⟨max N N', fun n hn => ?_⟩
  refine lt_of_le_of_lt
    (Convergence.Time.metricDerivNormSupOn_le_of_forall K p (g n (time n)) (G s) R (ε / 2)
      (by positivity) ?_) (by linarith)
  intro q hq x hx
  have h1 : metricDerivNorm q (g n (time n)) (g n s) R x ≤ L * |time n - s| :=
    hL n (time n) (htime n) s hs q hq x
  have h2 : metricDerivNorm q (g n s) (G s) R x < ε / 4 :=
    (Convergence.CovariantDerivative.derivNorm_le_sup hK hq (g n s) (G s) R hx).trans_lt
      (hN n ((le_max_left N N').trans hn))
  have h3 := Convergence.CovariantDerivative.metricDerivNorm_triangle q (g n (time n)) (g n s) (G s) R x
  have h4 : L * |time n - s| < ε / 4 := hN' n ((le_max_right N N').trans hn)
  linarith

end DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts
