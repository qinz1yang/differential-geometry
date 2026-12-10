module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
public import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Metric.Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem tendsto_metricDerivNormSupOn_of_time_lipschitz
    {g : ℕ → ℝ → SmoothRiemannianMetric I M}
    {g₀ : SmoothRiemannianMetric I M} {σ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hσ : Tendsto σ atTop (𝓝 0))
    (hσI : ∀ᶠ n in atTop, σ n ∈ Icc (-c) 0)
    (hconv : ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, metricDerivNormSupOn K p (g n 0) g₀ g₀ < ε)
    (hLip : ∀ p : ℕ, ∃ L : ℝ, ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-c) 0, ∀ t' ∈ Icc (-c) 0, ∀ x : M, ∀ a : ℕ, a ≤ p →
        metricDerivNorm a (g n t) (g n t') g₀ x ≤ L * |t - t'|) :
    ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, metricDerivNormSupOn K p (g n (σ n)) g₀ g₀ < ε := by
  intro K hK p ε hε
  obtain ⟨L, hL⟩ := hLip p
  let L' : ℝ := max L 0
  have hL'0 : 0 ≤ L' := le_max_right L 0
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hconv K hK p (ε / 2) hε2)
  have hsmall : ∀ᶠ n in atTop, L' * |σ n| < ε / 2 := by
    have hlim : Tendsto (fun n : ℕ => L' * |σ n|) atTop (𝓝 0) := by
      simpa using hσ.abs.const_mul L'
    exact hlim.eventually (Iio_mem_nhds hε2)
  filter_upwards [eventually_ge_atTop N, hL, hσI, hsmall] with n hn hLn hσn hsmalln
  have hzero : (0 : ℝ) ∈ Icc (-c) 0 := ⟨neg_nonpos.mpr hc.le, le_rfl⟩
  have hsup0 : 0 ≤ metricDerivNormSupOn K p (g n 0) g₀ g₀ :=
    Convergence.metricDerivNormSupOn_nonneg K p _ _ _
  have hbound : metricDerivNormSupOn K p (g n (σ n)) g₀ g₀ ≤
      metricDerivNormSupOn K p (g n 0) g₀ g₀ + L' * |σ n| := by
    refine Convergence.Time.metricDerivNormSupOn_le_of_forall K p _ _ _ _ (by positivity) ?_
    intro a ha x hx
    have h1 : metricDerivNorm a (g n (σ n)) (g n 0) g₀ x ≤
        L' * |σ n - 0| := by
      have h := hLn (σ n) hσn 0 hzero x a ha
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (abs_nonneg _))
    have h2 : metricDerivNorm a (g n 0) g₀ g₀ x ≤
        metricDerivNormSupOn K p (g n 0) g₀ g₀ :=
      Convergence.CovariantDerivative.derivNorm_le_sup hK ha _ _ _ hx
    have htri := Convergence.CovariantDerivative.metricDerivNorm_triangle a (g n (σ n)) (g n 0) g₀ g₀ x
    have hsum := htri.trans (add_le_add h1 h2)
    simpa only [sub_zero, add_comm] using hsum
  have hcont := hN n hn
  nlinarith [hbound, hcont, hsmalln]

end DifferentialGeometry.Geometry.Metric
