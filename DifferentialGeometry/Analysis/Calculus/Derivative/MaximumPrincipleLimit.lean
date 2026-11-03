module

public import DifferentialGeometry.Analysis.Calculus.Derivative.SuperlevelMonotonicity
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Filter Set
open scoped Topology

theorem le_max_endpoint_of_tendsto_at_of_deriv_nonneg_above
    {f : ℕ → ℝ → ℝ} {a b q0 u v : ℝ} {q : ℕ → ℝ}
    (hcont : ∀ᶠ n in atTop, ContinuousOn (f n) (Icc a b))
    (hq : ∀ᶠ n in atTop, q n ≤ q0)
    (hderiv : ∀ᶠ n in atTop, ∀ s, s ∈ Ioo a b → q n < f n s →
      DifferentiableAt ℝ (f n) s ∧ 0 ≤ deriv (f n) s)
    {t : ℝ} (ht : t ∈ Icc a b)
    (hconv_t : Tendsto (fun n => f n t) atTop (𝓝 u))
    (hconv_b : Tendsto (fun n => f n b) atTop (𝓝 v)) :
    u ≤ max q0 v := by
  refine le_of_tendsto_of_tendsto hconv_t
    (tendsto_const_nhds.max hconv_b) ?_
  filter_upwards [hcont, hq, hderiv] with n hcontn hqn hderivn
  exact (le_max_endpoint_of_deriv_nonneg_above hcontn hderivn ht).trans
    (max_le_max hqn le_rfl)

theorem le_max_endpoint_of_tendsto_of_deriv_nonneg_above
    {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ} {a b q0 : ℝ} {q : ℕ → ℝ}
    (hcont : ∀ n, ContinuousOn (f n) (Icc a b))
    (hconv : TendstoUniformlyOn f f₀ atTop (Icc a b))
    (hq : ∀ n, q n ≤ q0)
    (hderiv : ∀ n s, s ∈ Ioo a b → q n < f n s →
      DifferentiableAt ℝ (f n) s ∧ 0 ≤ deriv (f n) s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    f₀ t ≤ max q0 (f₀ b) := by
  have hb : b ∈ Icc a b := ⟨ht.1.trans ht.2, le_rfl⟩
  exact le_max_endpoint_of_tendsto_at_of_deriv_nonneg_above
    (Eventually.of_forall hcont) (Eventually.of_forall hq)
    (Eventually.of_forall hderiv) ht (hconv.tendsto_at ht) (hconv.tendsto_at hb)

end DifferentialGeometry.Analysis
