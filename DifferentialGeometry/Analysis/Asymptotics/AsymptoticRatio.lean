module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_div_atTop_nhds_zero_of_sq_div_le
    {L R : ℕ → ℝ} {A : ℝ} (_hA : 0 < A) (hR : ∀ n, 0 < R n)
    (hL : Tendsto L atTop atTop) (hLR : ∀ n, L n ^ 2 / R n ≤ A) :
    Tendsto (fun n => L n / R n) atTop (𝓝 0) := by
  have hLpos : ∀ᶠ n in atTop, 0 < L n := hL.eventually_gt_atTop 0
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hbound : Tendsto (fun n => A / L n) atTop (𝓝 0) := hL.const_div_atTop A
  have hnonneg : ∀ᶠ n in atTop, (0 : ℝ) ≤ L n / R n := by
    filter_upwards [hLpos] with n hn
    exact div_nonneg hn.le (hR n).le
  have hratio : ∀ᶠ n in atTop, L n / R n ≤ A / L n := by
    filter_upwards [hLpos] with n hn
    have heq : L n / R n = (L n ^ 2 / R n) / L n := by
      field_simp [hn.ne', (hR n).ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (hLR n) hn.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hbound hnonneg hratio

end DifferentialGeometry.Analysis
