module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open scoped Topology

namespace DifferentialGeometry.Analysis

theorem eventually_sub_div_le_of_pos {Tn σ R : ℕ → ℝ} {a : ℝ}
    (hR : ∀ n, 0 < R n)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in Filter.atTop, Tn n - a ≤ σ n - T / R n)
    (B : ℝ) : ∀ᶠ n in Filter.atTop, Tn n - a ≤ σ n - B / R n := by
  rcases lt_or_ge 0 B with hB | hB
  · exact hwin B hB
  · exact (hwin 1 one_pos).mono fun n hn => by
      have h1 : B / R n ≤ 1 / R n := div_le_div_of_nonneg_right (by linarith) (hR n).le
      linarith

theorem eventually_sub_le_inv_nhdsLT {s R : ℝ} (hR : 0 < R) :
    ∀ᶠ t in 𝓝[<] s, s - t ≤ 1 / R ∧ t < s := by
  have hpos : 0 < 1 / R := by positivity
  filter_upwards [Ioo_mem_nhdsLT (show s - 1 / R < s by linarith)] with t ht
  exact ⟨by linarith [ht.1], ht.2⟩

theorem exists_seq_of_frequently_of_eventually_nhdsLT {s : ℕ → ℝ} {Bad Good : ℕ → ℝ → Prop}
    (hB : ∀ m, ∃ᶠ t in 𝓝[<] s m, Bad m t) (hG : ∀ m, ∀ᶠ t in 𝓝[<] s m, Good m t) :
    ∃ t : ℕ → ℝ, ∀ m, Bad m (t m) ∧ Good m (t m) := by
  choose t ht using fun m => ((hB m).and_eventually (hG m)).exists
  exact ⟨t, ht⟩

end DifferentialGeometry.Analysis
