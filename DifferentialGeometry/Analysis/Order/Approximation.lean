module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Order

theorem le_of_forall_epsilon_le_of_dense {α β : Type*} (f : α → ℝ) (g : β → ℝ)
    (S : Set β) (a : ℝ) (hmin : ∀ v ∈ S, a ≤ g v)
    (hdense : ∀ v : α, ∀ ε > 0, ∃ w ∈ S, g w ≤ f v + ε) :
    ∀ v : α, a ≤ f v := by
  intro v
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw, hle⟩ := hdense v ε hε
  exact (hmin w hw).trans hle

end DifferentialGeometry.Analysis.Order

namespace DifferentialGeometry.Analysis

open Set Filter
open scoped Topology

theorem exists_slab_seq {a s : ℝ} (hlt : a < s) :
    ∃ v : ℕ → ℝ, (∀ n, v n ∈ Ioo a s) ∧ Tendsto v atTop (𝓝 s) := by
  have hsa : 0 < s - a := sub_pos.mpr hlt
  refine ⟨fun n => s - (s - a) / ((n : ℝ) + 2), fun n => ⟨?_, ?_⟩, ?_⟩
  · have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have := div_lt_self hsa h2
    linarith
  · have : 0 < (s - a) / ((n : ℝ) + 2) := div_pos hsa (by positivity)
    linarith
  · have h : Tendsto (fun n : ℕ => (s - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h' := (tendsto_const_nhds (x := s)).sub h
    rwa [sub_zero] at h'

end DifferentialGeometry.Analysis
