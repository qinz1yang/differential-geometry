module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import DifferentialGeometry.Analysis.Order.FirstExit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ENNReal

namespace DifferentialGeometry.Topology

theorem first_exit_window {f : ℝ → ℝ≥0∞} {a t Λ : ℝ} {X : ℝ≥0∞}
    (hat : a ≤ t) (hΛ : 0 ≤ Λ)
    (hmargin : f t + ENNReal.ofReal (Λ * (t - a)) < X)
    (hchain : ∀ s ∈ Icc a t, (∀ s' ∈ Ioc s t, f s' < X) →
      f s ≤ f t + ENNReal.ofReal (Λ * (t - s)))
    (hopen : ∀ s ∈ Ioc a t, (∀ s' ∈ Icc s t, f s' < X) →
      ∃ s₁ ∈ Ico a s, ∀ s' ∈ Icc s₁ s, f s' < X) :
    ∀ s ∈ Icc a t, f s ≤ f t + ENNReal.ofReal (Λ * (t - s)) :=
  DifferentialGeometry.Analysis.Order.first_exit_le_of_conditional_chain (f := f)
    (b := fun s => f t + ENNReal.ofReal (Λ * (t - s))) hat
    (by
      intro s hs
      exact lt_of_le_of_lt (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hΛ))) hmargin)
    hchain hopen

end DifferentialGeometry.Topology
