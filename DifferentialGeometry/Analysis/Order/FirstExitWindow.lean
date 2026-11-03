module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import DifferentialGeometry.Analysis.Order.FirstExit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

theorem firstExit_window {f : ℝ → ℝ≥0∞} {a σ Λ : ℝ} {X : ℝ≥0∞} (haσ : a ≤ σ)
    (hΛ : 0 ≤ Λ) (hmargin : f σ + ENNReal.ofReal (Λ * (σ - a)) < X)
    (hchain : ∀ s ∈ Icc a σ, (∀ s' ∈ Ioc s σ, f s' < X) →
      f s ≤ f σ + ENNReal.ofReal (Λ * (σ - s)))
    (husc : ∀ s ∈ Ioc a σ, (∀ s' ∈ Icc s σ, f s' < X) →
      ∃ s₁ ∈ Ico a s, ∀ s' ∈ Icc s₁ s, f s' < X) :
    ∀ s ∈ Icc a σ, f s ≤ f σ + ENNReal.ofReal (Λ * (σ - s)) :=
  DifferentialGeometry.Analysis.Order.first_exit_le_of_conditional_chain
    (b := fun s => f σ + ENNReal.ofReal (Λ * (σ - s))) haσ
    (by
      intro s hs
      exact lt_of_le_of_lt (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hΛ))) hmargin)
    hchain husc

end DifferentialGeometry.RicciFlow.Surgery.Topology
