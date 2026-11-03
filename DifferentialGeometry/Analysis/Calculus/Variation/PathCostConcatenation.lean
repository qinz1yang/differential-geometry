module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.Calculus

theorem cost_le_cost_add_action
    {P M : Type*} (A : P → ℝ) (start finish : P → M) (p q r : M)
    (hsmooth : ∀ σ τ, finish σ = start τ → ∀ ε > 0,
      ∃ γ, start γ = start σ ∧ finish γ = finish τ ∧ A γ ≤ A σ + A τ + ε)
    (σ : P) (hσ : start σ = q) (hfin : finish σ = r)
    (hne : (Set.image A {γ | start γ = p ∧ finish γ = q}).Nonempty)
    (hbdd : BddBelow (Set.image A {γ | start γ = p ∧ finish γ = r})) :
    sInf (Set.image A {γ | start γ = p ∧ finish γ = r}) ≤
      sInf (Set.image A {γ | start γ = p ∧ finish γ = q}) + A σ := by
  classical
  have hne' := hne
  obtain ⟨_, γ₀, hγ₀, _⟩ := hne
  have hrn : (Set.image A {γ | start γ = p ∧ finish γ = r}).Nonempty := by
    obtain ⟨γ, hstart, hfinish, _⟩ := hsmooth γ₀ σ (by rw [hγ₀.2, hσ]) 1 zero_lt_one
    exact ⟨A γ, γ, ⟨hstart.trans hγ₀.1, hfinish.trans hfin⟩, rfl⟩
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  obtain ⟨s, hs, hslt⟩ := Real.lt_sInf_add_pos hne' (half_pos hε)
  obtain ⟨τ, hτ, rfl⟩ := hs
  obtain ⟨γ, hstart, hfinish, hle⟩ :=
    hsmooth τ σ (by rw [hτ.2, hσ]) (ε / 2) (half_pos hε)
  have hmem : A γ ∈ Set.image A {γ | start γ = p ∧ finish γ = r} :=
    ⟨γ, ⟨hstart.trans hτ.1, hfinish.trans hfin⟩, rfl⟩
  have hcost := csInf_le hbdd hmem
  linarith

end DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Analysis.Calculus

theorem le_sInf_add_of_forall_le
    {S : Set ℝ} {c A : ℝ} (hne : S.Nonempty) (_hb : BddBelow S)
    (h : ∀ x ∈ S, c ≤ x + A) :
    c ≤ sInf S + A := by
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  obtain ⟨x, hx, hxlt⟩ := Real.lt_sInf_add_pos hne (half_pos hε)
  have hxle := h x hx
  linarith

end DifferentialGeometry.Analysis.Calculus
