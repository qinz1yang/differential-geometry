module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false



theorem IsMinimizer.prefix {X : Type*} {L : (ℝ → X) → ℝ → ℝ → ℝ} {γ : ℝ → X} {σ τ : ℝ}
    (splice : (ℝ → X) → (ℝ → X) → ℝ → (ℝ → X))
    (hsplice0 : ∀ δ, splice δ γ τ 0 = γ 0)
    (hspliceσ : ∀ δ, splice δ γ τ σ = γ σ)
    (hspliceL : ∀ δ, L (splice δ γ τ) 0 σ = L δ 0 τ + L γ τ σ)
    (haddγ : L γ 0 τ + L γ τ σ = L γ 0 σ)
    (hmin : ∀ δ, δ 0 = γ 0 → δ σ = γ σ → L γ 0 σ ≤ L δ 0 σ)
    (hbdd : BddBelow {r : ℝ | ∃ δ, δ 0 = γ 0 ∧ δ τ = γ τ ∧ L δ 0 τ = r})
    (hτ : 0 < τ) (hτσ : τ ≤ σ) :
    ∀ δ, δ 0 = γ 0 → δ τ = γ τ → L γ 0 τ ≤ L δ 0 τ := by
  have _ := hbdd
  have _ := hτ
  have _ := hτσ
  intro δ hδ0 hδτ
  have h := hmin (splice δ γ τ) (hsplice0 δ) (hspliceσ δ)
  rw [hspliceL δ] at h
  linarith


