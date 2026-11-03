module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace DifferentialGeometry.Analysis.Calculus

theorem minimalAction_lipschitzOn
    {X : Type*} (C : (ℝ → X) → Prop) (L : (ℝ → X) → ℝ → ℝ)
    (x : X) (A : ℝ → ℝ) (P R : ℝ)
    (hne : ∀ b : ℝ, 0 < b → b < R → ∃ γ : ℝ → X, C γ ∧ γ 0 = x)
    (hA : ∀ b : ℝ, 0 < b → b < R →
      A b = sInf {r : ℝ | ∃ γ : ℝ → X, C γ ∧ γ 0 = x ∧
        r = ∫ s in (0 : ℝ)..b, L γ s})
    (hext : ∀ (a b : ℝ) (γ : ℝ → X), 0 < a → a < b → b < R → C γ → γ 0 = x →
      A b ≤ (∫ s in (0 : ℝ)..a, L γ s) + P * (b - a))
    (hres : ∀ (a b : ℝ) (γ : ℝ → X), 0 < a → a < b → b < R → C γ → γ 0 = x →
      A a ≤ (∫ s in (0 : ℝ)..b, L γ s) + P * (b - a))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b < R) :
    |A b - A a| ≤ P * (b - a) := by
  rcases lt_or_eq_of_le hab with hlt | rfl
  · have hb : 0 < b := ha.trans hlt
    have hupper : A b ≤ A a + P * (b - a) := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have hlt' : sInf {r : ℝ | ∃ γ : ℝ → X, C γ ∧ γ 0 = x ∧
          r = ∫ s in (0 : ℝ)..a, L γ s} < A a + ε := by
        rw [← hA a ha (hlt.trans hbR)]
        linarith
      have hneS : {r : ℝ | ∃ γ : ℝ → X, C γ ∧ γ 0 = x ∧
          r = ∫ s in (0 : ℝ)..a, L γ s}.Nonempty := by
        obtain ⟨γ, hC, hγ0⟩ := hne a ha (hlt.trans hbR)
        exact ⟨∫ s in (0 : ℝ)..a, L γ s, γ, hC, hγ0, rfl⟩
      obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt hneS hlt'
      obtain ⟨γ, hC, hγ0, rfl⟩ := hr
      have h := hext a b γ ha hlt hbR hC hγ0
      linarith
    have hlower : A a ≤ A b + P * (b - a) := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have hlt' : sInf {r : ℝ | ∃ γ : ℝ → X, C γ ∧ γ 0 = x ∧
          r = ∫ s in (0 : ℝ)..b, L γ s} < A b + ε := by
        rw [← hA b hb hbR]
        linarith
      have hneS : {r : ℝ | ∃ γ : ℝ → X, C γ ∧ γ 0 = x ∧
          r = ∫ s in (0 : ℝ)..b, L γ s}.Nonempty := by
        obtain ⟨γ, hC, hγ0⟩ := hne b hb hbR
        exact ⟨∫ s in (0 : ℝ)..b, L γ s, γ, hC, hγ0, rfl⟩
      obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt hneS hlt'
      obtain ⟨γ, hC, hγ0, rfl⟩ := hr
      have h := hres a b γ ha hlt hbR hC hγ0
      linarith
    rw [abs_le]
    constructor <;> linarith
  · simp

end DifferentialGeometry.Analysis.Calculus
