module

public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

private noncomputable def sparseStepIndex (s : ℕ → ℝ) (hunb : ∀ t, ∃ j, t ≤ s j) (t : ℝ) : ℕ := by
  classical
  exact Nat.find (hunb t)

private theorem sparseStepIndex_spec (s : ℕ → ℝ) (hunb : ∀ t, ∃ j, t ≤ s j) (t : ℝ) :
    t ≤ s (sparseStepIndex s hunb t) ∧
      ∀ i < sparseStepIndex s hunb t, s i < t := by
  classical
  refine ⟨Nat.find_spec (hunb t), fun i hi => lt_of_not_ge ?_⟩
  exact Nat.find_min (hunb t) hi

private theorem sparseStepIndex_le (s : ℕ → ℝ) (hunb : ∀ t, ∃ j, t ≤ s j) {t : ℝ} {j : ℕ}
    (h : t ≤ s j) : sparseStepIndex s hunb t ≤ j := by
  classical
  exact Nat.find_min' (hunb t) h

theorem antitoneOn_and_mul_le_of_sparse_steps (rho delta : ℝ → ℝ) (s r : ℕ → ℝ) {θ : ℝ}
    (htheta : 0 ≤ θ) (hunb : ∀ t, ∃ j, t ≤ s j)
    (hrho : ∀ j t, 0 ≤ t → t ≤ s j → (∀ i, i < j → s i < t) → rho t = r j)
    (hr : Antitone r) (hsparse : ∀ j, θ * s j ≤ s (j + 1))
    (hstep : ∀ j x, 0 ≤ x → x ≤ s j → (∀ i, i < j → s i < x) → delta x * r j ≤ r (j + 1))
    (hdelta_lt_one : ∀ x, 0 ≤ x → delta x < 1)
    (hrho_pos : ∀ x, 0 ≤ x → 0 < rho x) :
    AntitoneOn rho (Set.Ici 0) ∧
      (∀ x y, 0 ≤ x → x ≤ y → y ≤ θ * x → delta x * rho x ≤ rho y) := by
  have hval : ∀ t, 0 ≤ t → rho t = r (sparseStepIndex s hunb t) := by
    intro t ht
    exact hrho _ t ht (sparseStepIndex_spec s hunb t).1
      (sparseStepIndex_spec s hunb t).2
  constructor
  · intro x hx y hy hxy
    rw [hval x (Set.mem_Ici.mp hx), hval y (Set.mem_Ici.mp hy)]
    exact hr (sparseStepIndex_le s hunb (hxy.trans (sparseStepIndex_spec s hunb y).1))
  · intro x y hx hxy hyθ
    have hy0 : 0 ≤ y := hx.trans hxy
    have h1 : sparseStepIndex s hunb x ≤ sparseStepIndex s hunb y :=
      sparseStepIndex_le s hunb (hxy.trans (sparseStepIndex_spec s hunb y).1)
    have h2 : sparseStepIndex s hunb y ≤ sparseStepIndex s hunb x + 1 := by
      refine sparseStepIndex_le s hunb ?_
      exact hyθ.trans ((mul_le_mul_of_nonneg_left (sparseStepIndex_spec s hunb x).1 htheta).trans
        (hsparse (sparseStepIndex s hunb x)))
    rw [hval y hy0]
    rcases Nat.eq_or_lt_of_le h2 with h3 | h3
    · rw [h3, hval x hx]
      exact hstep (sparseStepIndex s hunb x) x hx (sparseStepIndex_spec s hunb x).1
        (sparseStepIndex_spec s hunb x).2
    · have h4 : sparseStepIndex s hunb y = sparseStepIndex s hunb x := by omega
      rw [h4, ← hval x hx]
      nlinarith [hdelta_lt_one x hx, hrho_pos x hx]

end DifferentialGeometry
