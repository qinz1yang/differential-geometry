module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

variable {M : Type*}

theorem landau_induction (d : ℕ → ℝ → M → ℝ) (R : Set ℝ) (hR : ∀ r ∈ R, 0 < r)
    (K : ℕ → Set M) (hKm : ∀ j, K (j + 1) ⊆ K j) (N : ℕ) {C B : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hstep : ∀ j, j < N → ∀ r ∈ R, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      (∀ x ∈ K j, d j r x ≤ α) → (∀ x ∈ K j, d (j + 2) r x ≤ β) →
      ∀ x ∈ K (j + 1), d (j + 1) r x ≤ C * (Real.sqrt (α * β) + α))
    (hcrude : ∀ j ≤ N + 1, ∀ r ∈ R, ∀ x ∈ K 0, d j r x ≤ B * r) :
    ∀ j ≤ N, ∃ D : ℝ, 1 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ r ∈ R, ∀ x ∈ K 0, d 0 r x ≤ ε * r) →
      ∀ r ∈ R, ∀ x ∈ K j, d j r x ≤ D * ε ^ ((1 / 2 : ℝ) ^ j) * r := by
  have hanti : ∀ j, K j ⊆ K 0 := by
    intro j
    induction j with
    | zero => exact subset_rfl
    | succ n ih => exact (hKm n).trans ih
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨1, le_rfl, fun ε hε hε1 h0 r hr x hx => ?_⟩
    have := h0 r hr x hx
    simpa [Real.rpow_one] using this
  | succ j ih =>
    intro hj
    obtain ⟨D, hD1, hD⟩ := ih (by omega)
    refine ⟨C * (Real.sqrt (D * B) + D), ?_, fun ε hε hε1 h0 r hr x hx => ?_⟩
    · have h1 : 0 ≤ Real.sqrt (D * B) := Real.sqrt_nonneg _
      nlinarith
    · have hr0 := hR r hr
      set q : ℝ := (1 / 2 : ℝ) ^ j with hq
      have hq1 : (1 / 2 : ℝ) ^ (j + 1) = q / 2 := by rw [pow_succ]; ring
      have hα : ∀ y ∈ K j, d j r y ≤ D * ε ^ q * r := fun y hy => hD ε hε hε1 h0 r hr y hy
      have hβ : ∀ y ∈ K j, d (j + 2) r y ≤ B * r :=
        fun y hy => hcrude (j + 2) (by omega) r hr y (hanti j hy)
      have hα0 : 0 ≤ D * ε ^ q * r := by positivity
      have hβ0 : 0 ≤ B * r := by positivity
      have key := hstep j (by omega) r hr _ _ hα0 hβ0 hα hβ x hx
      have hsq : Real.sqrt (D * ε ^ q * r * (B * r)) = Real.sqrt (D * B) * ε ^ (q / 2) * r := by
        have e1 : D * ε ^ q * r * (B * r) = (D * B) * (ε ^ q) * r ^ 2 := by ring
        rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq hr0.le, Real.sqrt_eq_rpow (ε ^ q), ← Real.rpow_mul hε.le]
        congr 3
      have hle : ε ^ q ≤ ε ^ (q / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hε hε1 (by
          have : 0 ≤ q := by positivity
          linarith)
      rw [hq1]
      calc d (j + 1) r x ≤ C * (Real.sqrt (D * ε ^ q * r * (B * r)) + D * ε ^ q * r) := key
        _ ≤ C * (Real.sqrt (D * B) * ε ^ (q / 2) * r + D * ε ^ (q / 2) * r) := by
          rw [hsq]
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have : D * ε ^ q * r ≤ D * ε ^ (q / 2) * r := by
            apply mul_le_mul_of_nonneg_right _ hr0.le
            exact mul_le_mul_of_nonneg_left hle (by linarith)
          linarith
        _ = C * (Real.sqrt (D * B) + D) * ε ^ (q / 2) * r := by ring

end DifferentialGeometry.Analysis
