module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

section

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
end
end

noncomputable section

namespace DifferentialGeometry.Analysis

variable {M : Type*}

theorem landau_small (d : ℕ → ℝ → M → ℝ) (R : Set ℝ) (hR : ∀ r ∈ R, 0 < r)
    (K : ℕ → Set M) (hKm : ∀ j, K (j + 1) ⊆ K j) (N : ℕ) {C B : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hstep : ∀ j, j < N → ∀ r ∈ R, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      (∀ x ∈ K j, d j r x ≤ α) → (∀ x ∈ K j, d (j + 2) r x ≤ β) →
      ∀ x ∈ K (j + 1), d (j + 1) r x ≤ C * (Real.sqrt (α * β) + α))
    (hcrude : ∀ j ≤ N + 1, ∀ r ∈ R, ∀ x ∈ K 0, d j r x ≤ B * r) (η : ℝ) (hη : 0 < η) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ((∀ r ∈ R, ∀ x ∈ K 0, d 0 r x ≤ η₀ * r) →
      ∀ x ∈ K N, ∀ r ∈ R, d N r x ≤ η * r) := by
  obtain ⟨D, hD1, hD⟩ := landau_induction d R hR K hKm N hC hB hstep hcrude N le_rfl
  have hq : 0 < (1 / 2 : ℝ) ^ N := by positivity
  have hD0 : 0 < D := by linarith
  set q : ℝ := (1 / 2 : ℝ) ^ N with hqdef
  refine ⟨min 1 ((η / D) ^ (1 / q)), lt_min one_pos (by positivity), fun h0 x hx r hr => ?_⟩
  have hε0 : 0 < min 1 ((η / D) ^ (1 / q)) := lt_min one_pos (by positivity)
  have := hD _ hε0 (min_le_left _ _) h0 r hr x hx
  have hr0 := hR r hr
  have hpow : (min 1 ((η / D) ^ (1 / q))) ^ q ≤ η / D := by
    calc (min 1 ((η / D) ^ (1 / q))) ^ q ≤ ((η / D) ^ (1 / q)) ^ q :=
          Real.rpow_le_rpow hε0.le (min_le_right _ _) hq.le
      _ = η / D := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one]
  calc d N r x ≤ D * (min 1 ((η / D) ^ (1 / q))) ^ q * r := this
    _ ≤ D * (η / D) * r := by
        apply mul_le_mul_of_nonneg_right _ hr0.le
        exact mul_le_mul_of_nonneg_left hpow hD0.le
    _ = η * r := by field_simp

theorem landau_small_all (d : ℕ → ℝ → M → ℝ) (R : Set ℝ) (hR : ∀ r ∈ R, 0 < r)
    (K : ℕ → Set M) (hKm : ∀ j, K (j + 1) ⊆ K j) (N : ℕ) {C B : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hstep : ∀ j, j < N → ∀ r ∈ R, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      (∀ x ∈ K j, d j r x ≤ α) → (∀ x ∈ K j, d (j + 2) r x ≤ β) →
      ∀ x ∈ K (j + 1), d (j + 1) r x ≤ C * (Real.sqrt (α * β) + α))
    (hcrude : ∀ j ≤ N + 1, ∀ r ∈ R, ∀ x ∈ K 0, d j r x ≤ B * r) (η : ℝ) (hη : 0 < η) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ((∀ r ∈ R, ∀ x ∈ K 0, d 0 r x ≤ η₀ * r) →
      ∀ j ≤ N, ∀ x ∈ K N, ∀ r ∈ R, d j r x ≤ η * r) := by
  have hanti : ∀ i j, i ≤ j → K j ⊆ K i := by
    intro i j hij
    exact antitone_nat_of_succ_le hKm hij
  have each : ∀ j ≤ N, ∃ e : ℝ, 0 < e ∧ ((∀ r ∈ R, ∀ x ∈ K 0, d 0 r x ≤ e * r) →
      ∀ x ∈ K j, ∀ r ∈ R, d j r x ≤ η * r) := by
    intro j hj
    exact landau_small d R hR K hKm j hC hB (fun i hi => hstep i (by omega))
      (fun i hi => hcrude i (by omega)) η hη
  have comb : ∀ m ≤ N, ∃ e : ℝ, 0 < e ∧ ∀ j ≤ m, ((∀ r ∈ R, ∀ x ∈ K 0, d 0 r x ≤ e * r) →
      ∀ x ∈ K j, ∀ r ∈ R, d j r x ≤ η * r) := by
    intro m
    induction m with
    | zero =>
      intro hm
      obtain ⟨e, he, h⟩ := each 0 hm
      exact ⟨e, he, fun j hj => by
        have : j = 0 := by omega
        subst this
        exact h⟩
    | succ m ih =>
      intro hm
      obtain ⟨e1, he1, h1⟩ := ih (by omega)
      obtain ⟨e2, he2, h2⟩ := each (m + 1) hm
      have mono : ∀ e e' : ℝ, e' ≤ e → (∀ r ∈ R, ∀ x ∈ K 0, d 0 r x ≤ e' * r) →
          ∀ r ∈ R, ∀ x ∈ K 0, d 0 r x ≤ e * r :=
        fun e e' hee' h0 r hr x hx =>
          (h0 r hr x hx).trans (mul_le_mul_of_nonneg_right hee' (hR r hr).le)
      refine ⟨min e1 e2, lt_min he1 he2, fun j hj h0 => ?_⟩
      by_cases hjm : j ≤ m
      · exact h1 j hjm (mono e1 _ (min_le_left _ _) h0)
      · have : j = m + 1 := by omega
        subst this
        exact h2 (mono e2 _ (min_le_right _ _) h0)
  obtain ⟨e, he, hall⟩ := comb N le_rfl
  exact ⟨e, he, fun h0 j hj x hx r hr => hall j hj h0 x (hanti j N hj hx) r hr⟩

end DifferentialGeometry.Analysis
