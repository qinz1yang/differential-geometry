module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem exists_strictMono_partition_avoiding_finite {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {F : Set ℝ} (hF : F.Finite) :
    ∃ (N : ℕ) (q : ℕ → ℝ), 0 < N ∧ q 0 = a ∧ q N = b ∧
      (∀ i < N, q i < q (i + 1) ∧ q (i + 1) - q i < δ) ∧
      (∀ i, 0 < i → i < N → q i ∉ F) ∧ (∀ i ≤ N, q i ∈ Icc a b) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (b - a) / δ)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNpos
  set L := (b - a) / N with hL
  have hLpos : 0 < L := div_pos (by linarith) hNpos
  have hNL : (N : ℝ) * L = b - a := by rw [hL]; field_simp
  have hLδ : L < δ / 2 := by
    rw [hL, div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  have hpick : ∀ i : ℕ, ∃ x ∈ Ioo (a + i * L - L / 4) (a + i * L + L / 4), x ∉ F := fun i =>
    ((Set.Ioo_infinite (by linarith)).sdiff hF).nonempty
  let q : ℕ → ℝ := fun i => if i = 0 then a else if i < N then Classical.choose (hpick i) else b
  have hq0 : q 0 = a := by simp [q]
  have hqN : q N = b := by simp [q, hN0.ne']
  have hqi : ∀ i, 0 < i → i < N → q i ∈ Ioo (a + i * L - L / 4) (a + i * L + L / 4) ∧ q i ∉ F :=
    fun i hi hiN => by
      simp only [q, ite_eq_right hi.ne', ite_eq_left hiN]
      exact Classical.choose_spec (hpick i)
  have hlow : ∀ i ≤ N, a + i * L - L / 4 ≤ q i ∨ i = 0 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact Or.inr rfl
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact Or.inl (hqi i hpos hlt).1.1.le
    · left
      rw [hqN, hNL]
      linarith
  have hup : ∀ i ≤ N, q i ≤ a + i * L + L / 4 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hq0]; simp; linarith
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact (hqi i hpos hlt).1.2.le
    · rw [hqN, hNL]
      linarith
  have hlow' : ∀ i ≤ N, a + i * L - L / 4 ≤ q i ∧ (0 < i → a + i * L - L / 4 < q i ∨ i = N) := by
    intro i hi
    constructor
    · rcases hlow i hi with h | rfl
      · exact h
      · rw [hq0]; simp; linarith
    · intro hpos
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact Or.inl (hqi i hpos hlt).1.1
      · exact Or.inr rfl
  refine ⟨N, q, hN0, hq0, hqN, fun i hi => ?_, fun i hi hiN => (hqi i hi hiN).2, fun i hi => ?_⟩
  · have h1 := hup i hi.le
    have h2 := (hlow' (i + 1) hi).1
    have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h2
    constructor
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rcases (hlow' 1 hi).2 one_pos with h | h
        · rw [hq0]; push_cast at h; linarith
        · have h' : q (0 + 1) = b := by rw [zero_add, h]; exact hqN
          rw [hq0, h']
          exact hab
      · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | heq
        · have h3 := (hqi (i + 1) (Nat.succ_pos _) hlt).1.1
          rw [hcast] at h3
          have h4 := (hqi i hpos hi).1.2
          linarith
        · have h' : q (i + 1) = b := by rw [show i + 1 = N from heq]; exact hqN
          rw [h']
          have h4 := (hqi i hpos hi).1.2
          have : (i : ℝ) + 1 = N := by exact_mod_cast heq
          nlinarith
    · have h3 := hup (i + 1) hi
      rw [hcast] at h3
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hq0]; push_cast at h3; linarith
      · have h4 := (hqi i hpos hi).1.1
        linarith
  · constructor
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hq0]
      · have := (hlow' i hi).1
        have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hpos
        nlinarith
    · have := hup i hi
      rcases lt_or_eq_of_le hi with hlt | rfl
      · have hi1 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hlt
        nlinarith
      · rw [hqN]

end DifferentialGeometry.Analysis
