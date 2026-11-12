module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Real

def periodicDist (c u : ℝ) : ℝ := |u - c * round (u / c)|

theorem periodicDist_nonneg (c u : ℝ) : 0 ≤ periodicDist c u := abs_nonneg _

theorem periodicDist_le {c : ℝ} (hc : 0 < c) (u : ℝ) (n : ℤ) :
    periodicDist c u ≤ |u - (n : ℝ) * c| := by
  have h := round_le (u / c) n
  have e1 : u - c * (round (u / c) : ℝ) = c * (u / c - (round (u / c) : ℝ)) := by
    field_simp
  have e2 : u - (n : ℝ) * c = c * (u / c - (n : ℝ)) := by
    field_simp
  rw [periodicDist, e1, e2, abs_mul, abs_mul, abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left h hc.le

theorem periodicDist_le_half {c : ℝ} (hc : 0 < c) (u : ℝ) : periodicDist c u ≤ c / 2 := by
  have h := abs_sub_round (u / c)
  have e1 : u - c * (round (u / c) : ℝ) = c * (u / c - (round (u / c) : ℝ)) := by
    field_simp
  rw [periodicDist, e1, abs_mul, abs_of_pos hc]
  have hmul := mul_le_mul_of_nonneg_left h hc.le
  linarith only [hmul]

theorem periodicDist_lipschitz {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    |periodicDist c u - periodicDist c v| ≤ |u - v| := by
  have h1 : periodicDist c u ≤ |u - v| + periodicDist c v := by
    have := periodicDist_le hc u (round (v / c))
    have h' : |u - (round (v / c) : ℝ) * c| ≤ |u - v| + |v - c * (round (v / c) : ℝ)| := by
      have e : (round (v / c) : ℝ) * c = c * (round (v / c) : ℝ) := mul_comm _ _
      have := abs_sub_le u v ((round (v / c) : ℝ) * c)
      rw [e] at this
      rw [e]
      exact this
    unfold periodicDist at this ⊢
    linarith only [this, h']
  have h2 : periodicDist c v ≤ |u - v| + periodicDist c u := by
    have := periodicDist_le hc v (round (u / c))
    have h' : |v - (round (u / c) : ℝ) * c| ≤ |v - u| + |u - c * (round (u / c) : ℝ)| := by
      have e : (round (u / c) : ℝ) * c = c * (round (u / c) : ℝ) := mul_comm _ _
      have := abs_sub_le v u ((round (u / c) : ℝ) * c)
      rw [e] at this
      rw [e]
      exact this
    rw [abs_sub_comm v u] at h'
    unfold periodicDist at this ⊢
    linarith only [this, h']
  rw [abs_sub_le_iff]
  constructor <;> linarith only [h1, h2]

theorem periodicDist_shift {c : ℝ} (hc : 0 < c) (u : ℝ) (s : ℝ) (hs : s * s = 1)
    (hs' : s = 1 ∨ s = -1) (n : ℤ) : periodicDist c (s * u + (n : ℝ) * c) = periodicDist c u := by
  have hsabs : |s| = 1 := by rcases hs' with h | h <;> simp [h]
  apply le_antisymm
  · rcases hs' with h | h
    · have := periodicDist_le hc (s * u + (n : ℝ) * c) (round (u / c) + n)
      rw [h] at this ⊢
      push_cast at this
      unfold periodicDist
      calc |1 * u + (n : ℝ) * c - c * (round ((1 * u + (n : ℝ) * c) / c) : ℝ)|
          ≤ |1 * u + (n : ℝ) * c - ((round (u / c) : ℝ) + n) * c| := by
            have := periodicDist_le hc (1 * u + (n : ℝ) * c) (round (u / c) + n)
            push_cast at this
            exact this
        _ = |u - c * (round (u / c) : ℝ)| := by
            rw [show 1 * u + (n : ℝ) * c - ((round (u / c) : ℝ) + n) * c =
              u - c * (round (u / c) : ℝ) by ring]
    · unfold periodicDist
      calc |s * u + (n : ℝ) * c - c * (round ((s * u + (n : ℝ) * c) / c) : ℝ)|
          ≤ |s * u + (n : ℝ) * c - ((-round (u / c) + n : ℤ) : ℝ) * c| :=
            periodicDist_le hc (s * u + (n : ℝ) * c) (-round (u / c) + n)
        _ = |u - c * (round (u / c) : ℝ)| := by
            rw [h]
            push_cast
            rw [show -1 * u + (n : ℝ) * c - (-(round (u / c) : ℝ) + n) * c =
              -(u - c * (round (u / c) : ℝ)) by ring, abs_neg]
  · set w := s * u + (n : ℝ) * c with hw
    have hu : u = s * w + ((-(s * n) : ℝ)) * c := by
      rw [hw]
      linear_combination (-u) * hs
    have hint : ∃ m : ℤ, (m : ℝ) = -(s * n) := by
      rcases hs' with h | h
      · exact ⟨-n, by rw [h]; push_cast; ring⟩
      · exact ⟨n, by rw [h]; ring⟩
    obtain ⟨m, hm⟩ := hint
    have key : ∀ (z : ℝ) (k : ℤ), periodicDist c (s * z + (k : ℝ) * c) ≤ periodicDist c z := by
      intro z k
      rcases hs' with h | h
      · calc periodicDist c (s * z + (k : ℝ) * c)
            ≤ |s * z + (k : ℝ) * c - ((round (z / c) + k : ℤ) : ℝ) * c| :=
              periodicDist_le hc _ _
          _ = periodicDist c z := by
              rw [h, periodicDist]
              push_cast
              rw [show 1 * z + (k : ℝ) * c - ((round (z / c) : ℝ) + k) * c =
                z - c * (round (z / c) : ℝ) by ring]
      · calc periodicDist c (s * z + (k : ℝ) * c)
            ≤ |s * z + (k : ℝ) * c - ((-round (z / c) + k : ℤ) : ℝ) * c| :=
              periodicDist_le hc _ _
          _ = periodicDist c z := by
              rw [h, periodicDist]
              push_cast
              rw [show -1 * z + (k : ℝ) * c - (-(round (z / c) : ℝ) + k) * c =
                -(z - c * (round (z / c) : ℝ)) by ring, abs_neg]
    have := key w m
    rw [hm, ← hu] at this
    exact this

end Real
