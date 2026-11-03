module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.TimeInterval
public import DifferentialGeometry.Analysis.Calculus.PowerSqrt

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open scoped BigOperators

variable {M : Type*}

def towerReactionSum (w : ℕ -> Real -> M -> Real) (c : Real) (k : ℕ) (t : Real) (x : M) : Real :=
  ∑ j ∈ Finset.range (k + 1),
    c * Real.sqrt (w j t x) * Real.sqrt (w (k - j) t x) * Real.sqrt (w k t x)

theorem tpow_mul_reactionSum_le_of_weighted_bound {w : ℕ → ℝ} {c A t : ℝ}
    (_hw : ∀ j, 0 ≤ w j) (ht : 0 ≤ t) (hc : 0 ≤ c) (hA : 0 ≤ A) (m : ℕ)
    (h : ∀ j, j ≤ m → t ^ j * w j ≤ A ^ 2) :
    t ^ m * (∑ j ∈ Finset.range (m + 1),
        c * Real.sqrt (w j) * Real.sqrt (w (m - j)) * Real.sqrt (w m)) ≤
      c * (m + 1) * A ^ 3 := by
  have hsqrt : ∀ j, j ≤ m → Real.sqrt (t ^ j * w j) ≤ A := by
    intro j hj
    have hle := Real.sqrt_le_sqrt (h j hj)
    rwa [Real.sqrt_sq hA] at hle
  rw [Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      t ^ m * (c * Real.sqrt (w j) * Real.sqrt (w (m - j)) * Real.sqrt (w m)) ≤
        c * A ^ 3 := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsum : j + (m - j) + m = 2 * m := by omega
    have hkey := _root_.DifferentialGeometry.Analysis.sqrt_mul_pow_triple ht hsum
      (w j) (w (m - j)) (w m)
    have hA' := hsqrt j hjm
    have hB := hsqrt (m - j) (by omega)
    have hC := hsqrt m le_rfl
    have hA0 : 0 ≤ Real.sqrt (t ^ j * w j) := Real.sqrt_nonneg _
    have hB0 : 0 ≤ Real.sqrt (t ^ (m - j) * w (m - j)) := Real.sqrt_nonneg _
    have hC0 : 0 ≤ Real.sqrt (t ^ m * w m) := Real.sqrt_nonneg _
    have hprod : Real.sqrt (t ^ j * w j) * Real.sqrt (t ^ (m - j) * w (m - j)) *
        Real.sqrt (t ^ m * w m) ≤ A ^ 3 := by
      have h1 := mul_le_mul hA' hB hB0 hA
      have h2 := mul_le_mul h1 hC hC0 (mul_nonneg hA hA)
      have hcube : A * A * A = A ^ 3 := by ring
      exact h2.trans (le_of_eq hcube)
    have heq : t ^ m * (c * Real.sqrt (w j) * Real.sqrt (w (m - j)) * Real.sqrt (w m)) =
        c * (t ^ m * (Real.sqrt (w j) * Real.sqrt (w (m - j)) * Real.sqrt (w m))) := by
      ring
    rw [heq, ← hkey]
    exact mul_le_mul_of_nonneg_left hprod hc
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_rfl

theorem tpow_succ_mul_reactionSum_le_of_weighted_bound {w : ℕ → ℝ} {c A t : ℝ}
    (hw : ∀ j, 0 ≤ w j) (ht : 0 ≤ t) (hc : 0 ≤ c) (hA : 0 ≤ A) (m : ℕ)
    (h0 : w 0 ≤ 1) (h : ∀ j, 1 ≤ j → j ≤ m → t ^ j * w j ≤ A ^ 2) :
    t ^ (m + 1) * (∑ j ∈ Finset.range (m + 2),
        c * Real.sqrt (w j) * Real.sqrt (w (m + 1 - j)) * Real.sqrt (w (m + 1))) ≤
      c * (m + 2) * (t ^ (m + 1) * w (m + 1) +
        A ^ 2 * Real.sqrt (t ^ (m + 1) * w (m + 1))) := by
  have hY0 : 0 ≤ t ^ (m + 1) * w (m + 1) :=
    mul_nonneg (pow_nonneg ht (m + 1)) (hw (m + 1))
  have hR0 : 0 ≤ Real.sqrt (t ^ (m + 1) * w (m + 1)) := Real.sqrt_nonneg _
  have hRR : Real.sqrt (t ^ (m + 1) * w (m + 1)) *
      Real.sqrt (t ^ (m + 1) * w (m + 1)) =
      t ^ (m + 1) * w (m + 1) :=
    Real.mul_self_sqrt hY0
  have hP0 : Real.sqrt (t ^ 0 * w 0) ≤ 1 := by
    have hle : t ^ 0 * w 0 ≤ 1 := by
      rw [pow_zero, one_mul]
      exact h0
    have hs := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_one] at hs
  have hsqrt : ∀ j, 1 ≤ j → j ≤ m → Real.sqrt (t ^ j * w j) ≤ A := by
    intro j hj1 hj
    have hle := Real.sqrt_le_sqrt (h j hj1 hj)
    rwa [Real.sqrt_sq hA] at hle
  rw [Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (m + 2),
      t ^ (m + 1) * (c * Real.sqrt (w j) * Real.sqrt (w (m + 1 - j)) *
          Real.sqrt (w (m + 1))) ≤
        c * (t ^ (m + 1) * w (m + 1) +
          A ^ 2 * Real.sqrt (t ^ (m + 1) * w (m + 1))) := by
    intro j hj
    have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsum : j + (m + 1 - j) + (m + 1) = 2 * (m + 1) := by omega
    have hkey := _root_.DifferentialGeometry.Analysis.sqrt_mul_pow_triple ht hsum
      (w j) (w (m + 1 - j)) (w (m + 1))
    have hA0 : 0 ≤ Real.sqrt (t ^ j * w j) := Real.sqrt_nonneg _
    have hB0 : 0 ≤ Real.sqrt (t ^ (m + 1 - j) * w (m + 1 - j)) := Real.sqrt_nonneg _
    have hprod : Real.sqrt (t ^ j * w j) * Real.sqrt (t ^ (m + 1 - j) * w (m + 1 - j)) *
        Real.sqrt (t ^ (m + 1) * w (m + 1)) ≤
        t ^ (m + 1) * w (m + 1) +
          A ^ 2 * Real.sqrt (t ^ (m + 1) * w (m + 1)) := by
      have hA2R : (0 : ℝ) ≤ A ^ 2 * Real.sqrt (t ^ (m + 1) * w (m + 1)) :=
        mul_nonneg (sq_nonneg A) hR0
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp only [Nat.sub_zero]
        have hstep : Real.sqrt (t ^ 0 * w 0) *
            Real.sqrt (t ^ (m + 1) * w (m + 1)) *
            Real.sqrt (t ^ (m + 1) * w (m + 1)) =
            Real.sqrt (t ^ 0 * w 0) *
              (Real.sqrt (t ^ (m + 1) * w (m + 1)) *
                Real.sqrt (t ^ (m + 1) * w (m + 1))) := by ring
        rw [hstep, hRR]
        have hle := mul_le_mul_of_nonneg_right hP0 hY0
        linarith
      · rcases eq_or_lt_of_le hjm with rfl | hjlt
        · simp only [Nat.sub_self]
          have hstep : Real.sqrt (t ^ (m + 1) * w (m + 1)) *
              Real.sqrt (t ^ 0 * w 0) *
              Real.sqrt (t ^ (m + 1) * w (m + 1)) =
              Real.sqrt (t ^ 0 * w 0) *
                (Real.sqrt (t ^ (m + 1) * w (m + 1)) *
                  Real.sqrt (t ^ (m + 1) * w (m + 1))) := by ring
          rw [hstep, hRR]
          have hle := mul_le_mul_of_nonneg_right hP0 hY0
          linarith
        · have hjle : j ≤ m := by omega
          have hA' := hsqrt j hjpos hjle
          have hB := hsqrt (m + 1 - j) (by omega) (by omega)
          have h1 := mul_le_mul hA' hB hB0 hA
          have h2 := mul_le_mul_of_nonneg_right h1 hR0
          have h3 : A * A * Real.sqrt (t ^ (m + 1) * w (m + 1)) =
              A ^ 2 * Real.sqrt (t ^ (m + 1) * w (m + 1)) := by ring
          linarith [h2, h3.le, h3.ge, hY0]
    have heq : t ^ (m + 1) * (c * Real.sqrt (w j) * Real.sqrt (w (m + 1 - j)) *
        Real.sqrt (w (m + 1))) =
        c * (t ^ (m + 1) * (Real.sqrt (w j) * Real.sqrt (w (m + 1 - j)) *
          Real.sqrt (w (m + 1)))) := by ring
    rw [heq, ← hkey]
    exact mul_le_mul_of_nonneg_left hprod hc
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_rfl

def TowerHeatBoundOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (w wLap : ℕ -> Real -> M -> Real) (c : Real) (k : ℕ) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
    ∃ d : Real,
      HasDerivWithinAt (fun s : Real => w k s x) d D.carrier (t : Real) ∧
      d ≤ wLap k (t : Real) x +
        (-2 * w (k + 1) (t : Real) x + towerReactionSum (M := M) w c k (t : Real) x)

theorem towerReactionSum_mono_const
    (w : ℕ -> Real -> M -> Real) {c c' : Real} (hcc : c <= c')
    (k : ℕ) (t : Real) (x : M) :
    towerReactionSum (M := M) w c k t x <= towerReactionSum (M := M) w c' k t x := by
  unfold towerReactionSum
  apply Finset.sum_le_sum
  intro j _
  have h1 : 0 <= Real.sqrt (w j t x) := Real.sqrt_nonneg _
  have h2 : 0 <= Real.sqrt (w (k - j) t x) := Real.sqrt_nonneg _
  have h3 : 0 <= Real.sqrt (w k t x) := Real.sqrt_nonneg _
  have hprod : 0 <= Real.sqrt (w j t x) * Real.sqrt (w (k - j) t x) * Real.sqrt (w k t x) :=
    mul_nonneg (mul_nonneg h1 h2) h3
  calc c * Real.sqrt (w j t x) * Real.sqrt (w (k - j) t x) * Real.sqrt (w k t x)
      = c * (Real.sqrt (w j t x) * Real.sqrt (w (k - j) t x) * Real.sqrt (w k t x)) := by ring
    _ <= c' * (Real.sqrt (w j t x) * Real.sqrt (w (k - j) t x) * Real.sqrt (w k t x)) :=
        mul_le_mul_of_nonneg_right hcc hprod
    _ = c' * Real.sqrt (w j t x) * Real.sqrt (w (k - j) t x) * Real.sqrt (w k t x) := by ring

theorem TowerHeatBoundOn.mono_const
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {w wLap : ℕ -> Real -> M -> Real} {c₀ c₁ : Real} {k : ℕ}
    (hc : c₀ ≤ c₁) (h : TowerHeatBoundOn (D := D) w wLap c₀ k) :
    TowerHeatBoundOn (D := D) w wLap c₁ k := by
  intro t x
  obtain ⟨d, hd, hle⟩ := h t x
  refine ⟨d, hd, hle.trans ?_⟩
  apply add_le_add_right
  apply add_le_add_right
  exact towerReactionSum_mono_const w hc k (t : Real) x

end DifferentialGeometry.Analysis.Parabolic
