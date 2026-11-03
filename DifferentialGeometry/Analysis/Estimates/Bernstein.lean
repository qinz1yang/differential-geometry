module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

theorem exists_bernstein_subinterval {s u α : ℝ} (hsu : s < u) (hlen : u - s ≤ 1)
    (hα : 0 ≤ α) :
    ∃ ρ v : ℝ, 1 ≤ ρ ∧ s < v ∧ v < u ∧
      u - v = ((1 + α) * ρ ^ 2)⁻¹ ∧
      ρ ^ 2 = 2 / (u - s) ∧
      ∀ t ∈ Set.Icc v u, (u - s) / 2 ≤ t - s := by
  let τ := u - s
  let ρ := Real.sqrt (2 / τ)
  let v := u - ((1 + α) * ρ ^ 2)⁻¹
  have hτ : 0 < τ := sub_pos.mpr hsu
  have hρsq : ρ ^ 2 = 2 / τ := Real.sq_sqrt (by positivity)
  have hρ : 1 ≤ ρ := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    dsimp only [τ]
    apply (le_div_iff₀ (sub_pos.mpr hsu)).mpr
    norm_num
    linarith only [hlen]
  have hq : 0 < 1 + α := by linarith only [hα]
  have hρsq0 : 0 < ρ ^ 2 := by rw [hρsq]; positivity
  have hstep0 : 0 < ((1 + α) * ρ ^ 2)⁻¹ := inv_pos.mpr (mul_pos hq hρsq0)
  have hstep : ((1 + α) * ρ ^ 2)⁻¹ ≤ τ / 2 := by
    apply (inv_le_iff_one_le_mul₀ (mul_pos hq hρsq0)).mpr
    rw [hρsq]
    have heq : (τ / 2) * ((1 + α) * (2 / τ)) = 1 + α := by field_simp
    rw [heq]
    linarith only [hα]
  refine ⟨ρ, v, hρ, ?_, ?_, ?_, hρsq, ?_⟩
  · dsimp only [v]
    dsimp only [τ] at hstep
    linarith only [hstep, hsu]
  · dsimp only [v]
    linarith only [hstep0]
  · dsimp only [v]
    ring
  · intro t ht
    dsimp only [v] at ht
    dsimp only [τ] at hstep
    linarith only [ht.1, hstep]

end DifferentialGeometry
