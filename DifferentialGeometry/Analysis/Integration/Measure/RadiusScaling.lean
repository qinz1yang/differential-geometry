module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem exists_scaled_radius_volume_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (V : ℝ → ℝ≥0∞) (ball : X → ℝ → Set X)
    (P : X → ℝ → Prop)
    (hmono : ∀ x {r r'}, r ≤ r' → ball x r ⊆ ball x r')
    (hP : ∀ x {r r'}, 0 < r → r ≤ r' → P x r' → P x r)
    {θ : ℝ} (hθ : 0 < θ) {C σ η : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 < C)
    (h : ∀ x r, 0 < r → P x r →
      V (σ * r ^ 2) ≤ ENNReal.ofReal (C / r ^ 3) * μ (ball x r) + ENNReal.ofReal η) :
    ∃ σ' C', 0 < σ' ∧ 0 < C' ∧
      σ' = σ * (min 1 (Real.sqrt θ)) ^ 2 ∧
      C' = C / (min 1 (Real.sqrt θ)) ^ 3 ∧
      ∀ x ρ r, 0 < ρ → ρ ≤ r → P x ρ →
        V (σ' * ρ ^ 2) ≤ ENNReal.ofReal (C' / ρ ^ 3) * μ (ball x ρ) + ENNReal.ofReal η ∧
          σ' * ρ ^ 2 ≤ θ * r ^ 2 := by
  let lam : ℝ := min 1 (Real.sqrt θ)
  have hlam0 : 0 < lam := lt_min one_pos (Real.sqrt_pos.2 hθ)
  have hlam1 : lam ≤ 1 := min_le_left _ _
  have hlamθ : lam ^ 2 ≤ θ := by
    have h := pow_le_pow_left₀ hlam0.le (min_le_right 1 (Real.sqrt θ)) 2
    rwa [Real.sq_sqrt hθ.le] at h
  refine ⟨σ * lam ^ 2, C / lam ^ 3, ?_, ?_, rfl, rfl, ?_⟩
  · positivity
  · positivity
  · intro x ρ r hρ hρr hPρ
    have hlamρ_pos : 0 < lam * ρ := mul_pos hlam0 hρ
    have hlamρ_le : lam * ρ ≤ ρ := mul_le_of_le_one_left hρ.le hlam1
    have hPsmall : P x (lam * ρ) := hP x hlamρ_pos hlamρ_le hPρ
    have hbound := h x (lam * ρ) hlamρ_pos hPsmall
    have harg : σ * lam ^ 2 * ρ ^ 2 = σ * (lam * ρ) ^ 2 := by ring
    have hcoef : C / (lam * ρ) ^ 3 = C / lam ^ 3 / ρ ^ 3 := by
      field_simp
    constructor
    · rw [harg]
      refine hbound.trans ?_
      rw [hcoef]
      gcongr
      exact hmono x hlamρ_le
    · calc
        σ * lam ^ 2 * ρ ^ 2 = (σ * lam ^ 2) * ρ ^ 2 := by ring
        _ ≤ (1 * θ) * r ^ 2 := by
          have hcoefθ : σ * lam ^ 2 ≤ 1 * θ := by
            calc
              σ * lam ^ 2 ≤ 1 * lam ^ 2 :=
                mul_le_mul_of_nonneg_right hσ1 (sq_nonneg lam)
              _ ≤ 1 * θ := mul_le_mul_of_nonneg_left hlamθ zero_le_one
          exact mul_le_mul hcoefθ (pow_le_pow_left₀ hρ.le hρr 2)
            (sq_nonneg ρ) (by positivity)
        _ = θ * r ^ 2 := by ring

end DifferentialGeometry.Analysis
