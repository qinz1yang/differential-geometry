module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

open Filter

theorem eventually_ratio_bounds_of_tendstoUniformlyOn
    {X : Type*} {K : Set X} {F : X → ℝ} {f : ℕ → X → ℝ}
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, |f n x - F x| < ε)
    {x : X} (hx : x ∈ K) (hFx : 0 < F x)
    {C : ℝ} (hC : 1 ≤ C) {D : ℕ → Set X}
    (hD : ∀ᶠ n in atTop, D n ⊆ K)
    (hratio : ∀ᶠ n in atTop, ∀ y ∈ D n, f n x ≤ C * f n y ∧ f n y ≤ C * f n x) :
    ∀ᶠ n in atTop, ∀ y ∈ D n, 3 * F x / (4 * C) < F y ∧ F y < 3 * C * F x / 2 := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let ε : ℝ := F x / (4 * (C + 1))
  have hεpos : 0 < ε := by dsimp only [ε]; positivity
  have hεC : ε * (C + 1) = F x / 4 := by
    dsimp only [ε]
    field_simp
  filter_upwards [hconv ε hεpos, hD, hratio] with n hclose hDn hrat
  intro y hy
  have hxclose := abs_lt.mp (hclose x hx)
  have hyclose := abs_lt.mp (hclose y (hDn hy))
  have hr := hrat y hy
  constructor
  · have hlow : (F x - ε) / C ≤ f n y := by
      rw [div_le_iff₀ hCpos]
      linarith [hxclose.1, hr.1]
    have hmain : (F x - ε) / C - ε < F y := by linarith [hyclose.2]
    have htarget : 3 * F x / (4 * C) ≤ (F x - ε) / C - ε := by
      field_simp [ε, hCpos.ne']
      nlinarith [hFx, hCpos, hεC]
    linarith
  · have hhigh : f n y < C * (F x + ε) := by
      have := mul_lt_mul_of_pos_left hxclose.2 hCpos
      linarith [hr.2]
    have hmain : F y < C * (F x + ε) + ε := by linarith [hyclose.1]
    have htarget : C * (F x + ε) + ε < 3 * C * F x / 2 := by
      dsimp only [ε]
      field_simp
      nlinarith [hCpos, hFx, hC]
    linarith


theorem eventually_abs_sub_lt_of_tendstoUniformlyOn
    {ι X : Type*} {l : Filter ι} {K : Set X} {F : X → ℝ} {f : ι → X → ℝ}
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ x ∈ K, |f n x - F x| < ε)
    {D : ι → Set X} (hD : ∀ᶠ n in l, D n ⊆ K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ x ∈ D n, |f n x - F x| < ε := by
  intro ε hε
  filter_upwards [hconv ε hε, hD] with n hn hDn x hx
  exact hn x (hDn hx)

theorem eventually_bounds_of_ratio_and_tendsto_at_center
    {ι X : Type*} {l : Filter ι} {F : X → ℝ} {f : ι → X → ℝ} {x : X} {C : ℝ}
    (hFx : 0 < F x) (hC : 1 ≤ C)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, |f n x - F x| < ε)
    {D : ι → Set X}
    (hratio : ∀ᶠ n in l, ∀ y ∈ D n, f n x ≤ C * f n y ∧ f n y ≤ C * f n x) :
    ∀ᶠ n in l, ∀ y ∈ D n, F x / (2 * C) < f n y ∧ f n y < C * (F x + 1) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let ε : ℝ := min (F x / 2) 1
  have hεpos : 0 < ε := lt_min (half_pos hFx) one_pos
  filter_upwards [hconv ε hεpos, hratio] with n hx hn
  have hx' := abs_lt.mp hx
  have hεlo : ε ≤ F x / 2 := min_le_left _ _
  have hεhi : ε ≤ 1 := min_le_right _ _
  have hxlo : F x / 2 < f n x := by linarith [hx'.1]
  have hxhi : f n x < F x + 1 := by linarith [hx'.2]
  intro y hy
  have hratio' := hn y hy
  constructor
  · have hlow : F x / (2 * C) < f n x / C := by
      field_simp
      nlinarith [hxlo]
    have hdiv : f n x / C ≤ f n y := by
      rw [div_le_iff₀ hCpos]
      simpa only [mul_comm] using hratio'.1
    linarith
  · have hhigh : f n y ≤ C * f n x := hratio'.2
    have hmul : C * f n x < C * (F x + 1) := mul_lt_mul_of_pos_left hxhi hCpos
    linarith

end DifferentialGeometry.Analysis
