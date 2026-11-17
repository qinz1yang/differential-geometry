module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DifferentialGeometry.Analysis.Calculus.Asymptotics
public import DifferentialGeometry.Analysis.Calculus.SelectionScaling
public import DifferentialGeometry.Analysis.Calculus.TendstoAtTop

@[expose] public section

open Filter

namespace DifferentialGeometry.Analysis

theorem eventually_sub_const_div_le_of_tendsto_atTop
    {a u R : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hR : Tendsto R atTop atTop) (ha : ∀ n, a n = u n - r ^ 2) :
    ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, a n ≤ u n - c / R n := by
  intro c hc
  have hr2 : 0 < r ^ 2 := by positivity
  filter_upwards [hR.eventually_ge_atTop (c / r ^ 2), hR.eventually_gt_atTop 0] with n hge hn
  have hle : c / R n ≤ r ^ 2 := by
    rw [div_le_iff₀ hn]
    rw [div_le_iff₀ hr2] at hge
    nlinarith
  rw [ha n]
  linarith


theorem window_center_transport {f s t R : ℕ → ℝ}
    (hclose : ∀ n, s n - t n ≤ 1 / R n)
    (h : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, f n ≤ s n - T / R n) :
    ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, f n ≤ t n - T / R n := by
  exact DifferentialGeometry.Analysis.Calculus.eventually_le_sub_of_sub_le_inv
    (l := atTop) (Filter.Eventually.of_forall hclose) h

theorem eventually_t0k_le_window (T₀ c aSeed s R : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (h8 : ∀ k, T₀ k ≤ c k * aSeed k)
    (h16 : ∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, aSeed k ≤ s k - T / R k) :
    ∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, T₀ k / c k ≤ s k - T / R k := fun T hT =>
  (h16 T hT).mono fun k hk => (div_le_iff₀ (hc k)).2 <|
    (h8 k).trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hk (hc k).le)

theorem conj1_of_recent_ceiling (R S ρ2 : ℕ → ℝ) (K₀ : ℝ) (hK₀ : 0 ≤ K₀)
    (hρ1 : ∀ k, 1 ≤ ρ2 k) (hceil : ∀ k, R k ≤ K₀ * ρ2 k)
    (hrec : ∀ N : ℝ, ∀ᶠ k in atTop, N * ρ2 k ≤ S k) :
    ∀ C : ℝ, 0 ≤ C → ∀ᶠ k in atTop, 2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R k) < S k := by
  intro C hC
  refine (hrec (2 * (3 / ((1 : ℝ) / 100) ^ 2 + C * K₀) + 1)).mono fun k hk => ?_
  have hCR : C * R k ≤ C * K₀ * ρ2 k := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hceil k) hC
  have hρ0 : (0 : ℝ) ≤ C * K₀ := mul_nonneg hC hK₀
  have h3 : (3 / ((1 : ℝ) / 100) ^ 2) ≤ (3 / ((1 : ℝ) / 100) ^ 2) * ρ2 k := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hρ1 k) (by norm_num : (0 : ℝ) ≤ 3 / ((1 : ℝ) / 100) ^ 2)
  have hmax : max (3 / ((1 : ℝ) / 100) ^ 2) (C * R k) ≤
      (3 / ((1 : ℝ) / 100) ^ 2 + C * K₀) * ρ2 k := by
    have hρ : 0 ≤ ρ2 k := zero_le_one.trans (hρ1 k)
    refine max_le ?_ ?_
    · exact h3.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hρ0) hρ)
    · exact hCR.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / ((1 : ℝ) / 100) ^ 2)) hρ)
  nlinarith only [hk, hmax, hρ1 k]

theorem tendsto_coneScale_window {qk Qb d : ℕ → ℝ} {θa : ℝ} (hθa : 0 < θa)
    (hqk : Tendsto qk atTop atTop) (hQd : ∀ m, θa ≤ Qb m * d m) :
    Tendsto (fun m => qk m * Qb m * d m) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (hqk.atTop_mul_const hθa)
  filter_upwards [hqk.eventually_ge_atTop 0] with m hm
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hQd m) hm

theorem tendsto_margin_of_eventually_window {t s r Q : ℕ → ℝ}
    (hQ : ∀ᶠ n in atTop, 0 < Q n)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, t n - r n ^ 2 / 2 ≤ s n - T / Q n) :
    Tendsto (fun n => Q n * (s n - (t n - r n ^ 2 / 2))) atTop atTop :=
  (DifferentialGeometry.Analysis.tendsto_mul_margin_atTop_iff_forall_window
    (l := atTop) (t := t) (s := s) (r := r) (Q := Q) hQ).mpr hwin

theorem tendsto_margin_iff_window {t s r Q : ℕ → ℝ} (hQ : ∀ᶠ n in atTop, 0 < Q n) :
    Tendsto (fun n => Q n * (s n - (t n - r n ^ 2 / 2))) atTop atTop ↔
      ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, t n - r n ^ 2 / 2 ≤ s n - T / Q n :=
  ⟨(DifferentialGeometry.Analysis.tendsto_mul_margin_atTop_iff_forall_window
      (l := atTop) (t := t) (s := s) (r := r) (Q := Q) hQ).mp,
    tendsto_margin_of_eventually_window hQ⟩

theorem seed_half_le_sigma {Tn σ r R : ℕ → ℝ} (hRpos : ∀ n, 0 < R n)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, Tn n - r n ^ 2 / 2 ≤ σ n - T / R n) :
    ∀ᶠ n in atTop, Tn n - r n ^ 2 / 2 ≤ σ n := by
  filter_upwards [hwin 1 one_pos] with n hn
  have : 0 < 1 / R n := one_div_pos.mpr (hRpos n)
  linarith

theorem tendsto_age_mul_of_tendsto_time_mul {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {t Q : ℕ → ℝ}
    (hQ : ∀ n, 0 < Q n) (h : Tendsto (fun n => t n * Q n) atTop atTop) :
    Tendsto (fun n => (a₀ + t n) * Q n) atTop atTop := by
  have hpos : ∀ᶠ n in atTop, 0 ≤ t n := by
    filter_upwards [h.eventually_ge_atTop 0] with n hn
    by_contra hneg
    push Not at hneg
    nlinarith [hQ n]
  have ht : Tendsto (fun n => max (t n) 0 * Q n) atTop atTop :=
    h.congr' (hpos.mono fun n hn => by
      change t n * Q n = max (t n) 0 * Q n
      rw [max_eq_left hn])
  have hg := DifferentialGeometry.Analysis.tendsto_age_mul_of_selection (a₀ := a₀) ha₀
    (t := fun n => max (t n) 0) (s := fun n => max (t n) 0) (r := fun _ => 0) (Q := Q)
    hQ (fun n => by rw [show (0 : ℝ) ^ 2 = 0 by norm_num]; linarith)
    (fun n => by rw [show (0 : ℝ) ^ 2 = 0 by norm_num]; exact le_max_right _ _) ht
  exact hg.congr' (hpos.mono fun n hn => by
    change (a₀ + max (t n) 0) * Q n = (a₀ + t n) * Q n
    rw [max_eq_left hn])

theorem tendsto_selection_time_margin {T s r Q L : ℕ → ℝ} (hQ : ∀ n, 0 < Q n)
    (hsel : ∀ n, T n - r n ^ 2 / 2 ≤ s n - L n ^ 2 / Q n) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => Q n * (s n - (T n - r n ^ 2 / 2))) atTop atTop := by
  have hL2 : Tendsto (fun n => L n ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hL
  refine tendsto_atTop_mono (fun n => ?_) hL2
  have hq := hQ n
  have h : L n ^ 2 / Q n ≤ s n - (T n - r n ^ 2 / 2) := by linarith [hsel n]
  calc L n ^ 2 = Q n * (L n ^ 2 / Q n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hq.le

theorem exists_selection_margin_scale {R0 r : ℕ → ℝ} (hR0 : ∀ n, 0 < R0 n)
    (hr : ∀ n, 0 < r n) (hX : Tendsto (fun n => R0 n * r n ^ 2) atTop atTop) :
    ∃ L : ℕ → ℝ, Tendsto L atTop atTop ∧ ∀ᶠ n in atTop,
      2 * L n ^ 2 / R0 n ≤ r n ^ 2 / 2 ∧ 2 * L n / Real.sqrt (R0 n) ≤ r n / 2 := by
  refine ⟨fun n => Real.sqrt (Real.sqrt (R0 n * r n ^ 2)),
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hX), ?_⟩
  filter_upwards [hX.eventually_ge_atTop 256] with n hn
  set X := R0 n * r n ^ 2 with hXdef
  have hR := hR0 n
  have hrn := hr n
  have hX0 : 0 ≤ X := by positivity
  have hsX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0
  have hs16 : 16 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have ha0 : 0 ≤ Real.sqrt (Real.sqrt X) := Real.sqrt_nonneg _
  have haa : Real.sqrt (Real.sqrt X) * Real.sqrt (Real.sqrt X) = Real.sqrt X :=
    Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have ha4 : 4 ≤ Real.sqrt (Real.sqrt X) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hsR : 0 < Real.sqrt (R0 n) := Real.sqrt_pos.mpr hR
  have hsXr : Real.sqrt X = Real.sqrt (R0 n) * r n := by
    rw [hXdef, Real.sqrt_mul hR.le, Real.sqrt_sq hrn.le]
  constructor
  · rw [div_le_iff₀ hR]
    have h1 : 2 * Real.sqrt (Real.sqrt X) ^ 2 = 2 * Real.sqrt X := by rw [sq, haa]
    rw [h1]
    nlinarith
  · rw [div_le_iff₀ hsR]
    nlinarith

theorem tendsto_mul_time_of_window {t R a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hR : ∀ n, 0 < R n)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, a n ≤ t n - T / R n) :
    Tendsto (fun n => R n * t n) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hwin (max b 1) (lt_max_of_lt_right one_pos)] with n hn
  have h1 : max b 1 / R n ≤ t n := by linarith [ha n]
  have h2 : max b 1 ≤ t n * R n := (div_le_iff₀ (hR n)).mp h1
  exact (le_max_left b 1).trans (by rw [mul_comm]; exact h2)

theorem exists_window_start (s Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n) :
    ∃ a : ℕ → ℝ, (∀ n, a n < s n) ∧ Tendsto (fun n => Q n * (s n - a n)) atTop atTop := by
  refine ⟨fun n => s n - ((n : ℝ) + 1) / Q n, fun n => ?_, ?_⟩
  · have : 0 < ((n : ℝ) + 1) / Q n := div_pos (by positivity) (hQ n)
    linarith
  · have heq : (fun n : ℕ => Q n * (s n - (s n - ((n : ℝ) + 1) / Q n))) =
        fun n : ℕ => (n : ℝ) + 1 := by
      funext n
      have := (hQ n).ne'
      field_simp
      ring
    rw [heq]
    exact tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))

end Analysis

end DifferentialGeometry
