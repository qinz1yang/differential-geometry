module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Real

theorem inv_sq_div_sqrt_two (a : ℝ) : ((a / Real.sqrt 2) ^ 2)⁻¹ = 2 * (a ^ 2)⁻¹ := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_div, div_eq_mul_inv]

theorem le_mul_of_min_le_and_mul_sq_le {rad r c q K : ℝ} (hrad : 0 < rad) (hc : 0 < c)
    (hq : 0 < q) (hlower : min rad (c / Real.sqrt q) ≤ r)
    (hscaled : q * rad ^ 2 ≤ K) :
    rad ≤ max 1 (Real.sqrt K / c) * r := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hcq : 0 < c / Real.sqrt q := div_pos hc hsq
  have hr : 0 < r := (lt_min hrad hcq).trans_le hlower
  rcases le_total rad (c / Real.sqrt q) with h | h
  · rw [min_eq_left h] at hlower
    calc rad ≤ r := hlower
      _ = 1 * r := (one_mul r).symm
      _ ≤ max 1 (Real.sqrt K / c) * r :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le
  · rw [min_eq_right h] at hlower
    have hroot : Real.sqrt q * rad ≤ Real.sqrt K := by
      have h1 : Real.sqrt (q * rad ^ 2) = Real.sqrt q * rad := by
        rw [Real.sqrt_mul hq.le, Real.sqrt_sq hrad.le]
      rw [← h1]
      exact Real.sqrt_le_sqrt hscaled
    have hrad' : rad ≤ Real.sqrt K / c * (c / Real.sqrt q) := by
      rw [div_mul_div_comm, mul_comm (Real.sqrt K) c, mul_div_mul_left _ _ hc.ne']
      exact (le_div_iff₀ hsq).mpr (by linarith [mul_comm (Real.sqrt q) rad])
    calc rad ≤ Real.sqrt K / c * (c / Real.sqrt q) := hrad'
      _ ≤ Real.sqrt K / c * r :=
        mul_le_mul_of_nonneg_left hlower (div_nonneg (Real.sqrt_nonneg K) hc.le)
      _ ≤ max 1 (Real.sqrt K / c) * r :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le

theorem neg_le_mul_iff_and_mul_le_zero_iff {lam : ℝ} (hlam : 0 < lam) (tau s : ℝ) :
    ((-tau ≤ s * lam ↔ -(tau * lam⁻¹) ≤ s) ∧ (s * lam ≤ 0 ↔ s ≤ 0)) ∧
    ((-tau < s * lam ↔ -(tau * lam⁻¹) < s) ∧ (s * lam < 0 ↔ s < 0)) := by
  have e : -(tau * lam⁻¹) * lam = -tau := by field_simp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← e]
    exact mul_le_mul_iff_of_pos_right hlam
  · constructor
    · intro h
      by_contra hc
      have := mul_pos (lt_of_not_ge hc) hlam
      linarith
    · intro h
      nlinarith
  · rw [← e]
    exact mul_lt_mul_iff_of_pos_right hlam
  · constructor
    · intro h
      by_contra hc
      have := mul_nonneg (le_of_not_gt hc) hlam.le
      linarith
    · intro h
      nlinarith

theorem guard_rescale {C C' r r' ν : ℝ} (hr : 0 < r) (hr' : 0 ≤ r') (hC' : 0 ≤ C')
    (hCC : C' * r ≤ C * r') (hν : C * ν ≤ r) : C' * ν ≤ r' := by
  rcases le_or_gt 0 ν with h0 | h0
  · have h1 : C' * r * ν ≤ C * r' * ν := mul_le_mul_of_nonneg_right hCC h0
    have h2 : C * ν * r' ≤ r * r' := mul_le_mul_of_nonneg_right hν hr'
    have h3 : C' * ν * r ≤ r' * r := by nlinarith
    exact le_of_mul_le_mul_right h3 hr
  · exact (mul_nonpos_of_nonneg_of_nonpos hC' h0.le).trans hr'

theorem mul_pow_le_mul_pow_of_le {m n : ℕ} (h : m ≤ n) :
    (5 / 6 : ℝ) * 3 ^ m ≤ (5 / 6 : ℝ) * 3 ^ n :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num)

theorem mul_max_le_iff_mul_max_div_le {A B X S c : ℝ} (hc : 0 < c) :
    A * max B (c * X) ≤ c * S ↔ A * max (B / c) X ≤ S := by
  have hmax : max B (c * X) = c * max (B / c) X := by
    rw [mul_max_of_nonneg _ _ hc.le, mul_div_cancel₀ B hc.ne']
  rw [hmax, mul_left_comm, mul_le_mul_iff_of_pos_left hc]

theorem two_mul_le_sq_half_add_one (x : ℝ) : 2 * x ≤ (x / 2 + 1) ^ 2 := by
  nlinarith [sq_nonneg (x / 2 - 1)]

theorem one_sub_inv_le_one_sub_inv_add (n N : ℕ) :
    1 - 1 / ((n : ℝ) + 2) ≤ 1 - 1 / (((n + N : ℕ) : ℝ) + 2) := by
  have : (n : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n N
  have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 2)
    (by linarith : (n : ℝ) + 2 ≤ ((n + N : ℕ) : ℝ) + 2)
  linarith

theorem inverse_root_gradient_bound_iff {R G C : ℝ} (hR : 0 < R) :
    1 / 2 * G / (R * Real.sqrt R) ≤ C ↔ G ≤ 2 * C * (R * Real.sqrt R) := by
  have hpos : 0 < R * Real.sqrt R := mul_pos hR (Real.sqrt_pos.2 hR)
  rw [div_le_iff₀ hpos]
  constructor <;> intro h <;> linarith

theorem recenterScale_bounds (A : ℝ) :
    A < max (A + 1) 3 ∧ 2 < max (A + 1) 3 := by
  constructor
  · linarith [le_max_left (A + 1) (3 : ℝ)]
  · linarith [le_max_right (A + 1) (3 : ℝ)]

theorem recenteredDepth_ge_half {Hd s B : ℝ} (hB : 0 ≤ B)
    (hs : -(Hd / 2) ≤ s) :
    B * Hd / 2 ≤ B * (Hd + s) := by
  nlinarith [mul_le_mul_of_nonneg_left hs hB]

theorem pairwise_nonneg_iff_two_smallest_sum_nonneg {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (0 ≤ a + b ∧ 0 ≤ a + c ∧ 0 ≤ b + c) ↔ 0 ≤ a + b := by
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, by linarith, by linarith⟩

theorem q_le_cg_mul {Q R Cg : ℝ} (hQ : Q ≤ R) (hR : 0 ≤ R) (hCg : 1 ≤ Cg) : Q ≤ Cg * R := by
  nlinarith

theorem scale_ratio {δ ρe ρT r R : ℝ} (hδ : 0 < δ) (hρe : 0 < ρe) (hr : 0 < r)
    (hnom : r < δ ^ 2 * ρe) (hpc : δ * ρe ≤ ρT) (hceil : R ≤ (ρT ^ 2)⁻¹) :
    R < δ ^ 2 * (r ^ 2)⁻¹ := by
  have hdp : 0 < δ * ρe := mul_pos hδ hρe
  have h1 : (ρT ^ 2)⁻¹ ≤ ((δ * ρe) ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos hdp 2) (pow_le_pow_left₀ hdp.le hpc 2)
  have h2 : ((δ ^ 2 * ρe) ^ 2)⁻¹ < (r ^ 2)⁻¹ :=
    inv_strictAnti₀ (pow_pos hr 2) (pow_lt_pow_left₀ hnom hr.le two_ne_zero)
  have h3 : ((δ * ρe) ^ 2)⁻¹ = δ ^ 2 * ((δ ^ 2 * ρe) ^ 2)⁻¹ := by
    field_simp
  have h4 : δ ^ 2 * ((δ ^ 2 * ρe) ^ 2)⁻¹ < δ ^ 2 * (r ^ 2)⁻¹ :=
    mul_lt_mul_of_pos_left h2 (pow_pos hδ 2)
  linarith

theorem mul_add_add_lt_of_lt_one_add_hundredth {s v E θ : ℝ} (hs : s < 101 / 100) (hv0 : 0 ≤ v)
    (hv : v < θ / 100) (hE : E < θ / 100) : s * v + E + v < θ := by
  have h := mul_le_mul_of_nonneg_right hs.le hv0
  nlinarith

end DifferentialGeometry.Analysis.Real
