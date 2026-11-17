module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Calculus

theorem sub_div_max_le_of_two_mul_mul_max_mul_sub_le_one
    {a b Λ C θ t τ : ℝ} (ha : 0 < a) (hΛ : 0 < Λ) (hC : 0 < C)
    (_hθ : 0 ≤ θ)
    (hguard : 2 * C * Λ * max a (b / Λ) * (t - τ) ≤ 1)
    (hbud : 1 ≤ 2 * C * Λ * θ) :
    t - θ / max a (b / Λ) ≤ τ := by
  have hm : 0 < max a (b / Λ) := lt_of_lt_of_le ha (le_max_left _ _)
  have hfac : 0 < 2 * C * Λ := by positivity
  have hmain : max a (b / Λ) * (t - τ) ≤ θ := by
    have h1 : (2 * C * Λ) * (max a (b / Λ) * (t - τ)) ≤ (2 * C * Λ) * θ := by
      nlinarith
    exact le_of_mul_le_mul_left h1 hfac
  have hsub : t - τ ≤ θ / max a (b / Λ) := by
    rw [le_div_iff₀ hm]
    simpa [mul_comm] using hmain
  linarith

theorem mul_le_half_iff_of_le_quarter
    {f : ℝ → ℝ} {d₀ Λ : ℝ} (_hd₀ : 0 < d₀) (hf0 : f 0 = d₀)
    (hq : ∀ t, 0 < t → f t ≤ d₀ / 4) (hΛ : 0 ≤ Λ) :
    (∀ t, 0 ≤ t → Λ * f t ≤ 1 / 2) ↔ Λ * d₀ ≤ 1 / 2 := by
  constructor
  · intro h
    simpa [hf0] using h 0 le_rfl
  · intro h t ht
    rcases ht.eq_or_lt with ht0 | hpos
    · rw [← ht0, hf0]
      exact h
    · have hft : f t ≤ d₀ / 4 := hq t hpos
      have h1 : Λ * f t ≤ Λ * (d₀ / 4) := mul_le_mul_of_nonneg_left hft hΛ
      have h2 : Λ * (d₀ / 4) ≤ 1 / 2 := by
        nlinarith
      exact h1.trans h2

theorem le_four_mul_of_inv_max_sub_le
    {q Q R Rlast Δ : ℝ} {C : NNReal} (hq : 0 < q) (hqQ : q ≤ Q)
    (hRlast : Rlast ≤ 2 * Q)
    (hrec : |(max q R)⁻¹ - (max q Rlast)⁻¹| ≤ C * Δ)
    (htime : 4 * C * Δ * Q ≤ 1) : R ≤ 4 * Q := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have hinv : (2 * Q)⁻¹ ≤ (max q Rlast)⁻¹ :=
    inv_anti₀ (hq.trans_le (le_max_left _ _)) (max_le (by linarith) hRlast)
  have hhalf : C * Δ ≤ (4 * Q)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (by positivity : 0 < 4 * Q)).mpr
    nlinarith
  have htwo : (2 * Q)⁻¹ = 2 * (4 * Q)⁻¹ := by field_simp; ring
  have hlower : (4 * Q)⁻¹ ≤ (max q R)⁻¹ := by
    rw [htwo] at hinv
    linarith [(abs_le.mp hrec).1]
  exact (le_max_right _ _).trans
    ((inv_le_inv₀ (by positivity : 0 < 4 * Q) (hq.trans_le (le_max_left q R))).mp hlower)

theorem strictAntiOn_Icc_of_exists_hasDerivAt_neg {g : ℝ → ℝ} {a b : ℝ}
    (h : ∀ s ∈ Set.Icc a b, ∃ D < 0, HasDerivAt g D s) : StrictAntiOn g (Set.Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) (fun s hs => ?_) (fun s hs => ?_)
  · obtain ⟨D, -, hD⟩ := h s hs
    exact hD.continuousAt.continuousWithinAt
  · obtain ⟨D, hDn, hD⟩ := h s (interior_subset hs)
    rw [hD.deriv]
    exact hDn

theorem strictMonoOn_Icc_of_exists_hasDerivAt_pos {g : ℝ → ℝ} {a b : ℝ}
    (h : ∀ s ∈ Set.Icc a b, ∃ D, 0 < D ∧ HasDerivAt g D s) : StrictMonoOn g (Set.Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) (fun s hs => ?_) (fun s hs => ?_)
  · obtain ⟨D, -, hD⟩ := h s hs
    exact hD.continuousAt.continuousWithinAt
  · obtain ⟨D, hDn, hD⟩ := h s (interior_subset hs)
    rw [hD.deriv]
    exact hDn

theorem eq_zero_of_hasDerivAt_pos {g : ℝ → ℝ} {t : ℝ}
    (h : ∀ s ∈ Set.Icc (min 0 t) (max 0 t), ∃ D, 0 < D ∧ HasDerivAt g D s) (he : g 0 = g t) :
    t = 0 := by
  have hm := strictMonoOn_Icc_of_exists_hasDerivAt_pos h
  have h0 : (0 : ℝ) ∈ Set.Icc (min 0 t) (max 0 t) := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Set.Icc (min 0 t) (max 0 t) := ⟨min_le_right _ _, le_max_right _ _⟩
  exact (hm.injOn h0 ht he).symm

theorem eight_le_twentyFour_mul_integral_sinh_sq :
    (8 : ℝ) ≤ 24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 := by
  have hpow : (∫ t in (0 : ℝ)..1, t ^ 2) = 1 / 3 := by
    rw [integral_pow]
    norm_num
  have h13 : (1 / 3 : ℝ) ≤ ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 := by
    rw [← hpow]
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
    · exact (continuous_pow 2).intervalIntegrable 0 1
    · exact (Real.continuous_sinh.pow 2).intervalIntegrable 0 1
    · intro t ht
      exact pow_le_pow_left₀ ht.1 (Real.self_le_sinh_iff.mpr ht.1) 2
  linarith [h13]

end DifferentialGeometry.Analysis.Calculus

namespace Real

theorem sqrt_mul_exp_neg_le_exp_neg_half (x : ℝ) :
    Real.sqrt x * Real.exp (-x) ≤ Real.exp (-x / 2) := by
  have hx : x ≤ Real.exp x :=
    (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)).trans
      (Real.add_one_le_exp x)
  calc
    Real.sqrt x * Real.exp (-x) ≤ Real.sqrt (Real.exp x) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx) (Real.exp_nonneg _)
    _ = Real.exp (x / 2) * Real.exp (-x) := by rw [← Real.exp_half x]
    _ = Real.exp (-x / 2) := by rw [← Real.exp_add]; congr 1; ring

instance fact_neg_two_lt_two : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

end Real

namespace Real

instance fact_neg_one_lt_one : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩

end Real

namespace Set

theorem sub_mem_Ioo_zero_one_of_mem {b y : ℝ} (hy : y ∈ Ioo b (b + 1)) : y - b ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hy.1], by linarith [hy.2]⟩

end Set
