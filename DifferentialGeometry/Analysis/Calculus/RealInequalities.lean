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
    {f : ℝ → ℝ} {d₀ Λ : ℝ} (hf0 : f 0 = d₀)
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

theorem eq_zero_of_hasDerivAt_neg {g : ℝ → ℝ} {t : ℝ}
    (h : ∀ s ∈ Set.Icc (min 0 t) (max 0 t), ∃ D < 0, HasDerivAt g D s) (he : g 0 = g t) :
    t = 0 := by
  have hm := strictAntiOn_Icc_of_exists_hasDerivAt_neg h
  have h0 : (0 : ℝ) ∈ Set.Icc (min 0 t) (max 0 t) := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Set.Icc (min 0 t) (max 0 t) := ⟨min_le_right _ _, le_max_right _ _⟩
  exact (hm.injOn h0 ht he).symm

theorem add_mem_Icc_min_max {a b s : ℝ}
    (hs : s ∈ Set.Icc (min 0 (b - a)) (max 0 (b - a))) :
    min a b ≤ a + s ∧ a + s ≤ max a b := by
  obtain ⟨h1, h2⟩ := hs
  constructor
  · rcases le_total a b with h | h
    · rw [min_eq_left h]
      rw [min_eq_left (by linarith : (0 : ℝ) ≤ b - a)] at h1
      linarith
    · rw [min_eq_right h]
      rw [min_eq_right (by linarith : b - a ≤ 0)] at h1
      linarith
  · rcases le_total a b with h | h
    · rw [max_eq_right h]
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ b - a)] at h2
      linarith
    · rw [max_eq_left h]
      rw [max_eq_left (by linarith : b - a ≤ 0)] at h2
      linarith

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

universe u

theorem inv_add_one_le_inv_of_le_div_one_add {εc eps : ℝ} (hεc : 0 < εc) (heps : 0 < eps)
    (h : eps ≤ εc / (1 + εc)) : εc⁻¹ + 1 ≤ eps⁻¹ := by
  have hpos : 0 < εc / (1 + εc) := div_pos hεc (by linarith)
  calc εc⁻¹ + 1 = (εc / (1 + εc))⁻¹ := by
        rw [inv_div, add_div, div_self hεc.ne', one_div, add_comm]
    _ ≤ eps⁻¹ := inv_anti₀ heps h

theorem exists_one_le_forall_le_of_finite {ι : Type u} [Finite ι] (f : ι → ℝ)
    (hf : ∀ i, 1 ≤ f i) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ i, f i ≤ Λ := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, le_rfl, fun i => (hι.false i).elim⟩
  · have : Fintype ι := Fintype.ofFinite ι
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    exact ⟨f j, hf j, fun i => hj i (Finset.mem_univ i)⟩

theorem lt_ofReal_div_of_ofReal_mul_lt {a b : ℝ} (ha : 0 < a) {d : ENNReal}
    (h : ENNReal.ofReal a * d < ENNReal.ofReal b) : d < ENNReal.ofReal (b / a) := by
  have hd : d ≠ ⊤ := by
    rintro rfl
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'] at h
    exact (not_top_lt h)
  rw [← ENNReal.ofReal_toReal hd, ← ENNReal.ofReal_mul ha.le] at h
  obtain ⟨h1, hb⟩ := (ENNReal.ofReal_lt_ofReal_iff').mp h
  rw [← ENNReal.ofReal_toReal hd]
  refine (ENNReal.ofReal_lt_ofReal_iff' ).mpr ⟨?_, div_pos hb ha⟩
  rw [lt_div_iff₀ ha]
  linarith

theorem exists_pos_le_and_le_inv_sq {R q : ℝ} (hR : 0 < R) (hq : 0 < q) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ q ≤ (ρ ^ 2)⁻¹ := by
  let ρ := min R (Real.sqrt q⁻¹)
  have hρ : 0 < ρ := lt_min hR (Real.sqrt_pos.mpr (inv_pos.mpr hq))
  have hsq : ρ ^ 2 ≤ q⁻¹ := by
    calc
      ρ ^ 2 ≤ (Real.sqrt q⁻¹) ^ 2 :=
        pow_le_pow_left₀ hρ.le (min_le_right _ _) 2
      _ = q⁻¹ := Real.sq_sqrt (inv_pos.mpr hq).le
  refine ⟨ρ, hρ, min_le_left _ _, ?_⟩
  simpa only [inv_inv] using inv_anti₀ (sq_pos_of_pos hρ) hsq

theorem iff_iff_iff_pos_iff_mul_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (Q : Prop) :
    ((Q ↔ 0 < a) ↔ (Q ↔ 0 < b)) ↔ 0 < a * b := by
  have key : ((Q ↔ 0 < a) ↔ (Q ↔ 0 < b)) ↔ (0 < a ↔ 0 < b) := by tauto
  rw [key]
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb' <;>
    simp [mul_pos_iff, ha', hb', not_lt.mpr ha'.le, not_lt.mpr hb'.le]

theorem nat_lt_three_pow (n : ℕ) : (n : ℝ) < (3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith

theorem exists_nat_pos_div_lt {T ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, 0 < N ∧ T / N < ρ := by
  refine ⟨⌈T / ρ⌉₊ + 1, Nat.succ_pos _, ?_⟩
  have hN : T / ρ < (⌈T / ρ⌉₊ + 1 : ℕ) := by
    push_cast
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hNpos : (0 : ℝ) < (⌈T / ρ⌉₊ + 1 : ℕ) := by positivity
  rw [div_lt_iff₀ hNpos]
  rw [div_lt_iff₀ hρ] at hN
  linarith

theorem sqrt_le_inv_sq_of_pow_four_mul_le {r X : ℝ}
    (hr : 0 < r) (hX : 0 ≤ X) (h : r ^ 4 * X ≤ 1) :
    Real.sqrt X ≤ 1 / r ^ 2 := by
  have hs : (r ^ 2 * Real.sqrt X) ^ 2 ≤ 1 := by
    rw [mul_pow, ← pow_mul, Real.sq_sqrt hX]
    exact h
  have hp : r ^ 2 * Real.sqrt X ≤ 1 := by
    nlinarith [Real.sqrt_nonneg X]
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  simpa only [mul_comm] using hp

theorem convex_combo_nonneg {s x y : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (1 - s) * x + s * y := by
  have ha := mul_nonneg (sub_nonneg.2 h1) hx
  have hb := mul_nonneg h0 hy
  exact add_nonneg ha hb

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
