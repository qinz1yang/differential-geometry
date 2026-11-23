module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DifferentialGeometry.Analysis.Estimates

open scoped NNReal

theorem le_mul_of_inv_sq_and_two_mul_sq_le {Q r δ ρ Cb s : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hQ : Q ≤ (r ^ 2)⁻¹) (hδρ : δ * ρ ≤ r)
    (hCb : 2 * δ ^ 2 ≤ Cb) (hs : (2 * (δ ^ 2 * ρ) ^ 2)⁻¹ < s) : Q ≤ Cb * s := by
  have hpos : 0 < 2 * (δ ^ 2 * ρ) ^ 2 := by positivity
  have h1 : 1 ≤ s * (2 * (δ ^ 2 * ρ) ^ 2) := by
    have h := mul_lt_mul_of_pos_right hs hpos
    rw [inv_mul_cancel₀ hpos.ne'] at h
    linarith
  have hs0 : 0 < s := by
    by_contra hneg
    have hneg' := not_lt.mp hneg
    nlinarith
  have hδρ2 : (δ * ρ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hδρ 2
  have hA : 2 * δ ^ 2 * (s * r ^ 2) ≤ Cb * (s * r ^ 2) :=
    mul_le_mul_of_nonneg_right hCb (by positivity)
  have hB : 2 * δ ^ 2 * s * (δ * ρ) ^ 2 ≤ 2 * δ ^ 2 * s * r ^ 2 :=
    mul_le_mul_of_nonneg_left hδρ2 (by positivity)
  have hr2 : 0 < r ^ 2 := by positivity
  have hmain : 1 / r ^ 2 ≤ Cb * s := by
    rw [div_le_iff₀ hr2]
    nlinarith
  rw [one_div] at hmain
  exact hQ.trans hmain

theorem le_three_mul_of_normalized_window {h Tno c Tn σ L R τ : ℝ} (hc : 0 < c)
    (hcT : c * Tn = Tno) (h2c : 2 * c < Tno) (hT1 : 1 ≤ Tno) (hσ : Tn - 1 / 2 ≤ σ - L / R)
    (hh : h ≤ Tno + 1) (hτ : c * (σ - L / R) ≤ τ) : h ≤ 3 * τ := by
  have h1 : c * (Tn - 1 / 2) ≤ c * (σ - L / R) := mul_le_mul_of_nonneg_left hσ hc.le
  have h2 : c * (Tn - 1 / 2) = Tno - c / 2 := by
    rw [mul_sub, hcT]
    ring
  linarith

theorem exists_two_step_contraction_undershoot {δ ρ₀ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hρ : 0 < ρ₀) : ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ ≤ ρ₁ ∧ ρ₁ ≤ ρ₀ ∧ δ * ρ₀ ≤ ρ₁ ∧
      δ * ρ₁ ≤ ρ₂ ∧ ρ₂ < δ * ρ₀ := by
  have h := mul_pos hδ0 hρ
  refine ⟨δ * ρ₀, δ * (δ * ρ₀), mul_pos hδ0 h, ?_, ?_, le_rfl, le_rfl, ?_⟩ <;> nlinarith

theorem abs_le_of_differential_clause {V : Type*} (q : V → ℝ) (f h : V → ℝ) {θ C : ℝ}
    (hq : ∀ u, 0 ≤ q u) (hdiff : ∃ θ' < θ, ∀ u, |f u - h u| ≤ θ' * q u)
    (hh : ∀ u, |h u| ≤ C * q u) (u : V) : |f u| ≤ (C + θ) * q u := by
  obtain ⟨θ', hθ', hle⟩ := hdiff
  have h1 : |f u| ≤ |f u - h u| + |h u| := by
    have := abs_add_le (f u - h u) (h u)
    rwa [sub_add_cancel] at this
  have h2 : θ' * q u ≤ θ * q u := mul_le_mul_of_nonneg_right hθ'.le (hq u)
  calc |f u| ≤ |f u - h u| + |h u| := h1
    _ ≤ θ' * q u + C * q u := add_le_add (hle u) (hh u)
    _ ≤ (C + θ) * q u := by linarith

theorem sqrt_mul_sqrt_lt_of_lt_div {Q a t : ℝ} (hQ : 0 ≤ Q) (ha : 0 < a) (ht : 0 < t)
    (h : Q < a ^ 2 / t) : Real.sqrt Q * Real.sqrt t < a := by
  rw [← Real.sqrt_mul hQ, Real.sqrt_lt' ha]
  exact (lt_div_iff₀ ht).mp h

theorem le_add_coe_mul_sq {C C' : ℝ≥0} {a b : ℝ} (h : a ≤ (C : ℝ) * b ^ 2) :
    a ≤ ((C + C' : ℝ≥0) : ℝ) * b ^ 2 := by
  have hb := sq_nonneg b
  have hC := C'.coe_nonneg
  push_cast
  nlinarith

theorem le_add_coe_mul_sq' {C C' : ℝ≥0} {a b : ℝ} (h : a ≤ (C' : ℝ) * b ^ 2) :
    a ≤ ((C + C' : ℝ≥0) : ℝ) * b ^ 2 := by
  have hb := sq_nonneg b
  have hC := C.coe_nonneg
  push_cast
  nlinarith

theorem abs_le_max_one_coe_mul_sq {d R : ℝ} {C : ℝ≥0} (h : |d| ≤ C * R ^ 2) :
    |d| ≤ ((max C 1 : ℝ≥0) : ℝ) * R ^ 2 :=
  h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C 1) (sq_nonneg R))

theorem le_two_mul_coe_mul_sq {C : ℝ≥0} {a b : ℝ} (h : a ≤ (C : ℝ) * b ^ 2) :
    a ≤ ((2 * C : ℝ≥0) : ℝ) * b ^ 2 := by
  have hb := sq_nonneg b
  have hC := C.coe_nonneg
  push_cast
  nlinarith

theorem le_two_mul_of_abs_inv_max_sub_le {M R Rt Δ : ℝ} {C : ℝ≥0} (hM : 0 < M)
    (hRt : Rt ≤ M) (hrec : |(max M R)⁻¹ - (max M Rt)⁻¹| ≤ C * Δ)
    (htime : C * M * Δ ≤ 1 / 2) : R ≤ 2 * M := by
  rw [max_eq_left hRt] at hrec
  have hlow := (abs_le.mp hrec).1
  have hhalf : C * Δ ≤ (2 * M)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 2 * M)]
    nlinarith only [htime]
  have htwo : M⁻¹ = 2 * (2 * M)⁻¹ := by field_simp
  have hinv : (2 * M)⁻¹ ≤ (max M R)⁻¹ := by linarith only [hlow, hhalf, htwo]
  exact (le_max_right M R).trans
    ((inv_le_inv₀ (by positivity : 0 < 2 * M) (hM.trans_le (le_max_left M R))).mp hinv)

theorem rebase_lam_bound {A K Q R r₀ L : ℝ} (hA : 0 < A) (hK : 1 ≤ K) (hR : 0 < R)
    (hRQ : R ≤ Q) (hQK : Q ≤ K * R) (hL : 0 < L) (hr₀ : r₀ = L / (2 * Real.sqrt (2 * Q)))
    {N : ℕ} (hN : (N : ℝ) * r₀ ≤ 2 * (A / Real.sqrt R) + 2 * r₀) :
    (N : ℝ) * r₀ ≤ (2 * A * Real.sqrt K + L) / Real.sqrt Q := by
  have hQ : 0 < Q := hR.trans_le hRQ
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have h1 : A / Real.sqrt R ≤ A * Real.sqrt K / Real.sqrt Q := by
    rw [div_le_div_iff₀ hsR hsQ]
    have : Real.sqrt Q ≤ Real.sqrt K * Real.sqrt R := by
      rw [← Real.sqrt_mul (by linarith only [hK])]
      exact Real.sqrt_le_sqrt hQK
    exact (mul_le_mul_of_nonneg_left this hA.le).trans_eq
      (mul_assoc A (Real.sqrt K) (Real.sqrt R)).symm
  have h2 : 2 * r₀ ≤ L / Real.sqrt Q := by
    rw [hr₀]
    have h2Q : Real.sqrt Q ≤ Real.sqrt (2 * Q) :=
      Real.sqrt_le_sqrt (by linarith only [hQ])
    rw [show 2 * (L / (2 * Real.sqrt (2 * Q))) = L / Real.sqrt (2 * Q) by field_simp]
    exact div_le_div_of_nonneg_left hL.le hsQ h2Q
  calc (N : ℝ) * r₀ ≤ 2 * (A / Real.sqrt R) + 2 * r₀ := hN
    _ ≤ 2 * (A * Real.sqrt K / Real.sqrt Q) + L / Real.sqrt Q := by
      linarith only [h1, h2]
    _ = (2 * A * Real.sqrt K + L) / Real.sqrt Q := by ring

theorem natCast_add_one_le_add (n N : ℕ) : (n : ℝ) + 1 ≤ ((n + N : ℕ) : ℝ) + 1 := by
  have : (n : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n N
  linarith

theorem one_div_natCast_add_add_one_le (n N : ℕ) :
    1 / (((n + N : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
  one_div_le_one_div_of_le (by positivity) (natCast_add_one_le_add n N)

theorem natCast_add_one_mul_max_le_add (n N : ℕ) (q : ℝ) :
    ((n : ℝ) + 1) * max ((n : ℝ) + 1) q ≤
      (((n + N : ℕ) : ℝ) + 1) * max (((n + N : ℕ) : ℝ) + 1) q :=
  mul_le_mul (natCast_add_one_le_add n N) (max_le_max (natCast_add_one_le_add n N) le_rfl)
    ((by positivity : (0 : ℝ) ≤ (n : ℝ) + 1).trans (le_max_left _ _)) (by positivity)

theorem sqrt_le_two_mul_sqrt {u w : ℝ} (h : u ≤ 4 * w) : Real.sqrt u ≤ 2 * Real.sqrt w := by
  have h4 : Real.sqrt (4 * w) = 2 * Real.sqrt w := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [← h4]
  exact Real.sqrt_le_sqrt h

theorem one_le_mul_of_natCast_add_one_le_of_one_le (R a : ℕ → ℝ) (hR : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n)
    (ha : ∀ n, 1 ≤ a n) : ∀ n, 1 ≤ R n * a n := fun n => by
  have h1 := hR n
  have h2 := ha n
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

theorem div_pos_of_eq_div {a₀ : ℝ} {c a₀K : ℕ → ℝ} (ha₀ : 0 < a₀) (hc : ∀ n, 0 < c n)
    (h : ∀ n, a₀K n = a₀ / c n) : ∀ n, 0 < a₀K n :=
  fun n => (h n).symm ▸ div_pos ha₀ (hc n)

theorem max_one_mul_div_cancel {c a : ℝ} (hc : 0 < c) (h1 : 1 ≤ a) :
    max 1 (c * a / c) = a := by
  have h : c * a / c = a := by field_simp
  rw [h]
  exact max_eq_right h1

theorem sub_mul_le_of_le_of_nonneg {M t a b c : ℝ} (hM : 0 ≤ M)
    (h : (t - a) * M ≤ c) (hab : a ≤ b) : (t - b) * M ≤ c :=
  (mul_le_mul_of_nonneg_right (sub_le_sub_left hab t) hM).trans h

end DifferentialGeometry.Analysis.Estimates
