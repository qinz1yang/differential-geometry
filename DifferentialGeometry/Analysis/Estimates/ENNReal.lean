module

public import DifferentialGeometry.Analysis.Calculus.ExpBounds
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Set Filter

open scoped ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Estimates

theorem exists_ofReal_mul_pow_le_mul_of_le_mul
    {ι : Type*} {A B R : ι → ℝ≥0∞} {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i)
    (hA : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, A i ≤ ENNReal.ofReal (x i * C) * B i)
    (hB : ∃ (D : ℝ) (e : ℕ), 0 ≤ D ∧
      ∀ i, B i ≤ ENNReal.ofReal (D * x i ^ e) * R i) :
    ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧
      ∀ i, A i ≤ ENNReal.ofReal (C * x i ^ e) * R i := by
  obtain ⟨C, hC, hA⟩ := hA
  obtain ⟨D, e, hD, hB⟩ := hB
  refine ⟨C * D, e + 1, mul_nonneg hC hD, fun i => ?_⟩
  calc
    A i ≤ ENNReal.ofReal (x i * C) * (ENNReal.ofReal (D * x i ^ e) * R i) :=
      (hA i).trans (mul_le_mul' le_rfl (hB i))
    _ = ENNReal.ofReal ((C * D) * x i ^ (e + 1)) * R i := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (hx i) hC)]
      congr 2
      rw [pow_succ]
      ring

theorem ofReal_pow_mul_lt_ofReal {C : ℝ} (hC : 1 ≤ C) (k : ℕ) {y : ℝ≥0∞} {z : ℝ}
    (h : y < ENNReal.ofReal z) :
    ENNReal.ofReal C ^ k * y < ENNReal.ofReal (C ^ k * z) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  rw [ENNReal.ofReal_mul (pow_nonneg hC0 k), ENNReal.ofReal_pow hC0]
  have h0 : ENNReal.ofReal C ^ k ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hC)).ne'
  have hinf : ENNReal.ofReal C ^ k ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have h' := ENNReal.mul_lt_mul_left h0 hinf h
  rwa [mul_comm y, mul_comm (ENNReal.ofReal z)] at h'

theorem le_add_of_uniform_left_lipschitz_of_terminal_approx {f : ℝ → ℝ≥0∞} {X : ℝ≥0∞} {t τ Λ : ℝ}
    (hΛ : 0 ≤ Λ)
    (hsm : ∀ t' ∈ Ico t τ, f t ≤ f t' + ENNReal.ofReal (Λ * (t' - t)))
    (hterm : ∀ δ : ℝ, 0 < δ → ∃ t' ∈ Ico t τ, f t' ≤ X + ENNReal.ofReal δ) :
    f t ≤ X + ENNReal.ofReal (Λ * (τ - t)) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨t', ht', hf⟩ := hterm ε (by exact_mod_cast hε)
  have hmono : ENNReal.ofReal (Λ * (t' - t)) ≤ ENNReal.ofReal (Λ * (τ - t)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith [ht'.2]) hΛ)
  calc f t ≤ f t' + ENNReal.ofReal (Λ * (t' - t)) := hsm t' ht'
    _ ≤ (X + ENNReal.ofReal ε) + ENNReal.ofReal (Λ * (τ - t)) := add_le_add hf hmono
    _ = X + ENNReal.ofReal (Λ * (τ - t)) + ε := by
      rw [ENNReal.ofReal_coe_nnreal]
      ring

theorem false_of_exists_ofReal_le_of_forall_lt {α : Type*} (cr : α → ENNReal) (vol : α → ℝ → ENNReal) (w : ℝ) (y : α)
    (hk : ∃ r : ℝ, 0 < r ∧ cr y = ENNReal.ofReal r ∧ ENNReal.ofReal (w * r ^ 3) ≤ vol y r)
    (hn : ∀ r : ℝ, 0 < r → cr y = ENNReal.ofReal r → vol y r < ENNReal.ofReal (w * r ^ 3)) : False := by
  obtain ⟨r, hr, hcr, hv⟩ := hk
  exact absurd (hn r hr hcr) (not_lt.mpr hv)

theorem ne_top_of_le_add_of_add_le {a b c d e : ℝ≥0∞} (hc : c ≠ ⊤) (he : e ≠ ⊤) (h1 : a ≤ b + c)
    (h2 : b + d ≤ e) : a ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨(ENNReal.add_ne_top.1 (ne_top_of_le_ne_top he h2)).1, hc⟩) h1

theorem add_ofReal_div_add (d : ENNReal) {a b r : ℝ}
    (ha : 0 ≤ a / r) (hb : 0 ≤ b / r) :
    (d + ENNReal.ofReal (a / r)) + ENNReal.ofReal (b / r) =
      d + ENNReal.ofReal ((a + b) / r) := by
  rw [add_assoc, ← ENNReal.ofReal_add ha hb, ← add_div]

theorem eventually_ne_top_of_add_ofReal_le {d : ℕ → ℝ≥0∞} {a b : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, d n + ENNReal.ofReal (a n) ≤ ENNReal.ofReal (b n)) :
    ∀ᶠ n in atTop, d n ≠ ⊤ :=
  h.mono fun _ hn => (ENNReal.add_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn)).1

theorem le_add_ofReal_div_of_le {x e : ℝ≥0∞} {a c s : ℝ} (hac : a ≤ c)
    (hx : x ≤ e + ENNReal.ofReal (a / s)) (hs : 0 ≤ s) : x ≤ e + ENNReal.ofReal (c / s) :=
  hx.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hac hs)))

theorem ofReal_mul_ofReal_cube (κ : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    ENNReal.ofReal κ * ENNReal.ofReal q ^ 3 = ENNReal.ofReal (κ * q ^ 3) := by
  rw [ENNReal.ofReal_mul' (pow_nonneg hq 3), ENNReal.ofReal_pow hq]

theorem iSup₂_exp_neg_div_two_mul_le_exp_of_lower_bound
    {ι : Type*} {p : ι → Prop} (A : ι → ℝ) {v C : ℝ} (hv : 0 < v)
    (h : ∀ i, p i → -(2 * C / 3) * v ^ 3 ≤ A i) :
    (⨆ i, ⨆ (_ : p i), ENNReal.ofReal (Real.exp (-A i / (2 * v) -
        (3 / 2 : ℝ) * Real.log (v ^ 2) - (3 / 2 : ℝ) * Real.log (4 * Real.pi)))) ≤
      ENNReal.ofReal (Real.exp (C * v ^ 2 / 3 - (3 / 2 : ℝ) * Real.log (v ^ 2) -
        (3 / 2 : ℝ) * Real.log (4 * Real.pi))) := by
  refine iSup_le fun i => iSup_le fun hi => ?_
  exact DifferentialGeometry.Analysis.Calculus.exp_neg_div_two_mul_le_exp_of_lower_bound hv (h i hi)

end Estimates
end Analysis
end DifferentialGeometry

end
