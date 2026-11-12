module

public import DifferentialGeometry.Analysis.Asymptotics.SelectionScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PinchingDatum

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.RicciFlow.Perelman

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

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

theorem half_le_age_ratio {a₀ s t Q B : ℝ} (has : 0 < a₀ + s) (hQ : 0 < Q)
    (hB : 2 * B ≤ (a₀ + s) * Q) (ht : s - B / Q ≤ t) :
    1 / 2 ≤ (a₀ + t) / (a₀ + s) := by
  rw [le_div_iff₀ has]
  have hBQ : B / Q ≤ (a₀ + s) / 2 := by
    rw [div_le_iff₀ hQ]
    linarith
  linarith

theorem AdmissiblePinchingFunction.two_mul_add {Phi : ℝ → ℝ}
    (hPhi : AdmissiblePinchingFunction Phi) :
    AdmissiblePinchingFunction (fun s => 2 * Phi s + 2 * Phi 0) := by
  have h2 : AdmissiblePinchingFunction (fun s => 2 * Phi s) :=
    { contDiff := ContDiff.mul contDiff_const hPhi.contDiff
      pos := fun s => by have := hPhi.pos s; positivity
      mono := fun a b hab => by
        have := hPhi.mono hab
        dsimp only
        linarith
      quotientAntitoneOn := by
        intro a ha b hb hab
        have h1 := hPhi.quotientAntitoneOn ha hb hab
        dsimp only at h1 ⊢
        rw [mul_div_assoc, mul_div_assoc]
        linarith
      quotientTendsto := by
        have heq : (fun s : ℝ => 2 * Phi s / s) = fun s : ℝ => 2 * (Phi s / s) := by
          funext s
          rw [mul_div_assoc]
        rw [heq]
        simpa using hPhi.quotientTendsto.const_mul 2 }
  exact h2.add_const (by have := hPhi.pos 0; positivity)

theorem rescalePinchingFunction_le_of_half_le {Phi : ℝ → ℝ}
    (hPhi : AdmissiblePinchingFunction Phi) {lam : ℝ} (hlam : 1 / 2 ≤ lam) (u : ℝ) :
    rescalePinchingFunction lam Phi u ≤ 2 * Phi u + 2 * Phi 0 := by
  have hp0 := hPhi.pos 0
  have hpu := hPhi.pos u
  rcases le_or_gt 1 lam with h1 | h1
  · have := hPhi.rescale_le h1 u
    linarith
  · have hlam0 : 0 < lam := by linarith
    have hinv : lam⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hlam0 (by norm_num)]
      linarith
    have hpl := hPhi.pos (lam * u)
    have hbound : Phi (lam * u) ≤ Phi u + Phi 0 := by
      rcases le_or_gt 0 u with hu | hu
      · have := hPhi.mono (show lam * u ≤ u by nlinarith)
        linarith
      · have := hPhi.mono (show lam * u ≤ 0 by nlinarith)
        linarith
    change lam⁻¹ * Phi (lam * u) ≤ _
    calc lam⁻¹ * Phi (lam * u) ≤ 2 * Phi (lam * u) :=
          mul_le_mul_of_nonneg_right hinv hpl.le
      _ ≤ 2 * Phi u + 2 * Phi 0 := by linarith

end DifferentialGeometry.RicciFlow.Surgery.Topology
