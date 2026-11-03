module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_sub_le_of_norm_deriv_le_rpow {f : ℝ → E} {T C r : ℝ}
    (hT : 0 ≤ T) (hr : -1 < r) (hf : ContinuousOn f (Icc 0 T))
    (hfd : DifferentiableOn ℝ f (Ioo 0 T))
    (hbound : ∀ᵐ s : ℝ, s ∈ Ioo 0 T → ‖deriv f s‖ ≤ C * s ^ r) :
    ‖f T - f 0‖ ≤ C * T ^ (r + 1) / (r + 1) := by
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le hT hf hfd hbound
    ((intervalIntegral.intervalIntegrable_rpow' hr).const_mul C)
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr),
    Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero] at h
  exact h.trans_eq (by ring)

theorem norm_sub_le_of_norm_deriv_sq_le_inv {f : ℝ → E} {T A : ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hf : ContinuousOn f (Icc 0 T))
    (hfd : DifferentiableOn ℝ f (Ioo 0 T))
    (hbound : ∀ s ∈ Ioo 0 T, ‖deriv f s‖ ^ 2 ≤ A / s) :
    ‖f T - f 0‖ ≤ 2 * Real.sqrt (A * T) := by
  have hb : ∀ᵐ s : ℝ, s ∈ Ioo 0 T →
      ‖deriv f s‖ ≤ Real.sqrt A * s ^ (-(1 / 2 : ℝ)) := by
    apply ae_of_all
    intro s hs
    calc
      ‖deriv f s‖ = Real.sqrt (‖deriv f s‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (A / s) := Real.sqrt_le_sqrt (hbound s hs)
      _ = Real.sqrt A * s ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_div hA, Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have h := norm_sub_le_of_norm_deriv_le_rpow hT (by norm_num : -1 < -(1 / 2 : ℝ)) hf hfd hb
  norm_num only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
  rw [← Real.sqrt_eq_rpow] at h
  exact h.trans_eq (by rw [Real.sqrt_mul hA]; ring)

theorem norm_sub_le_integral_norm_deriv_of_mem_Icc {f : ℝ → E} {a b x y : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hi : IntervalIntegrable (fun s => ‖deriv f s‖) volume a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f x - f y‖ ≤ ∫ s in a..b, ‖deriv f s‖ := by
  have hordered {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      ‖f v - f u‖ ≤ ∫ s in a..b, ‖deriv f s‖ := by
    have hint : IntervalIntegrable (fun s => ‖deriv f s‖) volume u v := by
      apply hi.mono_set
      rw [uIcc_of_le huv, uIcc_of_le (hu.1.trans hu.2)]
      exact Icc_subset_Icc hu.1 hv.2
    have h := norm_sub_le_integral_of_norm_deriv_le_of_le huv
      (hf.mono (Icc_subset_Icc hu.1 hv.2))
      (hfd.mono (Ioo_subset_Ioo hu.1 hv.2)) (ae_of_all _ (fun _ _ => le_rfl)) hint
    exact h.trans (intervalIntegral.integral_mono_interval hu.1 huv hv.2
      (ae_of_all _ (fun s => norm_nonneg (deriv f s))) hi)
  rcases le_total x y with hxy | hyx
  · rw [norm_sub_rev]
    exact hordered hx hy hxy
  · exact hordered hy hx hyx

theorem norm_sub_le_mul_integral_of_norm_deriv_le_mul {f : ℝ → E} {v : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hv : IntervalIntegrable v volume a b) (hvnn : ∀ x ∈ Ioo a b, 0 ≤ v x)
    (hC : 0 ≤ C) (h : ∀ x ∈ Ioo a b, ‖deriv f x‖ ≤ C * v x) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖f x - f y‖ ≤ C * ∫ s in a..b, v s := by
  intro x hx y hy
  have hnn : ∀ᵐ s ∂volume.restrict (Ioc a b), 0 ≤ C * v s := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun s hs => mul_nonneg hC (hvnn s hs)
  have hordered {u w : ℝ} (hu : u ∈ Icc a b) (hw : w ∈ Icc a b) (huw : u ≤ w) :
      ‖f w - f u‖ ≤ C * ∫ s in a..b, v s := by
    have hint : IntervalIntegrable (fun s => C * v s) volume a b := hv.const_mul C
    have hiuv : IntervalIntegrable (fun s => C * v s) volume u w := by
      apply hint.mono_set
      rw [uIcc_of_le huw, uIcc_of_le hab]
      exact Icc_subset_Icc hu.1 hw.2
    have hmain := norm_sub_le_integral_of_norm_deriv_le_of_le huw
      (hf.mono (Icc_subset_Icc hu.1 hw.2))
      (hfd.mono (Ioo_subset_Ioo hu.1 hw.2))
      (ae_of_all _ (fun s hs => by
        have hs' : s ∈ Ioo a b := ⟨hu.1.trans_lt hs.1, hs.2.trans_le hw.2⟩
        exact h s hs'))
      hiuv
    have hmono : (∫ s in u..w, C * v s) ≤ ∫ s in a..b, C * v s :=
      intervalIntegral.integral_mono_interval hu.1 huw hw.2 hnn hint
    calc ‖f w - f u‖ ≤ ∫ s in u..w, C * v s := hmain
      _ ≤ ∫ s in a..b, C * v s := hmono
      _ = C * ∫ s in a..b, v s := by rw [intervalIntegral.integral_const_mul]
  rcases le_total x y with hxy | hyx
  · rw [norm_sub_rev]
    exact hordered hx hy hxy
  · exact hordered hy hx hyx

theorem abs_sub_le_mul_integral_of_abs_deriv_le_mul {f v : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hv : IntervalIntegrable v volume a b) (hvnn : ∀ x ∈ Ioo a b, 0 ≤ v x)
    (hC : 0 ≤ C) (h : ∀ x ∈ Ioo a b, |deriv f x| ≤ C * v x)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ C * ∫ s in a..b, v s := by
  have hmain := norm_sub_le_mul_integral_of_norm_deriv_le_mul
    (f := f) (v := v) hab hf hfd hv hvnn hC
    (fun x hx => by simpa only [Real.norm_eq_abs] using h x hx)
  simpa only [Real.norm_eq_abs] using hmain x hx y hy

theorem norm_sub_le_of_norm_deriv_le_sqrt_div {f : ℝ → E} {s u C K : ℝ}
    (_hsu : s ≤ u) (_hC : 0 ≤ C) (hK : 0 ≤ K)
    (hf : ContinuousOn f (Icc s u)) (hfd : DifferentiableOn ℝ f (Ioo s u))
    (h : ∀ t ∈ Ioo s u, ‖deriv f t‖ ≤ C * Real.sqrt (K / (t - s))) :
    ∀ t ∈ Icc s u, ‖f t - f s‖ ≤ 2 * C * Real.sqrt (K * (t - s)) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hst
  · simp
  let g : ℝ → E := fun τ => f (s + τ)
  have hT : 0 ≤ t - s := sub_nonneg.mpr ht.1
  have hgcont : ContinuousOn g (Icc 0 (t - s)) := by
    have h1 : ContinuousOn (fun τ : ℝ => s + τ) (Icc 0 (t - s)) :=
      (continuous_const.add continuous_id).continuousOn
    apply hf.comp h1
    intro τ hτ
    exact ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩
  have hgdiff : DifferentiableOn ℝ g (Ioo 0 (t - s)) := by
    intro τ hτ
    have hτ' : s + τ ∈ Ioo s u := ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩
    have hd : DifferentiableAt ℝ f (s + τ) :=
      (hfd (s + τ) hτ').differentiableAt (Ioo_mem_nhds hτ'.1 hτ'.2)
    exact (hd.comp τ ((differentiableAt_const s).add differentiableAt_id)).differentiableWithinAt
  have hbound : ∀ᵐ τ : ℝ, τ ∈ Ioo 0 (t - s) →
      ‖deriv g τ‖ ≤ (C * Real.sqrt K) * τ ^ (-(1 / 2 : ℝ)) := by
    apply ae_of_all
    intro τ hτ
    have hτ' : s + τ ∈ Ioo s u := ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩
    have hbase := h (s + τ) hτ'
    have hderiv : deriv g τ = deriv f (s + τ) := by
      simpa only [g] using deriv_comp_const_add f s τ
    rw [hderiv]
    rw [show s + τ - s = τ by ring] at hbase
    have hsqrt : Real.sqrt (K / τ) = Real.sqrt K * τ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div hK, Real.rpow_neg hτ.1.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    rw [hsqrt] at hbase
    calc ‖deriv f (s + τ)‖ ≤ C * (Real.sqrt K * τ ^ (-(1 / 2 : ℝ))) := hbase
      _ = (C * Real.sqrt K) * τ ^ (-(1 / 2 : ℝ)) := by ring
  have hmain := norm_sub_le_of_norm_deriv_le_rpow (f := g) (T := t - s)
    (C := C * Real.sqrt K) (r := -(1 / 2 : ℝ)) hT (by norm_num) hgcont hgdiff hbound
  norm_num only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hmain
  rw [← Real.sqrt_eq_rpow] at hmain
  have hsqrtK : Real.sqrt (K * (t - s)) = Real.sqrt K * Real.sqrt (t - s) :=
    Real.sqrt_mul hK (t - s)
  rw [hsqrtK]
  have hcoef : C * Real.sqrt K * Real.sqrt (t - s) / (1 / 2) =
      2 * C * Real.sqrt K * Real.sqrt (t - s) := by ring
  rw [hcoef] at hmain
  have hmain' : ‖g (t - s) - g 0‖ ≤
      2 * C * (Real.sqrt K * Real.sqrt (t - s)) := by
    calc ‖g (t - s) - g 0‖ ≤ 2 * C * Real.sqrt K * Real.sqrt (t - s) := hmain
      _ = 2 * C * (Real.sqrt K * Real.sqrt (t - s)) := by ring
  calc ‖f t - f s‖ = ‖g (t - s) - g 0‖ := by
        dsimp only [g]
        rw [add_zero, show s + (t - s) = t by ring]
    _ ≤ 2 * C * (Real.sqrt K * Real.sqrt (t - s)) := hmain'

theorem exists_integral_sqrt_mul_ge_of_lipschitz_of_peak {f g : ℝ → ℝ} {p q C κ l : ℝ}
    (hpq : p ≤ q) (hC : 0 ≤ C) (_hκ : 0 ≤ κ) (hl : 0 ≤ l)
    (hf : ContinuousOn f (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hgnn : ∀ x ∈ Icc p q, 0 ≤ g x)
    (hlip : ∀ x ∈ Icc p q, f p - C * ∫ z in p..x, g z ≤ f x)
    (hlq : l ≤ ∫ z in p..q, g z)
    (hpeak : κ ^ 2 + C * l ≤ f p) :
    ∃ v ∈ Icc p q, (∫ z in p..v, g z) = l ∧
      κ * l ≤ ∫ z in p..v, Real.sqrt (f z) * g z := by
  have hgi : IntervalIntegrable g volume p q := hg.intervalIntegrable_of_Icc hpq
  have hprim : ContinuousOn (fun x => ∫ z in p..x, g z) (Icc p q) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (f := g) hgi (left_mem_uIcc (a := p) (b := q))
    simpa only [uIcc_of_le hpq] using h
  have himage : l ∈ (fun x => ∫ z in p..x, g z) '' Icc p q := by
    apply intermediate_value_Icc hpq hprim
    exact ⟨by simpa using hl, hlq⟩
  obtain ⟨v, hv, hveq⟩ := himage
  change (∫ x in p..v, g x) = l at hveq
  refine ⟨v, hv, hveq, ?_⟩
  have hle_integral (x : ℝ) (hx : x ∈ Icc p v) : (∫ z in p..x, g z) ≤ l := by
    have hnn : ∀ᵐ z ∂volume.restrict (Ioc p v), 0 ≤ g z := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact ae_of_all _ fun z hz =>
        hgnn z (Icc_subset_Icc le_rfl hv.2 (Ioo_subset_Icc_self hz))
    have hgipv : IntervalIntegrable g volume p v :=
      (hg.mono (Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv.1
    have hmono : (∫ z in p..x, g z) ≤ ∫ z in p..v, g z :=
      intervalIntegral.integral_mono_interval (le_refl p) hx.1 hx.2 hnn hgipv
    exact hmono.trans_eq hveq
  have hfz (z : ℝ) (hz : z ∈ Icc p v) : κ ≤ Real.sqrt (f z) := by
    have hzq : z ∈ Icc p q := Icc_subset_Icc le_rfl hv.2 hz
    have hInt : C * (∫ w in p..z, g w) ≤ C * l :=
      mul_le_mul_of_nonneg_left (hle_integral z hz) hC
    have hsq : κ ^ 2 ≤ f z := by linarith [hlip z hzq, hpeak]
    exact Real.le_sqrt_of_sq_le hsq
  have hgs : ContinuousOn g (Icc p v) := hg.mono (Icc_subset_Icc le_rfl hv.2)
  have hfs : ContinuousOn (fun z => Real.sqrt (f z)) (Icc p v) :=
    (hf.mono (Icc_subset_Icc le_rfl hv.2)).sqrt
  have hint_k : IntervalIntegrable (fun z => κ * g z) volume p v :=
    (continuousOn_const.mul hgs).intervalIntegrable_of_Icc hv.1
  have hint_s : IntervalIntegrable (fun z => Real.sqrt (f z) * g z) volume p v :=
    (hfs.mul hgs).intervalIntegrable_of_Icc hv.1
  have hmono : (∫ z in p..v, κ * g z) ≤ ∫ z in p..v, Real.sqrt (f z) * g z := by
    apply intervalIntegral.integral_mono_on hv.1 hint_k hint_s
    intro z hz
    exact mul_le_mul_of_nonneg_right (hfz z hz)
      (hgnn z (Icc_subset_Icc le_rfl hv.2 hz))
  rw [intervalIntegral.integral_const_mul, hveq] at hmono
  exact hmono

theorem exists_integral_sqrt_ge_of_lipschitz_of_peak {f : ℝ → ℝ} {p q C κ l : ℝ}
    (hpq : p ≤ q) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hl : 0 ≤ l) (hlq : l ≤ q - p)
    (hf : ContinuousOn f (Icc p q)) (_hfnn : ∀ x ∈ Icc p q, 0 ≤ f x)
    (hlip : ∀ x ∈ Icc p q, f p - C * (x - p) ≤ f x)
    (hpeak : κ ^ 2 + C * l ≤ f p) :
    ∃ v ∈ Icc p q, v - p = l ∧ κ * l ≤ ∫ x in p..v, Real.sqrt (f x) := by
  have hlq' : l ≤ ∫ z in p..q, (1 : ℝ) := by simpa using hlq
  have hlip' : ∀ x ∈ Icc p q, f p - C * ∫ z in p..x, (1 : ℝ) ≤ f x := by
    intro x hx
    simpa using hlip x hx
  obtain ⟨v, hv, hveq, hbound⟩ := exists_integral_sqrt_mul_ge_of_lipschitz_of_peak
    (f := f) (g := fun _ : ℝ => (1 : ℝ)) hpq hC hκ hl hf continuousOn_const
    (fun _ _ => zero_le_one) hlip' hlq' hpeak
  refine ⟨v, hv, ?_, ?_⟩
  · simpa using hveq
  · simpa using hbound

end DifferentialGeometry.Analysis
