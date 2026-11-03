module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

private lemma integral_one_sub_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a b : ℝ) :
    (∫ x in a..b, (1 - deriv f x)) = (b - a) - (f b - f a) := by
  have hderiv : IntervalIntegrable (deriv f) volume a b :=
    (hf.continuous_deriv (by simp)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hderiv,
    intervalIntegral.integral_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hf.differentiable (by simp) x).hasDerivAt) hderiv]
  simp


private theorem exists_smooth_velocity {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hmono : ∀ x, 0 ≤ deriv f x) (hlip : ∀ x, deriv f x ≤ 1)
    (hpos : ∀ x, 0 ≤ f x) {a b : ℝ} (hab : a < b) (hfit : f b < b - a) :
    ∃ δ : ℝ, 0 < δ ∧ 4 * δ < b - a ∧ ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∀ x, x ≤ a + δ → g x = 0) ∧
      (∀ x, b - δ ≤ x → g x = deriv f x) ∧
      (∫ x in a..b, g x = f b) := by
  have hderivf_cont : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hderivf : IntervalIntegrable (deriv f) volume a b :=
    hderivf_cont.intervalIntegrable _ _
  have hf_lip : LipschitzWith 1 f := by
    apply lipschitzWith_of_nnnorm_deriv_le (hf.differentiable (by simp))
    intro x
    rw [← NNReal.coe_le_coe]
    simp only [coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs,
      abs_of_nonneg (hmono x)]
    exact hlip x
  have hfmono : Monotone f :=
    monotone_of_deriv_nonneg (hf.differentiable (by simp)) hmono
  have hfle : ∀ x, a ≤ x → f x ≤ f a + (x - a) := by
    intro x hx
    have h := hf_lip.dist_le_mul x a
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hfmono hx)),
      abs_of_nonneg (sub_nonneg.mpr hx)] at h
    have h' : f x - f a ≤ x - a := by simpa using h
    linarith
  let C : ℝ := ∫ x in a..b, (1 - deriv f x)
  have hCeq : C = (b - a) - (f b - f a) := by
    dsimp only [C]
    exact integral_one_sub_deriv hf a b
  have hCgt : f a < C := by
    rw [hCeq]
    linarith
  let δ : ℝ := min ((C - f a) / 12) ((b - a) / 8)
  have hδpos : 0 < δ := by
    dsimp only [δ]
    exact lt_min (by linarith) (by linarith)
  have hδC : 6 * δ < C - f a := by
    have h := min_le_left ((C - f a) / 12) ((b - a) / 8)
    dsimp only [δ]
    nlinarith
  have hδb : 4 * δ < b - a := by
    have h := min_le_right ((C - f a) / 12) ((b - a) / 8)
    dsimp only [δ]
    nlinarith
  have hgap : a + 2 * δ < b - 2 * δ := by linarith
  let ψ : ℝ → ℝ := fun x => Real.smoothTransition ((x - (a + δ)) / δ)
  let χ : ℝ → ℝ := fun x => Real.smoothTransition (((b - δ) - x) / δ)
  let η : ℝ → ℝ := fun x => ψ x * χ x
  have hψ : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ)
  have hη : ContDiff ℝ ∞ η := hψ.mul hχ
  have hψmono : Monotone ψ := by
    intro x y hxy
    exact Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) hδpos.le)
  have hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := by
    intro x
    have hψx := hψ01 x
    have hχx := hχ01 x
    exact ⟨mul_nonneg hψx.1 hχx.1, by nlinarith⟩
  have hψzero : ∀ x, x ≤ a + δ → ψ x = 0 := by
    intro x hx
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδpos.le)
  have hψone : ∀ x, a + 2 * δ ≤ x → ψ x = 1 := by
    intro x hx
    exact Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hδpos).mpr (by linarith))
  have hχzero : ∀ x, b - δ ≤ x → χ x = 0 := by
    intro x hx
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδpos.le)
  have hχone : ∀ x, x ≤ b - 2 * δ → χ x = 1 := by
    intro x hx
    exact Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hδpos).mpr (by linarith))
  have hηzero_left : ∀ x, x ≤ a + δ → η x = 0 := by
    intro x hx
    simp only [η, hψzero x hx, zero_mul]
  have hηzero_right : ∀ x, b - δ ≤ x → η x = 0 := by
    intro x hx
    simp only [η, hχzero x hx, mul_zero]
  have hηone : ∀ x, a + 2 * δ ≤ x → x ≤ b - 2 * δ → η x = 1 := by
    intro x hx hx'
    simp only [η, hψone x hx, hχone x hx', one_mul]
  have hψderiv_nonneg : ∀ x, 0 ≤ deriv ψ x := fun x => hψmono.deriv_nonneg
  have hψ'_cont : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hψ' : IntervalIntegrable (deriv ψ) volume a b := hψ'_cont.intervalIntegrable _ _
  have hψf' : IntervalIntegrable (fun x => ψ x * deriv f x) volume a b :=
    (hψ.continuous.mul hderivf_cont).intervalIntegrable _ _
  have hψ'f : IntervalIntegrable (fun x => deriv ψ x * f x) volume a b :=
    (hψ'_cont.mul hf.continuous).intervalIntegrable _ _
  have hsum : IntervalIntegrable
      (fun x => deriv ψ x * f x + ψ x * deriv f x) volume a b := hψ'f.add hψf'
  have hIntOneSubEta : ∀ u v : ℝ,
      IntervalIntegrable (fun x => 1 - η x) volume u v := fun u v =>
    intervalIntegrable_const.sub (hη.continuous.intervalIntegrable u v)
  have hIntEtaCorr : ∀ u v : ℝ,
      IntervalIntegrable (fun x => η x * (1 - deriv f x)) volume u v := fun u v =>
    (hη.continuous.mul (continuous_const.sub hderivf_cont)).intervalIntegrable u v
  let N : ℝ := ∫ x in a..b, deriv ψ x * f x
  let D : ℝ := ∫ x in a..b, η x * (1 - deriv f x)
  have hDge : C - 4 * δ ≤ D := by
    have hpoint : ∀ x ∈ Icc a b,
        (1 - deriv f x) - (1 - η x) ≤ η x * (1 - deriv f x) := by
      intro x _
      nlinarith [hη01 x, hmono x, hlip x]
    have hInt : (∫ x in a..b, ((1 - deriv f x) - (1 - η x))) ≤ D := by
      refine intervalIntegral.integral_mono_on (μ := volume) (le_of_lt hab) ?_ ?_ hpoint
      · exact (intervalIntegrable_const.sub hderivf).sub (hIntOneSubEta a b)
      · exact hIntEtaCorr a b
    have hsplit : (∫ x in a..b, ((1 - deriv f x) - (1 - η x))) =
        C - ∫ x in a..b, (1 - η x) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub hderivf)
        (hIntOneSubEta a b)]
    have hEtaBound : (∫ x in a..b, (1 - η x)) ≤ 4 * δ := by
      have hleft : (∫ x in a..(a + 2 * δ), (1 - η x)) ≤ 2 * δ := by
        have hle := intervalIntegral.integral_mono_on (μ := volume)
          (show a ≤ a + 2 * δ by linarith) (hIntOneSubEta a (a + 2 * δ))
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a (a + 2 * δ))
          (fun x _ => by nlinarith [hη01 x])
        have hlen : (∫ x in a..(a + 2 * δ), (1 : ℝ)) = 2 * δ := by
          simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
          ring
        linarith
      have hright : (∫ x in (b - 2 * δ)..b, (1 - η x)) ≤ 2 * δ := by
        have hle := intervalIntegral.integral_mono_on (μ := volume)
          (show b - 2 * δ ≤ b by linarith) (hIntOneSubEta (b - 2 * δ) b)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (b - 2 * δ) b)
          (fun x _ => by nlinarith [hη01 x])
        have hlen : (∫ x in (b - 2 * δ)..b, (1 : ℝ)) = 2 * δ := by
          simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
          ring
        linarith
      have hmid : (∫ x in (a + 2 * δ)..(b - 2 * δ), (1 - η x)) = 0 := by
        have hzero : (∫ x in (a + 2 * δ)..(b - 2 * δ), (0 : ℝ)) = 0 := by simp
        rw [← hzero]
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hgap.le] at hx
        change 1 - η x = (fun _ : ℝ => (0 : ℝ)) x
        rw [hηone x hx.1 hx.2]
        ring
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hIntOneSubEta a (a + 2 * δ)) (hIntOneSubEta (a + 2 * δ) (b - 2 * δ))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hIntOneSubEta a (b - 2 * δ)) (hIntOneSubEta (b - 2 * δ) b)
      rw [hmid, add_zero] at h1
      rw [← h1] at h2
      linarith
    linarith
  have hDpos : 0 < D := by
    have hfa : 0 ≤ f a := hpos a
    have : C - 4 * δ > 0 := by linarith
    linarith
  let μ : ℝ := N / D
  have hNle : N ≤ f a + 2 * δ := by
    have hright : (∫ x in (a + 2 * δ)..b, deriv ψ x * f x) = 0 := by
      have hzero : (∫ x in (a + 2 * δ)..b, (0 : ℝ)) = 0 := by simp
      rw [← hzero]
      apply intervalIntegral.integral_congr_uIoo
      intro x hx
      rw [uIoo_of_le (by linarith)] at hx
      have hderiv0 : deriv ψ x = 0 := by
        have heq : ψ =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds hx.1] with y hy
          exact hψone y hy.le
        rw [heq.deriv_eq, deriv_const]
      change deriv ψ x * f x = 0
      rw [hderiv0, zero_mul]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume)
      ((hψ'_cont.mul hf.continuous).intervalIntegrable a (a + 2 * δ))
      ((hψ'_cont.mul hf.continuous).intervalIntegrable (a + 2 * δ) b)
    have hNsplit : N = (∫ x in a..(a + 2 * δ), deriv ψ x * f x) +
        ∫ x in (a + 2 * δ)..b, deriv ψ x * f x := by
      dsimp only [N]
      exact hsplit.symm
    rw [hNsplit, hright, add_zero]
    have hle := intervalIntegral.integral_mono_on (μ := volume)
      (show a ≤ a + 2 * δ by linarith)
      ((hψ'_cont.mul hf.continuous).intervalIntegrable a (a + 2 * δ))
      ((hψ'_cont.mul continuous_const).intervalIntegrable a (a + 2 * δ))
      (fun x hx => by
        have hfx : f x ≤ f a + 2 * δ := by
          have h := hfle x hx.1
          linarith [hx.2]
        exact mul_le_mul_of_nonneg_left hfx (hψderiv_nonneg x))
    have hIntψ' : (∫ x in a..(a + 2 * δ), deriv ψ x) = 1 := by
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := ψ) (f' := deriv ψ)
        (fun x _ => (hψ.differentiable (by simp) x).hasDerivAt)
        (hψ'_cont.intervalIntegrable a (a + 2 * δ))
      rw [hFTC, hψone (a + 2 * δ) le_rfl, hψzero a (by linarith)]
      ring
    have hconst : (∫ x in a..(a + 2 * δ),
        deriv ψ x * (f a + 2 * δ)) = f a + 2 * δ := by
      rw [intervalIntegral.integral_mul_const, hIntψ']
      ring
    have hle' : (∫ x in a..(a + 2 * δ), deriv ψ x * f x) ≤
        ∫ x in a..(a + 2 * δ), deriv ψ x * (f a + 2 * δ) := by
      simpa only [Pi.mul_apply] using hle
    linarith
  have hNnonneg : 0 ≤ N := by
    dsimp only [N]
    exact intervalIntegral.integral_nonneg_of_forall (le_of_lt hab) fun x =>
      mul_nonneg (hψderiv_nonneg x) (hpos x)
  have hNltD : N < D := by
    linarith
  have hμnonneg : 0 ≤ μ := div_nonneg hNnonneg hDpos.le
  have hμle : μ ≤ 1 := by
    dsimp only [μ]
    rw [div_le_one hDpos]
    exact hNltD.le
  let g : ℝ → ℝ := fun x => ψ x * deriv f x + μ * (η x * (1 - deriv f x))
  have hg : ContDiff ℝ ∞ g := by
    exact (hψ.mul (contDiff_infty_iff_deriv.mp hf).2).add
      (contDiff_const.mul (hη.mul (contDiff_const.sub (contDiff_infty_iff_deriv.mp hf).2)))
  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := by
    intro x
    have hψx := hψ01 x
    have hηx := hη01 x
    have hfx := hmono x
    have hfx1 := hlip x
    have hμ0 := hμnonneg
    have hμ1 := hμle
    constructor
    · dsimp only [g]
      exact add_nonneg (mul_nonneg hψx.1 (hmono x))
        (mul_nonneg hμ0 (mul_nonneg hηx.1 (by linarith)))
    · dsimp only [g]
      have hμη : μ * η x ≤ 1 := by
        calc μ * η x ≤ 1 * 1 := mul_le_mul hμ1 hηx.2 hηx.1 (by norm_num)
          _ = 1 := by ring
      have hcorr : μ * (η x * (1 - deriv f x)) ≤ 1 - deriv f x := by
        have hfac : 0 ≤ 1 - deriv f x := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hμη hfac]
      nlinarith [hψx, mul_le_mul_of_nonneg_left (hψx.2) hfx]
  have hgzero : ∀ x, x ≤ a + δ → g x = 0 := by
    intro x hx
    simp [g, hψzero x hx, hηzero_left x hx]
  have hgone : ∀ x, b - δ ≤ x → g x = deriv f x := by
    intro x hx
    dsimp only [g]
    rw [hηzero_right x hx, zero_mul, mul_zero, add_zero]
    rw [hψone x (by linarith)]
    ring
  have hInt_g : (∫ x in a..b, g x) = f b := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => ψ x * f x)
      (f' := fun x => deriv ψ x * f x + ψ x * deriv f x)
      (fun x _ => (hψ.differentiable (by simp) x).hasDerivAt.mul
        (hf.differentiable (by simp) x).hasDerivAt) hsum
    have hψa : ψ a = 0 := hψzero a (by linarith)
    have hψb : ψ b = 1 := hψone b (by linarith)
    have hsum_int : (∫ x in a..b, (deriv ψ x * f x + ψ x * deriv f x)) =
        N + ∫ x in a..b, ψ x * deriv f x := by
      dsimp only [N]
      simpa only [Pi.add_apply] using
        (intervalIntegral.integral_add hψ'f hψf')
    rw [hsum_int, hψb, hψa, one_mul, zero_mul, sub_zero] at hFTC
    have hpsiTail : (∫ x in a..b, ψ x * deriv f x) = f b - N := by linarith
    have hIntMuCorr : IntervalIntegrable
        (fun x => μ * (η x * (1 - deriv f x))) volume a b :=
      (hIntEtaCorr a b).const_mul μ
    have hgform : (∫ x in a..b, g x) =
        (∫ x in a..b, ψ x * deriv f x) + μ * D := by
      have hAdd : (∫ x in a..b, ψ x * deriv f x + μ * (η x * (1 - deriv f x))) =
          (∫ x in a..b, ψ x * deriv f x) +
            ∫ x in a..b, μ * (η x * (1 - deriv f x)) := by
        simpa only [Pi.add_apply] using intervalIntegral.integral_add hψf' hIntMuCorr
      dsimp only [g, D]
      rw [hAdd, intervalIntegral.integral_const_mul]
    rw [hgform, hpsiTail]
    dsimp only [μ]
    rw [div_mul_cancel₀ _ hDpos.ne']
    ring
  exact ⟨δ, hδpos, hδb, g, hg, hg01, hgzero, hgone, hInt_g⟩

theorem exists_contDiff_monotone_lipschitzWith_one_interpolating {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hmono : ∀ x, 0 ≤ deriv f x) (hlip : ∀ x, deriv f x ≤ 1)
    {a b : ℝ} (hab : a < b) (hpos : ∀ x, 0 ≤ f x) (hfit : f b < b - a) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ Monotone F ∧ LipschitzWith 1 F ∧
      (∀ x, x ≤ a → F x = 0) ∧ (∀ x, b ≤ x → F x = f x) ∧
      (∀ x, 0 ≤ deriv F x ∧ deriv F x ≤ 1) := by
  obtain ⟨δ, hδpos, hδb, g, hg, hg01, hgzero, hgone, hInt⟩ :=
    exists_smooth_velocity hf hmono hlip hpos hab hfit
  have hδlt : 2 * δ < b - a := by linarith
  let F : ℝ → ℝ := fun x =>
    if x ≤ a then 0 else if x ≤ b then ∫ t in a..x, g t else f x
  have hFb : F b = f b := by
    have hbnot : ¬ b ≤ a := not_le.mpr hab
    simp only [F, hbnot, le_rfl, ite_false, ite_true, hInt]
  have hFzeroOn : ∀ x, x < a + δ → F x = 0 := by
    intro x hx
    by_cases hxa : x ≤ a
    · simp only [F, hxa, ite_true]
    · have hxlt : a < x := lt_of_not_ge hxa
      have hxleb : x ≤ b := by linarith
      have hzero : (∫ t in a..x, g t) = 0 := by
        have hcongr : (∫ t in a..x, g t) = ∫ t in a..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hxlt.le] at ht
          exact hgzero t (ht.2.trans hx.le)
        simpa using hcongr
      simp only [F, hxa, hxleb, ite_false, ite_true, hzero]
  have hInt_g_x_b : ∀ x, b - δ ≤ x → x ≤ b →
      (∫ t in x..b, g t) = f b - f x := by
    intro x hx hxb
    have hcongr : (∫ t in x..b, g t) = ∫ t in x..b, deriv f t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hxb] at ht
      exact hgone t (hx.trans ht.1)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hf.differentiable (by simp) t).hasDerivAt)
      ((hf.continuous_deriv (by simp)).intervalIntegrable x b)]
  have hFtailOn : ∀ x, b - δ < x → F x = f x := by
    intro x hx
    by_cases hxb : x ≤ b
    · have hnota : ¬ x ≤ a := by linarith
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (μ := volume) (hg.continuous.intervalIntegrable a x)
        (hg.continuous.intervalIntegrable x b)
      have hbint := hInt_g_x_b x hx.le hxb
      simp only [F, hnota, hxb, ite_false, ite_true]
      linarith
    · have hxgt : b < x := lt_of_not_ge hxb
      have hnle : ¬ x ≤ a := by linarith
      simp only [F, hnle, hxb, ite_false]
  have hFint : ∀ x ∈ Ioo a b, F x = ∫ t in a..x, g t := by
    intro x hx
    simp only [F, (not_le.mpr hx.1), hx.2.le, ite_false, ite_true]
  have hIntCont : ContDiffOn ℝ ∞ (fun x => ∫ t in a..x, g t) (Ioo a b) := by
    apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mpr
    refine ⟨fun x _ => ?_, ?_⟩
    · have h := intervalIntegral.integral_hasDerivAt_right
        (hg.continuous.intervalIntegrable a x)
        (hg.continuous.measurable.aestronglyMeasurable.stronglyMeasurableAtFilter)
        hg.continuous.continuousAt
      exact h.differentiableAt.differentiableWithinAt
    · have hguniv : ContDiffOn ℝ ∞ g univ := contDiffOn_univ.mpr hg
      have hgOn : ContDiffOn ℝ ∞ g (Ioo a b) :=
        hguniv.mono (by intro x _; exact mem_univ x)
      refine hgOn.congr (fun x _ => ?_)
      have h := intervalIntegral.integral_hasDerivAt_right
        (hg.continuous.intervalIntegrable a x)
        (hg.continuous.measurable.aestronglyMeasurable.stronglyMeasurableAtFilter)
        hg.continuous.continuousAt
      exact h.deriv
  have hFcont : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x < a + δ
    · have heq : F =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact hFzeroOn y hy
      exact (contDiff_const.contDiffAt).congr_of_eventuallyEq heq
    · by_cases hx' : b - δ < x
      · have heq : F =ᶠ[𝓝 x] f := by
          filter_upwards [Ioi_mem_nhds hx'] with y hy
          exact hFtailOn y hy
        exact hf.contDiffAt.congr_of_eventuallyEq heq
      · have hxmid : x ∈ Ioo a b := ⟨by linarith, by linarith⟩
        have heq : F =ᶠ[𝓝 x] (fun y => ∫ t in a..y, g t) := by
          filter_upwards [isOpen_Ioo.mem_nhds hxmid] with y hy
          exact hFint y hy
        exact (hIntCont.contDiffAt (isOpen_Ioo.mem_nhds hxmid)).congr_of_eventuallyEq heq
  have hFderiv : ∀ x, 0 ≤ deriv F x ∧ deriv F x ≤ 1 := by
    intro x
    by_cases hx : x < a + δ
    · have heq : F =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact hFzeroOn y hy
      rw [heq.deriv_eq, deriv_const]
      norm_num
    · by_cases hx' : b - δ < x
      · have heq : F =ᶠ[𝓝 x] f := by
          filter_upwards [Ioi_mem_nhds hx'] with y hy
          exact hFtailOn y hy
        rw [heq.deriv_eq]
        exact ⟨hmono x, hlip x⟩
      · have hxmid : x ∈ Ioo a b := ⟨by linarith, by linarith⟩
        have heq : F =ᶠ[𝓝 x] (fun y => ∫ t in a..y, g t) := by
          filter_upwards [isOpen_Ioo.mem_nhds hxmid] with y hy
          exact hFint y hy
        rw [heq.deriv_eq]
        have h := intervalIntegral.integral_hasDerivAt_right
          (hg.continuous.intervalIntegrable a x)
          (hg.continuous.measurable.aestronglyMeasurable.stronglyMeasurableAtFilter)
          hg.continuous.continuousAt
        rw [h.deriv]
        exact hg01 x
  have hFmono : Monotone F :=
    monotone_of_deriv_nonneg (hFcont.differentiable (by simp)) fun x => (hFderiv x).1
  have hFlip : LipschitzWith 1 F := by
    apply lipschitzWith_of_nnnorm_deriv_le (hFcont.differentiable (by simp))
    intro x
    rw [← NNReal.coe_le_coe]
    simp only [coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs,
      abs_of_nonneg (hFderiv x).1]
    exact (hFderiv x).2
  refine ⟨F, hFcont, hFmono, hFlip, ?_, ?_, hFderiv⟩
  · intro x hx
    exact hFzeroOn x (by linarith)
  · intro x hx
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact hFb
    · exact hFtailOn x (by linarith)

end DifferentialGeometry.Analysis
