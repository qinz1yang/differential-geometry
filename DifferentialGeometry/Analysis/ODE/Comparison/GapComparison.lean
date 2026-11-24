module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import DifferentialGeometry.Analysis.Calculus.Comparison.DiniIntegral

@[expose] public section

section

noncomputable section
open Set MeasureTheory

namespace DifferentialGeometry.Analysis

theorem volume_sdiff_iUnion_Ico_eq_volume_sdiff_iUnion_Icc (s : Finset (ℝ × ℝ)) (a b : ℝ) :
    volume (Icc a b \ {t | ∃ uv ∈ s, t ∈ Ico uv.1 uv.2}) =
      volume (Icc a b \ {t | ∃ uv ∈ s, t ∈ Icc uv.1 uv.2}) := by
  let ends : Set ℝ := Prod.snd '' (s : Set (ℝ × ℝ))
  have hfinite : ends.Finite := s.finite_toSet.image Prod.snd
  apply measure_congr
  filter_upwards [hfinite.countable.ae_notMem volume] with t ht
  have hgood : (∃ uv ∈ s, t ∈ Icc uv.1 uv.2) ↔
      (∃ uv ∈ s, t ∈ Ico uv.1 uv.2) := by
    constructor
    · rintro ⟨uv, huv, htu, htv⟩
      refine ⟨uv, huv, htu, ?_⟩
      rcases lt_or_eq_of_le htv with hlt | heq
      · exact hlt
      · exact False.elim (ht ⟨uv, huv, heq.symm⟩)
    · rintro ⟨uv, huv, htu, htv⟩
      exact ⟨uv, huv, htu, htv.le⟩
  apply propext
  change (t ∈ Icc a b ∧ ¬ (∃ uv ∈ s, t ∈ Ico uv.1 uv.2)) ↔
    (t ∈ Icc a b ∧ ¬ (∃ uv ∈ s, t ∈ Icc uv.1 uv.2))
  rw [hgood]

end DifferentialGeometry.Analysis
end
end

section

noncomputable section
open Set MeasureTheory Filter intervalIntegral

namespace DifferentialGeometry.Analysis

theorem integral_weighted_add_indicator_le {F : ℝ → ℝ} {a b R error K mu : ℝ}
    {bad : Set ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hF0 : ∀ x ∈ Icc a b, 0 ≤ F x) (hFR : ∀ x ∈ Icc a b, F x ≤ R)
    (hR : 0 ≤ R) (he : 0 ≤ error) (hK : 0 ≤ K) (hmu : 0 ≤ mu)
    (hbad : MeasurableSet bad) (hsub : bad ⊆ Icc a b)
    (hm : volume bad ≤ ENNReal.ofReal mu) :
    IntegrableOn (fun x => error * F x + bad.indicator (fun y => K * F y) x) (Icc a b) ∧
    (∫ x in a..b, error * F x + bad.indicator (fun y => K * F y) x) ≤
      R * (error * (b - a) + K * mu) := by
  have hFi : IntegrableOn F (Icc a b) := hF.integrableOn_Icc
  have hei := hFi.const_mul error
  have hKi := (hFi.const_mul K).indicator hbad
  have heint : IntervalIntegrable (fun x => error * F x) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hei
  have hKint : IntervalIntegrable (bad.indicator (fun x => K * F x)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hKi
  refine ⟨hei.add hKi, ?_⟩
  have hbase : (∫ x in a..b, error * F x) ≤ error * R * (b - a) := by
    have hc : IntervalIntegrable (fun _ : ℝ => error * R) volume a b :=
      continuous_const.intervalIntegrable a b
    have hh := intervalIntegral.integral_mono_on hab heint hc
      (fun x hx => mul_le_mul_of_nonneg_left (hFR x hx) he)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)] using hh
  have hfinite : volume bad < ⊤ := hm.trans_lt ENNReal.ofReal_lt_top
  have hnorm : ‖∫ x in bad, K * F x‖ ≤ K * R * volume.real bad :=
    norm_setIntegral_le_of_norm_le_const hfinite (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK (hF0 x (hsub hx)))]
      exact mul_le_mul_of_nonneg_left (hFR x (hsub hx)) hK)
  have hreal : volume.real bad ≤ mu := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hmu)
  have hbadIntegral : (∫ x in a..b, bad.indicator (fun y => K * F y) x) =
      ∫ x in bad, K * F x := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator hbad, inter_eq_right.mpr hsub]
  rw [intervalIntegral.integral_add heint hKint, hbadIntegral]
  have habsnorm : |∫ x in bad, K * F x| ≤ K * R * volume.real bad := by
    simpa only [Real.norm_eq_abs] using hnorm
  have hcost : (∫ x in bad, K * F x) ≤ K * R * mu :=
    (le_abs_self _).trans (habsnorm.trans
      (mul_le_mul_of_nonneg_left hreal (mul_nonneg hK hR)))
  nlinarith

end DifferentialGeometry.Analysis
end
end

noncomputable section
open Set MeasureTheory Filter intervalIntegral
open scoped Topology

namespace DifferentialGeometry.Analysis

private theorem upperDini_mul_add {F f B : ℝ → ℝ} {x F' B' L : ℝ}
    (hF : HasDerivWithinAt F F' (Ioi x) x)
    (hB : HasDerivWithinAt B B' (Ioi x) x)
    (hf : ContinuousWithinAt f (Ioi x) x) (hpos : 0 < F x)
    (hDini : ∀ r : ℝ, L < r → ∀ᶠ y in 𝓝[>] x, slope f x y < r) :
    ∀ r : ℝ, F x * L + F' * f x + B' < r →
      ∀ᶠ y in 𝓝[>] x, slope (fun z => F z * f z + B z) x y < r := by
  intro r hr
  let epsilon := (r - (F x * L + F' * f x + B')) / 2
  have hepsilon : 0 < epsilon := by dsimp [epsilon]; linarith
  have hFt := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp hF
  have hBt := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp hB
  have haux : ∀ᶠ y in 𝓝[>] x,
      slope F x y * f y + slope B x y < F' * f x + B' + epsilon :=
    ((hFt.mul hf).add hBt).eventually_lt_const (by linarith)
  have hmain := hDini (L + epsilon / F x) (by
    exact lt_add_of_pos_right L (div_pos hepsilon hpos))
  filter_upwards [haux, hmain] with y hyaux hymain
  have hmul := mul_lt_mul_of_pos_left hymain hpos
  have hcancel : F x * (L + epsilon / F x) = F x * L + epsilon := by
    field_simp [hpos.ne']
  rw [hcancel] at hmul
  have heq : slope (fun z => F z * f z + B z) x y =
      F x * slope f x y + slope F x y * f y + slope B x y := by
    simp only [slope, vsub_eq_sub, smul_eq_mul]
    ring
  rw [heq]
  dsimp [epsilon] at hyaux hmul
  linarith

private theorem upperDini_of_increments {f : ℝ → ℝ} {x b L : ℝ} (hxb : x < b)
    (hDini : ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta,
      x + h ≤ b → (f (x + h) - f x) / h ≤ L + epsilon) :
    ∀ r : ℝ, L < r → ∀ᶠ y in 𝓝[>] x, slope f x y < r := by
  intro r hr
  obtain ⟨delta, hd, hh⟩ := hDini ((r - L) / 2) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by linarith : x < x + delta) hxb)] with y hy
  have hinc : y - x ∈ Ioo (0 : ℝ) delta := by
    exact ⟨sub_pos.mpr hy.1, by have := hy.2.trans_le (min_le_left _ _); linarith⟩
  have hbound := hh (y - x) hinc (by have := hy.2.trans_le (min_le_right _ _); linarith)
  rw [add_sub_cancel] at hbound
  have heq : slope f x y = (f y - f x) / (y - x) := by
    simp only [slope, vsub_eq_sub, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [heq]
  linarith

private theorem upperDini_of_increment_bound {f : ℝ → ℝ} {a b x Cup : ℝ}
    (hx : x ∈ Ico a b)
    (hup : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, f t - f s ≤ Cup * (t - s)) :
    ∀ r : ℝ, Cup < r → ∀ᶠ y in 𝓝[>] x, slope f x y < r := by
  apply upperDini_of_increments hx.2
  intro epsilon hepsilon
  refine ⟨b - x, sub_pos.mpr hx.2, ?_⟩
  intro h hh hright
  have hbound := hup x ⟨hx.1, hx.2.le⟩ (x + h) ⟨by linarith [hh.1], hright⟩
  have hquot : (f (x + h) - f x) / h ≤ Cup := by
    apply (div_le_iff₀ hh.1).mpr
    simpa only [add_sub_cancel_left] using hbound
  linarith

theorem intervalIntegrable_of_continuousOn_Icc {rho : ℝ → ℝ} {a b s t : ℝ}
    (hc : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable rho volume s t :=
  (hc.mono (uIcc_subset_Icc hs ht)).intervalIntegrable

theorem intervalIntegral_hasDerivWithinAt {rho : ℝ → ℝ} {a b s t : ℝ}
    (hc : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun v => ∫ w in s..v, rho w) (rho t) (Icc a b) t := by
  let : Fact (t ∈ Icc a b) := ⟨ht⟩
  have hm : StronglyMeasurableAtFilter rho (𝓝[Icc a b] t) volume :=
    ⟨Icc a b, self_mem_nhdsWithin, hc.aestronglyMeasurable measurableSet_Icc⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (intervalIntegrable_of_continuousOn_Icc hc hs ht) hm (hc t ht)

theorem le_exp_integral_comparison_of_upperDini_on_good_windows
    {f rho : ℝ → ℝ} {a b A Cup M mu error : ℝ} (hab : a ≤ b)
    (hrho : ContinuousOn rho (Icc a b))
    (hM : ∀ t ∈ Icc a b, |rho t| ≤ M)
    (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hA : ∀ t ∈ Icc a b, f t ≤ A)
    (hCup : 0 ≤ Cup) (hmu : 0 ≤ mu) (herror : 0 ≤ error)
    (hup : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, f t - f s ≤ Cup * (t - s))
    (intervals : Finset (ℝ × ℝ))
    (hgap : volume (Icc a b \ {t | ∃ uv ∈ intervals, t ∈ Icc uv.1 uv.2}) ≤
      ENNReal.ofReal mu)
    (hDini : ∀ uv ∈ intervals, ∀ t ∈ Ico uv.1 uv.2,
      ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t + h ≤ uv.2 →
        (f (t + h) - f t) / h ≤ -2 * Real.pi - rho t * f t + error + epsilon) :
    f b ≤ (Real.exp (∫ x in a..b, rho x))⁻¹ *
        (f a - 2 * Real.pi * ∫ x in a..b, Real.exp (∫ t in a..x, rho t)) +
      Real.exp (2 * M * (b - a)) *
        (error * (b - a) + (Cup + M * A + 2 * Real.pi) * mu) := by
  classical
  let F : ℝ → ℝ := fun t => Real.exp (∫ x in a..t, rho x)
  let P : ℝ → ℝ := fun t => ∫ x in a..t, F x
  let R := Real.exp (M * (b - a))
  let K := Cup + M * A + 2 * Real.pi
  let good : Set ℝ := {t | ∃ uv ∈ intervals, t ∈ Ico uv.1 uv.2}
  let bad := Icc a b \ good
  let L : ℝ → ℝ := fun t => if t ∈ good then -2 * Real.pi - rho t * f t + error else Cup
  let J : ℝ → ℝ := fun t => F t * f t + 2 * Real.pi * P t
  let jp : ℝ → ℝ := fun t => F t * L t + (rho t * F t) * f t + 2 * Real.pi * F t
  let phi : ℝ → ℝ := fun t => error * F t + bad.indicator (fun x => K * F x) t
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg (rho a)).trans (hM a ha)
  have hA0 : 0 ≤ A := (h0 a ha).trans (hA a ha)
  have hFc : ContinuousOn F (Icc a b) := by
    intro t ht
    change ContinuousWithinAt (fun v => Real.exp (∫ w in a..v, rho w)) (Icc a b) t
    exact Real.continuous_exp.continuousAt.comp_continuousWithinAt
      (intervalIntegral_hasDerivWithinAt hrho ha ht).continuousWithinAt
  have hFp : ∀ t, 0 < F t := fun t => Real.exp_pos _
  have hFd : ∀ t ∈ Icc a b, HasDerivWithinAt F (rho t * F t) (Icc a b) t := by
    intro t ht
    change HasDerivWithinAt (fun v => Real.exp (∫ w in a..v, rho w))
      (rho t * Real.exp (∫ w in a..t, rho w)) (Icc a b) t
    simpa only [mul_comm] using (intervalIntegral_hasDerivWithinAt hrho ha ht).exp
  have hPd : ∀ t ∈ Icc a b, HasDerivWithinAt P (F t) (Icc a b) t :=
    fun t ht => intervalIntegral_hasDerivWithinAt hFc ha ht
  have hPc : ContinuousOn P (Icc a b) := fun t ht => (hPd t ht).continuousWithinAt
  have hJc : ContinuousOn J (Icc a b) :=
    (hFc.mul hf).add (continuousOn_const.mul hPc)
  have hgood : MeasurableSet good := by
    have heq : good = ⋃ uv ∈ intervals, Ico uv.1 uv.2 := by
      ext t
      simp only [good, mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [heq]
    exact intervals.measurableSet_biUnion (fun _ _ => measurableSet_Ico)
  have hbad : MeasurableSet bad := measurableSet_Icc.diff hgood
  have hbadsub : bad ⊆ Icc a b := sdiff_subset
  have hbadmeasure : volume bad ≤ ENNReal.ofReal mu := by
    rw [volume_sdiff_iUnion_Ico_eq_volume_sdiff_iUnion_Icc intervals a b]
    exact hgap
  have hRpos : 0 < R := Real.exp_pos _
  have hK : 0 ≤ K := by
    dsimp [K]
    nlinarith [hCup, mul_nonneg hM0 hA0, Real.pi_pos]
  have hInt_abs : ∀ t ∈ Icc a b, |∫ x in a..t, rho x| ≤ M * (t - a) := by
    intro t ht
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t)
      (f := rho) (C := M) (fun v hv => by
        rw [Real.norm_eq_abs]
        exact hM v (uIcc_subset_Icc ha ht (uIoc_subset_uIcc hv)))
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] using h
  have hFR : ∀ t ∈ Icc a b, F t ≤ R := by
    intro t ht
    have hle := (abs_le.mp (hInt_abs t ht)).2
    have hlen : M * (t - a) ≤ M * (b - a) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hM0
    exact Real.exp_le_exp.mpr (hle.trans hlen)
  have hforcing := integral_weighted_add_indicator_le hab hFc
    (fun t _ => (hFp t).le) hFR hRpos.le herror hK hmu hbad hbadsub hbadmeasure
  have hLd : ∀ t ∈ Ico a b, ∀ r : ℝ, L t < r →
      ∀ᶠ y in 𝓝[>] t, slope f t y < r := by
    intro t ht
    by_cases htg : t ∈ good
    · obtain ⟨uv, huv, htuv⟩ := htg
      have hd := upperDini_of_increments htuv.2 (hDini uv huv t htuv)
      simpa only [L, ite_eq_left (show t ∈ good from ⟨uv, huv, htuv⟩)] using hd
    · simpa only [L, ite_eq_right htg] using upperDini_of_increment_bound ht hup
  have hJd : ∀ t ∈ Ico a b, ∀ r : ℝ, jp t < r →
      ∀ᶠ y in 𝓝[>] t, slope J t y < r := by
    intro t ht
    have htc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    have hnhds : Icc a b ∈ 𝓝[>] t := by
      filter_upwards [Ioo_mem_nhdsGT ht.2] with y hy
      exact ⟨ht.1.trans hy.1.le, hy.2.le⟩
    have hft := (hFd t htc).mono_of_mem_nhdsWithin hnhds
    have hpt := ((hPd t htc).const_mul (2 * Real.pi)).mono_of_mem_nhdsWithin hnhds
    have hfc := (hf t htc).mono_of_mem_nhdsWithin hnhds
    exact upperDini_mul_add hft hpt hfc (hFp t) (hLd t ht)
  have hjphi : ∀ t ∈ Ico a b, jp t ≤ phi t := by
    intro t ht
    have htc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    by_cases htg : t ∈ good
    · have htb : t ∉ bad := fun h => h.2 htg
      simp only [jp, L, ite_eq_left htg, phi, indicator_of_notMem htb]
      ring_nf
      exact le_rfl
    · have htb : t ∈ bad := ⟨htc, htg⟩
      have hrhof : rho t * f t ≤ M * A :=
        mul_le_mul ((le_abs_self _).trans (hM t htc)) (hA t htc) (h0 t htc) hM0
      simp only [jp, L, ite_eq_right htg, phi, indicator_of_mem htb]
      have hh := mul_le_mul_of_nonneg_left hrhof (hFp t).le
      have he := mul_nonneg herror (hFp t).le
      dsimp [K]
      nlinarith
  have hmain := sub_le_integral_of_upperDini_le hab hJc hJd hforcing.1 hjphi
  have hmain' := hmain.trans hforcing.2
  have hFa : F a = 1 := by dsimp [F]; simp
  have hPa : P a = 0 := by dsimp [P]; simp
  change F b * f b + 2 * Real.pi * P b - (F a * f a + 2 * Real.pi * P a) ≤
    R * (error * (b - a) + K * mu) at hmain'
  rw [hFa, hPa] at hmain'
  simp only [one_mul, mul_zero, add_zero] at hmain'
  have hInt_lower : -M * (b - a) ≤ ∫ x in a..b, rho x := by
    simpa only [neg_mul] using (abs_le.mp (hInt_abs b hb)).1
  have hprod : 1 ≤ R * F b := by
    have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hInt_lower) hRpos.le
    have heq : R * Real.exp (-M * (b - a)) = 1 := by
      dsimp [R]
      rw [← Real.exp_add]
      have hexponent : M * (b - a) + -M * (b - a) = 0 := by ring
      rw [hexponent, Real.exp_zero]
    change R * Real.exp (-M * (b - a)) ≤ R * F b at hh
    rwa [heq] at hh
  have hEinv : (F b)⁻¹ ≤ R := (inv_le_iff_one_le_mul₀ (hFp b)).mpr hprod
  have hE : 0 ≤ error * (b - a) + K * mu :=
    add_nonneg (mul_nonneg herror (sub_nonneg.mpr hab)) (mul_nonneg hK hmu)
  have hscaled := mul_le_mul_of_nonneg_left hmain' (inv_pos.mpr (hFp b)).le
  have hcost := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hEinv hRpos.le) hE
  have hcanc : (F b)⁻¹ * F b = 1 := inv_mul_cancel₀ (hFp b).ne'
  have hRR : R * R = Real.exp (2 * M * (b - a)) := by
    dsimp [R]
    rw [← Real.exp_add]
    congr 1
    ring
  change f b ≤ (F b)⁻¹ * (f a - 2 * Real.pi * P b) +
    Real.exp (2 * M * (b - a)) * (error * (b - a) + K * mu)
  rw [← hRR]
  have hleft : (F b)⁻¹ * (F b * f b + 2 * Real.pi * P b - f a) =
      f b - (F b)⁻¹ * (f a - 2 * Real.pi * P b) := by
    rw [mul_sub, mul_add, ← mul_assoc, hcanc, one_mul]
    ring
  rw [hleft, ← mul_assoc] at hscaled
  simpa only [add_comm] using (sub_le_iff_le_add.mp (hscaled.trans hcost))

end DifferentialGeometry.Analysis
