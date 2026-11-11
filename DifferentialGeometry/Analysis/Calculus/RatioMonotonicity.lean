module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace DifferentialGeometry.Analysis.Calculus

open MeasureTheory Set Filter
open scoped Topology

theorem ratio_anti_of_cross
    {f g f' g' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hgpos : ∀ x ∈ Ioo a b, 0 < g x)
    (hcross : ∀ x ∈ Ioo a b, f' x * g x ≤ f x * g' x) :
    AntitoneOn (fun x => f x / g x) (Ioo a b) := by
  have hdiff : DifferentiableOn ℝ (fun x => f x / g x) (Ioo a b) := by
    intro x hx
    exact DifferentiableAt.differentiableWithinAt
      ((hf x hx).fun_div (hg x hx) (ne_of_gt (hgpos x hx))).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ioo a b) hdiff.continuousOn ?_ ?_
  · simpa using hdiff
  · intro x hx
    have hx' : x ∈ Ioo a b := by simpa using hx
    rw [((hf x hx').fun_div (hg x hx') (ne_of_gt (hgpos x hx'))).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hcross x hx')) (sq_nonneg (g x))

theorem integralRatio_anti_on
    {f g : Real → Real} {b : Real}
    (hf : ContinuousOn f (Icc (0 : Real) b))
    (hg : ContinuousOn g (Icc (0 : Real) b))
    (hgpos : ∀ x ∈ Ioo (0 : Real) b, 0 < g x)
    (hratio : AntitoneOn (fun x => f x / g x) (Ioo (0 : Real) b)) :
    AntitoneOn
      (fun r => (∫ x in (0 : Real)..r, f x) / ∫ x in (0 : Real)..r, g x)
      (Ioo (0 : Real) b) := by
  have hderiv_f : ∀ r ∈ Ioo (0 : Real) b,
      HasDerivAt (fun s => ∫ x in (0 : Real)..s, f x) (f r) r := by
    intro r hr
    have hfr : ContinuousOn f (Icc (0 : Real) r) :=
      hf.mono fun x hx => ⟨hx.1, hx.2.trans hr.2.le⟩
    have hfAt : ContinuousAt f r :=
      (hf r ⟨hr.1.le, hr.2.le⟩).continuousAt (Icc_mem_nhds hr.1 hr.2)
    exact intervalIntegral.integral_hasDerivAt_right
      (hfr.intervalIntegrable_of_Icc hr.1.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hf.mono Ioo_subset_Icc_self) r hr) hfAt
  have hderiv_g : ∀ r ∈ Ioo (0 : Real) b,
      HasDerivAt (fun s => ∫ x in (0 : Real)..s, g x) (g r) r := by
    intro r hr
    have hgr : ContinuousOn g (Icc (0 : Real) r) :=
      hg.mono fun x hx => ⟨hx.1, hx.2.trans hr.2.le⟩
    have hgAt : ContinuousAt g r :=
      (hg r ⟨hr.1.le, hr.2.le⟩).continuousAt (Icc_mem_nhds hr.1 hr.2)
    exact intervalIntegral.integral_hasDerivAt_right
      (hgr.intervalIntegrable_of_Icc hr.1.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hg.mono Ioo_subset_Icc_self) r hr) hgAt
  refine ratio_anti_of_cross hderiv_f hderiv_g ?_ ?_
  · intro r hr
    have hgr : ContinuousOn g (Icc (0 : Real) r) :=
      hg.mono fun x hx => ⟨hx.1, hx.2.trans hr.2.le⟩
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (hgr.intervalIntegrable_of_Icc hr.1.le)
      (fun x hx => hgpos x ⟨hx.1, hx.2.trans hr.2⟩) hr.1
  · intro r hr
    have hpoint : ∀ x ∈ Ioo (0 : Real) r,
        f r * g x ≤ g r * f x := by
      intro x hx
      have hxb : x ∈ Ioo (0 : Real) b := ⟨hx.1, hx.2.trans hr.2⟩
      have hdiv := hratio hxb hr hx.2.le
      have hmul := (div_le_div_iff₀ (hgpos r hr) (hgpos x hxb)).mp hdiv
      simpa only [mul_comm] using hmul
    have hfr : ContinuousOn f (Icc (0 : Real) r) :=
      hf.mono fun x hx => ⟨hx.1, hx.2.trans hr.2.le⟩
    have hgr : ContinuousOn g (Icc (0 : Real) r) :=
      hg.mono fun x hx => ⟨hx.1, hx.2.trans hr.2.le⟩
    have hleft : IntervalIntegrable (fun x : Real => f r * g x) volume 0 r :=
      (continuousOn_const.mul hgr).intervalIntegrable_of_Icc hr.1.le
    have hright : IntervalIntegrable (fun x : Real => g r * f x) volume 0 r :=
      (continuousOn_const.mul hfr).intervalIntegrable_of_Icc hr.1.le
    have hint := intervalIntegral.integral_mono_on_of_le_Ioo
      (μ := volume) hr.1.le hleft hright hpoint
    simpa only [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, mul_comm] using hint

theorem integralRatio_anti
    {f g : ℝ → ℝ} {b : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hgpos : ∀ x ∈ Ioo (0 : ℝ) b, 0 < g x)
    (hratio : AntitoneOn (fun x => f x / g x) (Ioo (0 : ℝ) b)) :
    AntitoneOn
      (fun r => (∫ x in 0..r, f x) / ∫ x in 0..r, g x)
      (Ioo (0 : ℝ) b) := by
  exact integralRatio_anti_on hf.continuousOn hg.continuousOn hgpos hratio

end DifferentialGeometry.Analysis.Calculus

open MeasureTheory Set Filter
open scoped Topology

theorem eq_of_ratio_antitone_of_tendsto_one {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioc 0 1)) (hg : ContinuousOn g (Ioc 0 1))
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f t ∧ 0 < g t)
    (hanti : AntitoneOn (fun t => f t / g t) (Ioo (0 : ℝ) 1))
    (h0 : Tendsto (fun t => f t / g t) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (h1 : f 1 = g 1) (hg1 : 0 < g 1) :
    ∀ t ∈ Ioo (0 : ℝ) 1, f t = g t := by
  let R : ℝ → ℝ := fun t => f t / g t
  have hR_le_one : ∀ t ∈ Ioo (0 : ℝ) 1, R t ≤ 1 := by
    intro t ht
    apply ge_of_tendsto h0
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hanti ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le
  have hf_lt : ContinuousWithinAt f (Ioo (0 : ℝ) 1) 1 :=
    (hf 1 ⟨zero_lt_one, le_rfl⟩).mono (fun x hx => ⟨hx.1, hx.2.le⟩)
  have hg_lt : ContinuousWithinAt g (Ioo (0 : ℝ) 1) 1 :=
    (hg 1 ⟨zero_lt_one, le_rfl⟩).mono (fun x hx => ⟨hx.1, hx.2.le⟩)
  have hR1 : Tendsto R (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hquot : Tendsto (fun t => f t / g t) (𝓝[Ioo (0 : ℝ) 1] 1)
        (𝓝 (f 1 / g 1)) := hf_lt.tendsto.div hg_lt.tendsto (ne_of_gt hg1)
    rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one] at hquot
    simpa [R, h1, div_self (ne_of_gt hg1)] using hquot
  have hR_ge_one : ∀ t ∈ Ioo (0 : ℝ) 1, 1 ≤ R t := by
    intro t ht
    apply le_of_tendsto hR1
    filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
    exact hanti ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1.le
  intro t ht
  have hR : R t = 1 := le_antisymm (hR_le_one t ht) (hR_ge_one t ht)
  have hgne : g t ≠ 0 := ne_of_gt (hpos t ht).2
  exact (div_eq_one_iff_eq hgne).mp hR
