module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import DifferentialGeometry.Analysis.Integration.Measure.Lebesgue.RatioMonotonicity

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem indicator_mul_le_of_antitoneOn_density_ratio {J m : ℝ → ℝ} {A : Set ℝ} {L : ℝ}
    (hJ : ∀ t, 0 ≤ J t) (hm : ∀ t ∈ Ioo 0 L, 0 < m t)
    (hdown : ∀ a b, 0 < a → a ≤ b → b ∈ A → a ∈ A)
    (hratio : AntitoneOn (fun t => J t / m t) (A ∩ Ioo 0 L)) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b < L) :
    ENNReal.ofReal (A.indicator J b) * ENNReal.ofReal (m a) ≤
      ENNReal.ofReal (A.indicator J a) * ENNReal.ofReal (m b) := by
  by_cases hbA : b ∈ A
  · have haA : a ∈ A := hdown a b ha hab hbA
    have hma : 0 < m a := hm a ⟨ha, hab.trans_lt hb⟩
    have hmb : 0 < m b := hm b ⟨ha.trans_le hab, hb⟩
    have hle : J b / m b ≤ J a / m a :=
      hratio ⟨haA, ha, hab.trans_lt hb⟩ ⟨hbA, ha.trans_le hab, hb⟩ hab
    have hcross : J b * m a ≤ J a * m b := (div_le_div_iff₀ hmb hma).mp hle
    rw [indicator_of_mem hbA, indicator_of_mem haA, ← ENNReal.ofReal_mul (hJ b),
      ← ENNReal.ofReal_mul (hJ a)]
    exact ENNReal.ofReal_le_ofReal hcross
  · rw [indicator_of_notMem hbA, ENNReal.ofReal_zero, zero_mul]
    exact bot_le

theorem volume_cross_le_of_antitoneOn_density_ratio {Θ : Type*} [MeasurableSpace Θ]
    (ν : Measure Θ) (J : Θ → ℝ → ℝ) (A : Θ → Set ℝ) (m : ℝ → ℝ) {L : ℝ}
    (vol : ℝ → ℝ≥0∞) (hJ : ∀ θ t, 0 ≤ J θ t)
    (hm : ∀ t ∈ Ioo 0 L, 0 < m t)
    (hdown : ∀ θ a b, 0 < a → a ≤ b → b ∈ A θ → a ∈ A θ)
    (hratio : ∀ θ, AntitoneOn (fun t => J θ t / m t) (A θ ∩ Ioo 0 L))
    (hmeas : ∀ θ, Measurable ((A θ).indicator (J θ))) (hmmeas : Measurable m)
    (hmint : ∀ t ∈ Ioo 0 L, IntegrableOn m (Ioc 0 t))
    (hpolar : ∀ t ∈ Ioo 0 L,
      vol t = ∫⁻ θ, (∫⁻ s in Ioc 0 t, ENNReal.ofReal ((A θ).indicator (J θ) s)) ∂ν)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < L) :
    vol b * ∫⁻ s in Ioc 0 a, ENNReal.ofReal (m s) ≤
      vol a * ∫⁻ s in Ioc 0 b, ENNReal.ofReal (m s) := by
  have hdir : ∀ θ, (∫⁻ s in Ioc 0 b, ENNReal.ofReal ((A θ).indicator (J θ) s)) *
      (∫⁻ s in Ioc 0 a, ENNReal.ofReal (m s)) ≤
      (∫⁻ s in Ioc 0 a, ENNReal.ofReal ((A θ).indicator (J θ) s)) *
        ∫⁻ s in Ioc 0 b, ENNReal.ofReal (m s) := by
    intro θ
    refine setLIntegral_Ioc_mul_setLIntegral_Ioc_le (μ := volume) (l := 0) (s := a) (R := b)
      (f := fun u => ENNReal.ofReal ((A θ).indicator (J θ) u))
      (g := fun u => ENNReal.ofReal (m u))
      (hmeas θ).ennreal_ofReal.aemeasurable hmmeas.ennreal_ofReal.aemeasurable
      (fun a' b' ha' hab' hb' => ?_) hab
    exact indicator_mul_le_of_antitoneOn_density_ratio (hJ θ) hm (hdown θ) (hratio θ)
      ha' hab' (hb'.trans_lt hb)
  have hfin : (∫⁻ s in Ioc 0 b, ENNReal.ofReal (m s)) ≠ ⊤ :=
    (hmint b ⟨ha.trans_le hab, hb⟩).lintegral_lt_top.ne
  rw [hpolar b ⟨ha.trans_le hab, hb⟩, hpolar a ⟨ha, hab.trans_lt hb⟩]
  calc
    (∫⁻ θ, (∫⁻ s in Ioc 0 b, ENNReal.ofReal ((A θ).indicator (J θ) s)) ∂ν) *
        ∫⁻ s in Ioc 0 a, ENNReal.ofReal (m s) ≤
      ∫⁻ θ, ((∫⁻ s in Ioc 0 b, ENNReal.ofReal ((A θ).indicator (J θ) s)) *
          ∫⁻ s in Ioc 0 a, ENNReal.ofReal (m s)) ∂ν := lintegral_mul_const_le _ _
    _ ≤ ∫⁻ θ, ((∫⁻ s in Ioc 0 a, ENNReal.ofReal ((A θ).indicator (J θ) s)) *
          ∫⁻ s in Ioc 0 b, ENNReal.ofReal (m s)) ∂ν := lintegral_mono hdir
    _ = (∫⁻ θ, (∫⁻ s in Ioc 0 a, ENNReal.ofReal ((A θ).indicator (J θ) s)) ∂ν) *
          ∫⁻ s in Ioc 0 b, ENNReal.ofReal (m s) := lintegral_mul_const' _ _ hfin

theorem volume_cross_endpoint_le_of_antitoneOn_density_ratio {Θ : Type*} [MeasurableSpace Θ]
    (ν : Measure Θ) (J : Θ → ℝ → ℝ) (A : Θ → Set ℝ) (m : ℝ → ℝ) {L : ℝ}
    (vol : ℝ → ℝ≥0∞) (hJ : ∀ θ t, 0 ≤ J θ t)
    (hm : ∀ t ∈ Ioo 0 L, 0 < m t)
    (hdown : ∀ θ a b, 0 < a → a ≤ b → b ∈ A θ → a ∈ A θ)
    (hratio : ∀ θ, AntitoneOn (fun t => J θ t / m t) (A θ ∩ Ioo 0 L))
    (hmeas : ∀ θ, Measurable ((A θ).indicator (J θ))) (hmmeas : Measurable m)
    (hmint : ∀ t ∈ Ioo 0 L, IntegrableOn m (Ioc 0 t))
    (hpolar : ∀ t ∈ Ioo 0 L,
      vol t = ∫⁻ θ, (∫⁻ s in Ioc 0 t, ENNReal.ofReal ((A θ).indicator (J θ) s)) ∂ν)
    (hcont : vol L = ⨆ b ∈ Ioo 0 L, vol b) {a : ℝ} (ha : 0 < a) (haL : a < L) :
    vol L * ∫⁻ s in Ioc 0 a, ENNReal.ofReal (m s) ≤
      vol a * ∫⁻ s in Ioc 0 L, ENNReal.ofReal (m s) := by
  rw [hcont, ENNReal.iSup_mul]
  refine iSup_le fun b => ?_
  rw [ENNReal.iSup_mul]
  refine iSup_le fun hb => ?_
  rcases le_total a b with hab | hba
  · exact (volume_cross_le_of_antitoneOn_density_ratio ν J A m vol hJ hm hdown hratio hmeas
      hmmeas hmint hpolar ha hab hb.2).trans
        (mul_le_mul' le_rfl (lintegral_mono_set (Ioc_subset_Ioc le_rfl hb.2.le)))
  · have hvol : vol b ≤ vol a := by
      rw [hpolar b hb, hpolar a ⟨ha, haL⟩]
      exact lintegral_mono fun θ => lintegral_mono_set (Ioc_subset_Ioc le_rfl hba)
    calc
      vol b * ∫⁻ s in Ioc 0 a, ENNReal.ofReal (m s) ≤
          vol a * ∫⁻ s in Ioc 0 a, ENNReal.ofReal (m s) := mul_le_mul' hvol le_rfl
      _ ≤ vol a * ∫⁻ s in Ioc 0 L, ENNReal.ofReal (m s) :=
        mul_le_mul' le_rfl (lintegral_mono_set (Ioc_subset_Ioc le_rfl haL.le))

end DifferentialGeometry.Analysis
