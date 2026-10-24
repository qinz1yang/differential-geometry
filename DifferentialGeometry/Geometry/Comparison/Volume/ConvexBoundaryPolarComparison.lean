import DifferentialGeometry.Analysis.Integration.Measure.Lebesgue.RatioMonotonicity
import DifferentialGeometry.Geometry.Comparison.Volume.Model
import DifferentialGeometry.Analysis.Integration.Measure.PolarComparison

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

theorem stopped_cross {J m : ℝ → ℝ} {A : Set ℝ} {L : ℝ} (hJ : ∀ t, 0 ≤ J t)
    (hm : ∀ t ∈ Ioo 0 L, 0 < m t) (hdown : ∀ a b, 0 < a → a ≤ b → b ∈ A → a ∈ A)
    (hratio : AntitoneOn (fun t => J t / m t) (A ∩ Ioo 0 L)) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b < L) :
    ENNReal.ofReal (A.indicator J b) * ENNReal.ofReal (m a) ≤
      ENNReal.ofReal (A.indicator J a) * ENNReal.ofReal (m b) :=
  DifferentialGeometry.Analysis.indicator_mul_le_of_antitoneOn_density_ratio
    hJ hm hdown hratio ha hab hb

theorem volume_cross {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) (J : Θ → ℝ → ℝ)
    (A : Θ → Set ℝ) (m : ℝ → ℝ) {L : ℝ} (vol : ℝ → ℝ≥0∞) (hJ : ∀ θ t, 0 ≤ J θ t)
    (hm : ∀ t ∈ Ioo 0 L, 0 < m t) (hdown : ∀ θ a b, 0 < a → a ≤ b → b ∈ A θ → a ∈ A θ)
    (hratio : ∀ θ, AntitoneOn (fun t => J θ t / m t) (A θ ∩ Ioo 0 L))
    (hmeas : ∀ θ, Measurable ((A θ).indicator (J θ))) (hmmeas : Measurable m)
    (hmint : ∀ t ∈ Ioo 0 L, IntegrableOn m (Ioc 0 t))
    (hpolar : ∀ t ∈ Ioo 0 L,
      vol t = ∫⁻ θ, (∫⁻ s in Ioc 0 t, ENNReal.ofReal ((A θ).indicator (J θ) s)) ∂ν)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < L) :
    vol b * ∫⁻ s in Ioc 0 a, ENNReal.ofReal (m s) ≤
      vol a * ∫⁻ s in Ioc 0 b, ENNReal.ofReal (m s) :=
  DifferentialGeometry.Analysis.volume_cross_le_of_antitoneOn_density_ratio
    ν J A m vol hJ hm hdown hratio hmeas hmmeas hmint hpolar ha hab hb

theorem bsa02_volume_cross_endpoint {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (J : Θ → ℝ → ℝ) (A : Θ → Set ℝ) (m : ℝ → ℝ) {L : ℝ} (vol : ℝ → ℝ≥0∞)
    (hJ : ∀ θ t, 0 ≤ J θ t) (hm : ∀ t ∈ Ioo 0 L, 0 < m t)
    (hdown : ∀ θ a b, 0 < a → a ≤ b → b ∈ A θ → a ∈ A θ)
    (hratio : ∀ θ, AntitoneOn (fun t => J θ t / m t) (A θ ∩ Ioo 0 L))
    (hmeas : ∀ θ, Measurable ((A θ).indicator (J θ))) (hmmeas : Measurable m)
    (hmint : ∀ t ∈ Ioo 0 L, IntegrableOn m (Ioc 0 t))
    (hpolar : ∀ t ∈ Ioo 0 L,
      vol t = ∫⁻ θ, (∫⁻ s in Ioc 0 t, ENNReal.ofReal ((A θ).indicator (J θ) s)) ∂ν)
    (hcont : vol L = ⨆ b ∈ Ioo 0 L, vol b) {a : ℝ} (ha : 0 < a) (haL : a < L) :
    vol L * ∫⁻ s in Ioc 0 a, ENNReal.ofReal (m s) ≤
      vol a * ∫⁻ s in Ioc 0 L, ENNReal.ofReal (m s) :=
  DifferentialGeometry.Analysis.volume_cross_endpoint_le_of_antitoneOn_density_ratio
    ν J A m vol hJ hm hdown hratio hmeas hmmeas hmint hpolar hcont ha haL

theorem volume_ratio {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) (J : Θ → ℝ → ℝ)
    (A : Θ → Set ℝ) (m : ℝ → ℝ) {L : ℝ} (vol : ℝ → ℝ≥0∞) (hJ : ∀ θ t, 0 ≤ J θ t)
    (hm : ∀ t ∈ Ioo 0 L, 0 < m t) (hdown : ∀ θ a b, 0 < a → a ≤ b → b ∈ A θ → a ∈ A θ)
    (hratio : ∀ θ, AntitoneOn (fun t => J θ t / m t) (A θ ∩ Ioo 0 L))
    (hmeas : ∀ θ, Measurable ((A θ).indicator (J θ))) (hmmeas : Measurable m)
    (hmint : ∀ t ∈ Ioo 0 L, IntegrableOn m (Ioc 0 t))
    (hpolar : ∀ t ∈ Ioo 0 L,
      vol t = ∫⁻ θ, (∫⁻ s in Ioc 0 t, ENNReal.ofReal ((A θ).indicator (J θ) s)) ∂ν)
    (hvolfin : ∀ t ∈ Ioo 0 L, vol t ≠ ⊤) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < L) :
    (vol b).toReal / ∫ s in (0 : ℝ)..b, m s ≤ (vol a).toReal / ∫ s in (0 : ℝ)..a, m s := by
  have haL : a ∈ Ioo 0 L := ⟨ha, hab.trans_lt hb⟩
  have hbL : b ∈ Ioo 0 L := ⟨ha.trans_le hab, hb⟩
  have hV : ∀ t ∈ Ioo 0 L, ∫⁻ s in Ioc 0 t, ENNReal.ofReal (m s) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, m s) := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1.le, ofReal_integral_eq_lintegral_ofReal (hmint t ht)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hm s ⟨hs.1, hs.2.trans_lt ht.2⟩).le
  have hVpos : ∀ t ∈ Ioo 0 L, 0 < ∫ s in (0 : ℝ)..t, m s := fun t ht =>
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr (hmint t ht))
      (fun s hs => hm s ⟨hs.1, hs.2.trans ht.2⟩) ht.1
  have h := volume_cross ν J A m vol hJ hm hdown hratio hmeas hmmeas hmint hpolar ha hab hb
  rw [hV a haL, hV b hbL] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (hvolfin a haL) ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hVpos a haL).le,
    ENNReal.toReal_ofReal (hVpos b hbL).le] at h'
  rw [div_le_div_iff₀ (hVpos b hbL) (hVpos a haL)]
  exact h'

theorem bsa02_modelArea_pos (κ : ℝ) {t : ℝ} (ht : 0 < t) : 0 < modelArea (-(κ ^ 2)) 3 t :=
  modelArea_pos (by decide) ⟨ht, fun h => absurd h (not_lt.mpr (neg_nonpos.mpr (sq_nonneg κ)))⟩

theorem lintegral_modelArea (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s in Ioc 0 t, ENNReal.ofReal (modelArea (-(κ ^ 2)) 3 s) =
      ENNReal.ofReal (modelVolume (-(κ ^ 2)) 3 t) := by
  have hdef : modelVolume (-(κ ^ 2)) 3 t = ∫ s in (0 : ℝ)..t, modelArea (-(κ ^ 2)) 3 s := rfl
  rw [hdef, intervalIntegral.integral_of_le ht,
    ofReal_integral_eq_lintegral_ofReal (modelArea_continuous _ _).integrableOn_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (bsa02_modelArea_pos κ hs.1).le

theorem antitoneOn_div_modelArea {J : ℝ → ℝ} {S : Set ℝ} (κ : ℝ)
    (hratio : AntitoneOn (fun t => J t / modelRadius (-(κ ^ 2)) t ^ 2) S) :
    AntitoneOn (fun t => J t / modelArea (-(κ ^ 2)) 3 t) S := by
  have hc : 0 < (3 : ℝ) * euclideanUnitBallVolume 3 := by
    have := euclideanUnitBallVolume_pos 3
    positivity
  have key : ∀ t, J t / modelArea (-(κ ^ 2)) 3 t =
      J t / modelRadius (-(κ ^ 2)) t ^ 2 / (3 * euclideanUnitBallVolume 3) := by
    intro t
    have hA : modelArea (-(κ ^ 2)) 3 t =
        (3 : ℝ) * euclideanUnitBallVolume 3 * modelRadius (-(κ ^ 2)) t ^ 2 := by
      simp [modelArea]
    rw [hA, div_div, mul_comm (modelRadius (-(κ ^ 2)) t ^ 2)]
  intro x hx y hy hxy
  simp only [key]
  exact div_le_div_of_nonneg_right (hratio hx hy hxy) hc.le

theorem modelVolume_cross {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (J : Θ → ℝ → ℝ) (A : Θ → Set ℝ) (κ : ℝ) {L : ℝ} (vol : ℝ → ℝ≥0∞)
    (hJ : ∀ θ t, 0 ≤ J θ t) (hdown : ∀ θ a b, 0 < a → a ≤ b → b ∈ A θ → a ∈ A θ)
    (hratio : ∀ θ, AntitoneOn (fun t => J θ t / modelRadius (-(κ ^ 2)) t ^ 2) (A θ ∩ Ioo 0 L))
    (hmeas : ∀ θ, Measurable ((A θ).indicator (J θ)))
    (hpolar : ∀ t ∈ Ioo 0 L,
      vol t = ∫⁻ θ, (∫⁻ s in Ioc 0 t, ENNReal.ofReal ((A θ).indicator (J θ) s)) ∂ν)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < L) :
    vol b * ENNReal.ofReal (modelVolume (-(κ ^ 2)) 3 a) ≤
      vol a * ENNReal.ofReal (modelVolume (-(κ ^ 2)) 3 b) := by
  have h := volume_cross ν J A (modelArea (-(κ ^ 2)) 3) vol hJ
    (fun t ht => bsa02_modelArea_pos κ ht.1) hdown
    (fun θ => antitoneOn_div_modelArea κ (hratio θ)) hmeas
    (modelArea_continuous _ _).measurable
    (fun _ _ => (modelArea_continuous _ _).integrableOn_Ioc) hpolar ha hab hb
  rwa [lintegral_modelArea κ ha.le, lintegral_modelArea κ (ha.le.trans hab)] at h

theorem bsa02_modelVolume_cross_endpoint {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (J : Θ → ℝ → ℝ) (A : Θ → Set ℝ) (κ : ℝ) {L : ℝ} (vol : ℝ → ℝ≥0∞)
    (hJ : ∀ θ t, 0 ≤ J θ t) (hdown : ∀ θ a b, 0 < a → a ≤ b → b ∈ A θ → a ∈ A θ)
    (hratio : ∀ θ, AntitoneOn (fun t => J θ t / modelRadius (-(κ ^ 2)) t ^ 2) (A θ ∩ Ioo 0 L))
    (hmeas : ∀ θ, Measurable ((A θ).indicator (J θ)))
    (hpolar : ∀ t ∈ Ioo 0 L,
      vol t = ∫⁻ θ, (∫⁻ s in Ioc 0 t, ENNReal.ofReal ((A θ).indicator (J θ) s)) ∂ν)
    (hcont : vol L = ⨆ b ∈ Ioo 0 L, vol b) {a : ℝ} (ha : 0 < a) (haL : a < L) :
    vol L * ENNReal.ofReal (modelVolume (-(κ ^ 2)) 3 a) ≤
      vol a * ENNReal.ofReal (modelVolume (-(κ ^ 2)) 3 L) := by
  have h := bsa02_volume_cross_endpoint ν J A (modelArea (-(κ ^ 2)) 3) vol hJ
    (fun t ht => bsa02_modelArea_pos κ ht.1) hdown
    (fun θ => antitoneOn_div_modelArea κ (hratio θ)) hmeas
    (modelArea_continuous _ _).measurable
    (fun _ _ => (modelArea_continuous _ _).integrableOn_Ioc) hpolar hcont ha haL
  rwa [lintegral_modelArea κ ha.le, lintegral_modelArea κ (ha.trans haL).le] at h

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
