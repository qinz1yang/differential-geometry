module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace MeasureTheory

theorem tendsto_integral_le_integral_of_nonpos
    {A : Type*} [MeasurableSpace A] {mu : Measure A}
    {F : Nat → A → Real} {f : A → Real} {L : Real}
    (hF : ∀ n, Integrable (F n) mu) (hf : Integrable f mu)
    (hF_nonpos : ∀ n, ∀ᵐ x ∂mu, F n x ≤ 0)
    (hlim : ∀ᵐ x ∂mu, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hint : Tendsto (fun n ↦ ∫ x, F n x ∂mu) atTop (𝓝 L)) :
    L ≤ ∫ x, f x ∂mu := by
  have hall : ∀ᵐ x ∂mu, ∀ n, F n x ≤ 0 :=
    ae_all_iff.mpr hF_nonpos
  have hf_nonpos : ∀ᵐ x ∂mu, f x ≤ 0 := by
    filter_upwards [hall, hlim] with x hx hxlim
    exact le_of_tendsto hxlim (Eventually.of_forall hx)
  have hL : L ≤ 0 := le_of_tendsto hint
    (Eventually.of_forall fun n ↦ integral_nonpos_of_ae (hF_nonpos n))
  have hfatou := lintegral_liminf_le' (μ := mu) (u := atTop)
    (f := fun n x ↦ ENNReal.ofReal (-F n x))
    (fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (hF n).neg.aestronglyMeasurable.aemeasurable)
  have hpoint : (fun x ↦ liminf (fun n ↦ ENNReal.ofReal (-F n x)) atTop) =ᵐ[mu]
      (fun x ↦ ENNReal.ofReal (-f x)) := by
    filter_upwards [hlim] with x hx
    exact (ENNReal.tendsto_ofReal hx.neg).liminf_eq
  have hlimint : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (-F n x) ∂mu)
      atTop (𝓝 (ENNReal.ofReal (-L))) := by
    have heq : (fun n ↦ ∫⁻ x, ENNReal.ofReal (-F n x) ∂mu) =
        (fun n ↦ ENNReal.ofReal (-(∫ x, F n x ∂mu))) := by
      funext n
      have heq := ofReal_integral_eq_lintegral_ofReal (hF n).neg
        ((hF_nonpos n).mono fun x hx ↦ neg_nonneg.mpr hx)
      simpa only [Pi.neg_apply, integral_neg] using heq.symm
    rw [heq]
    exact ENNReal.tendsto_ofReal hint.neg
  rw [lintegral_congr_ae hpoint, hlimint.liminf_eq] at hfatou
  have hfeq := ofReal_integral_eq_lintegral_ofReal hf.neg
    (hf_nonpos.mono fun x hx ↦ neg_nonneg.mpr hx)
  simp only [Pi.neg_apply, integral_neg] at hfeq
  rw [← hfeq] at hfatou
  have hreal := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hfatou
  rw [ENNReal.toReal_ofReal (neg_nonneg.mpr (integral_nonpos_of_ae hf_nonpos)),
    ENNReal.toReal_ofReal (neg_nonneg.mpr hL)] at hreal
  linarith

theorem tendsto_integral_le_integral_of_eventually_le
    {A : Type*} [MeasurableSpace A] {mu : Measure A}
    {F : Nat → A → Real} {f B : A → Real} {L : Real}
    (hF : ∀ n, Integrable (F n) mu) (hf : Integrable f mu) (hB : Integrable B mu)
    (hF_le : ∀ᶠ n in atTop, ∀ᵐ x ∂mu, F n x ≤ B x)
    (hlim : ∀ᵐ x ∂mu, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hint : Tendsto (fun n ↦ ∫ x, F n x ∂mu) atTop (𝓝 L)) :
    L ≤ ∫ x, f x ∂mu := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hF_le
  have hlimsub : ∀ᵐ x ∂mu, Tendsto (fun n ↦ F (n + N) x - B x)
      atTop (𝓝 (f x - B x)) := by
    filter_upwards [hlim] with x hx
    exact (hx.comp (tendsto_add_atTop_nat N)).sub_const (B x)
  have hintsub : Tendsto (fun n ↦ ∫ x, F (n + N) x - B x ∂mu)
      atTop (𝓝 (L - ∫ x, B x ∂mu)) := by
    have hraw := (hint.comp (tendsto_add_atTop_nat N)).sub_const (∫ x, B x ∂mu)
    apply hraw.congr
    intro n
    exact (integral_sub (hF (n + N)) hB).symm
  have hbound := tendsto_integral_le_integral_of_nonpos
    (fun n ↦ (hF (n + N)).sub hB) (hf.sub hB)
    (fun n ↦ (hN (n + N) (Nat.le_add_left N n)).mono
      fun x hx ↦ sub_nonpos.mpr hx) hlimsub hintsub
  simp only [Pi.sub_apply] at hbound
  rw [integral_sub hf hB] at hbound
  linarith

theorem lowerSemicontinuousAt_integral_of_continuousAt_of_integrable_le
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {x₀ : X} {μ : Measure ℝ} {s : Set ℝ}
    (_hs : MeasurableSet s) (_hμ : μ s ≠ ∞) {f : X → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : Integrable g (μ.restrict s))
    (hgf : ∀ x, ∀ᵐ r ∂(μ.restrict s), g r ≤ f x r)
    (hf : ∀ x, Integrable (f x) (μ.restrict s))
    (hcont : ∀ᵐ r ∂(μ.restrict s), ContinuousAt (fun x => f x r) x₀) :
    LowerSemicontinuousAt (fun x => ∫ r in s, f x r ∂μ) x₀ := by
  let F : X → ℝ → ℝ := fun x r => f x r - g r
  let J : X → ℝ := fun x => ∫ r in s, F x r ∂μ
  let c : ℝ := ∫ r in s, g r ∂μ
  have hFint : ∀ x, Integrable (F x) (μ.restrict s) := fun x => (hf x).sub hg
  have hF_nonneg : ∀ x, 0 ≤ᵐ[μ.restrict s] F x := fun x =>
    (hgf x).mono fun r hr => sub_nonneg.mpr hr
  have hJ_nonneg : ∀ x, 0 ≤ J x := fun x =>
    integral_nonneg_of_ae (hF_nonneg x)
  have hcontF : ∀ᵐ r ∂(μ.restrict s),
      ContinuousAt (fun x => ENNReal.ofReal (F x r)) x₀ := by
    filter_upwards [hcont] with r hr
    exact ENNReal.continuous_ofReal.continuousAt.comp (hr.sub continuousAt_const)
  have hlim : ∀ᵐ r ∂(μ.restrict s),
      liminf (fun x => ENNReal.ofReal (F x r)) (𝓝 x₀) = ENNReal.ofReal (F x₀ r) := by
    filter_upwards [hcontF] with r hr
    exact hr.tendsto.liminf_eq
  have hlintegral : ∀ x,
      ∫⁻ r in s, ENNReal.ofReal (F x r) ∂μ = ENNReal.ofReal (J x) := by
    intro x
    exact (ofReal_integral_eq_lintegral_ofReal (μ := μ.restrict s)
      (hFint x) (hF_nonneg x)).symm
  have hleft : ∫⁻ r in s, ENNReal.ofReal (F x₀ r) ∂μ =
      ∫⁻ r in s, liminf (fun x => ENNReal.ofReal (F x r)) (𝓝 x₀) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hlim] with r hr
    exact hr.symm
  have hfatou : ∫⁻ r in s, liminf (fun x => ENNReal.ofReal (F x r)) (𝓝 x₀) ∂μ ≤
      liminf (fun x => ∫⁻ r in s, ENNReal.ofReal (F x r) ∂μ) (𝓝 x₀) :=
    lintegral_liminf_le' (μ := μ.restrict s) (u := 𝓝 x₀)
      (f := fun x r => ENNReal.ofReal (F x r))
      (fun x => (hFint x).aemeasurable.ennreal_ofReal)
  have hbase : ENNReal.ofReal (J x₀) ≤
      liminf (fun x => ENNReal.ofReal (J x)) (𝓝 x₀) := by
    calc
      ENNReal.ofReal (J x₀) = ∫⁻ r in s, ENNReal.ofReal (F x₀ r) ∂μ :=
        (hlintegral x₀).symm
      _ = ∫⁻ r in s, liminf (fun x => ENNReal.ofReal (F x r)) (𝓝 x₀) ∂μ := hleft
      _ ≤ liminf (fun x => ∫⁻ r in s, ENNReal.ofReal (F x r) ∂μ) (𝓝 x₀) := hfatou
      _ = liminf (fun x => ENNReal.ofReal (J x)) (𝓝 x₀) := by
        congr 1
        funext x
        exact hlintegral x
  have hJ_lsc : LowerSemicontinuousAt J x₀ := by
    intro a ha
    by_cases hpos : 0 < J x₀
    · have haJ : ENNReal.ofReal a < ENNReal.ofReal (J x₀) :=
        (ENNReal.ofReal_lt_ofReal_iff hpos).mpr ha
      have hev := eventually_lt_of_lt_liminf (lt_of_lt_of_le haJ hbase)
      filter_upwards [hev] with x hx
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 hx).1
    · have hzero : J x₀ = 0 := le_antisymm (not_lt.mp hpos) (hJ_nonneg x₀)
      have ha0 : a < 0 := by linarith
      filter_upwards [univ_mem] with x _
      linarith [hJ_nonneg x]
  have hIeq : ∀ x, ∫ r in s, f x r ∂μ = J x + c := by
    intro x
    have hsub : J x = ∫ r in s, f x r ∂μ - c := by
      change (∫ r in s, (f x r - g r) ∂μ) = ∫ r in s, f x r ∂μ - c
      rw [integral_sub (hf x) hg]
    linarith
  intro a ha
  change a < ∫ r in s, f x₀ r ∂μ at ha
  have haJ : a - c < J x₀ := by
    rw [hIeq x₀] at ha
    linarith
  have hev := hJ_lsc (a - c) haJ
  filter_upwards [hev] with x hx
  rw [hIeq x]
  linarith

end MeasureTheory

end
