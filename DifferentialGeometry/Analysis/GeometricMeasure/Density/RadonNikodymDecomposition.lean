/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Density.Differentiation
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section

section

open Filter Metric Set
open scoped ENNReal Topology

namespace MeasureTheory

open DifferentialGeometry.Analysis.GeometricMeasure.Covering

variable {X : Type*} [MetricSpace X]

theorem OuterMeasure.IsOpenSigmaFinite.mono {μ ν : OuterMeasure X}
    (hμ : OuterMeasure.IsOpenSigmaFinite μ) (hνμ : ν ≤ μ) :
    OuterMeasure.IsOpenSigmaFinite ν := by
  obtain ⟨U, hU, hcover⟩ := (OuterMeasure.isOpenSigmaFinite_iff μ).mp hμ
  exact (OuterMeasure.isOpenSigmaFinite_iff ν).mpr ⟨U, fun j => ⟨(hU j).1,
    (hνμ _).trans_lt (hU j).2⟩, hcover⟩

section Borel

local instance RelativeDensity.instMeasurableSpace : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

private theorem ae_tendsto_setLIntegral_div_of_openSigmaFinite_withDensity
    (ν : Measure X) (hopenν : OuterMeasure.IsOpenSigmaFinite ν.toOuterMeasure)
    (hV : HasSymmetricVitaliProperty ν.toOuterMeasure)
    {f : X → ℝ≥0∞} (hf : Measurable f)
    (hopenf : OuterMeasure.IsOpenSigmaFinite (ν.withDensity f).toOuterMeasure) :
    ∀ᵐ x ∂ν, Tendsto (fun r : ℝ => (∫⁻ y in closedBall x r, f y ∂ν) /
      ν (closedBall x r)) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  obtain ⟨U, hU, hcover⟩ := (OuterMeasure.isOpenSigmaFinite_iff _).mp hopenf
  have hlocal : ∀ j : ℕ, ∀ᵐ x ∂ν, x ∈ U j →
      Tendsto (fun r : ℝ => (∫⁻ y in closedBall x r, f y ∂ν) /
        ν (closedBall x r)) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    intro j
    have hfin : ∫⁻ y, (U j).indicator f y ∂ν ≠ ∞ := by
      rw [lintegral_indicator (hU j).1.measurableSet]
      simpa only [Measure.toOuterMeasure_apply, withDensity_apply _ (hU j).1.measurableSet]
        using (hU j).2.ne
    filter_upwards [ae_tendsto_setLIntegral_div_of_measurable ν hopenν hV
      (hf.indicator (hU j).1.measurableSet) hfin] with x hx hxU
    rw [indicator_of_mem hxU] at hx
    apply hx.congr'
    obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp ((hU j).1.mem_nhds hxU)
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    congr 1
    exact setLIntegral_congr_fun measurableSet_closedBall fun y hy =>
      indicator_of_mem (hRU ((closedBall_subset_closedBall hr.2.le) hy)) f
  filter_upwards [ae_all_iff.mpr hlocal] with x hx
  obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
  exact hx j hxj

private theorem ae_tendsto_outerRelativeDensityQuotient_zero_of_mutuallySingular
    (μ ν : Measure X) (hopenμ : OuterMeasure.IsOpenSigmaFinite μ.toOuterMeasure)
    (hopenν : OuterMeasure.IsOpenSigmaFinite ν.toOuterMeasure)
    (hV : HasSymmetricVitaliProperty ν.toOuterMeasure) (hsing : μ ⟂ₘ ν) :
    ∀ᵐ x ∂ν, Tendsto (outerRelativeDensityQuotient μ.toOuterMeasure ν.toOuterMeasure x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hμ := OuterMeasure.measure_toOuterMeasure_isBorelRegular μ
  have hν := OuterMeasure.measure_toOuterMeasure_isBorelRegular ν
  obtain ⟨S, _, hμS, hνSc⟩ := hsing
  have hnull := measure_pos_outerRelativeUpperDensity_inter_eq_zero
    μ.toOuterMeasure ν.toOuterMeasure hμ hν hopenμ hopenν hV S hμS
  have hden : ∀ᵐ x ∂ν, x ∈ S →
      outerRelativeUpperDensity μ.toOuterMeasure ν.toOuterMeasure x = 0 := by
    rw [ae_iff]
    simpa only [not_imp, Measure.toOuterMeasure_apply] using hnull
  have hSae : ∀ᵐ x ∂ν, x ∈ S := by
    rw [ae_iff]
    exact hνSc
  filter_upwards [hden, hSae] with x hx hxS
  exact tendsto_outerRelativeDensityQuotient_zero_of_upperDensity_zero _ _ _ (hx hxS)

theorem ae_tendsto_outerRelativeDensityQuotient_rnDeriv
    (μ ν : Measure X) (hopenμ : OuterMeasure.IsOpenSigmaFinite μ.toOuterMeasure)
    (hopenν : OuterMeasure.IsOpenSigmaFinite ν.toOuterMeasure)
    (hV : HasSymmetricVitaliProperty ν.toOuterMeasure) :
    ∀ᵐ x ∂ν, Tendsto (outerRelativeDensityQuotient μ.toOuterMeasure ν.toOuterMeasure x)
      (𝓝[>] (0 : ℝ)) (𝓝 (μ.rnDeriv ν x)) := by
  have hμ := OuterMeasure.measure_toOuterMeasure_isBorelRegular μ
  have hν := OuterMeasure.measure_toOuterMeasure_isBorelRegular ν
  have hμeq : hμ.toBorelMeasure = μ := by ext S _; exact hμ.toBorelMeasure_apply_all S
  have hνeq : hν.toBorelMeasure = ν := by ext S _; exact hν.toBorelMeasure_apply_all S
  let _ : SigmaFinite μ := hμeq ▸ hμ.toBorelMeasure_sigmaFinite hopenμ
  let _ : SigmaFinite ν := hνeq ▸ hν.toBorelMeasure_sigmaFinite hopenν
  have hopenS : OuterMeasure.IsOpenSigmaFinite (μ.singularPart ν).toOuterMeasure :=
    hopenμ.mono (by
      intro S
      simpa only [Measure.toOuterMeasure_apply] using μ.singularPart_le ν S)
  have hopenD : OuterMeasure.IsOpenSigmaFinite (ν.withDensity (μ.rnDeriv ν)).toOuterMeasure :=
    hopenμ.mono (by
      intro S
      simpa only [Measure.toOuterMeasure_apply] using μ.withDensity_rnDeriv_le ν S)
  filter_upwards [ae_tendsto_outerRelativeDensityQuotient_zero_of_mutuallySingular
    (μ.singularPart ν) ν hopenS hopenν hV (μ.mutuallySingular_singularPart ν),
    ae_tendsto_setLIntegral_div_of_openSigmaFinite_withDensity ν hopenν hV
      (μ.measurable_rnDeriv ν) hopenD] with x hxS hxD
  have ht := hxS.add hxD
  simp only [zero_add] at ht
  apply ht.congr
  intro r
  simp only [outerRelativeDensityQuotient, Measure.toOuterMeasure_apply]
  rw [← withDensity_apply _ measurableSet_closedBall, ← ENNReal.add_div,
    ← Measure.add_apply, ← μ.haveLebesgueDecomposition_add ν]

theorem ae_outerRelativeDensityQuotient_tendsto_rnDeriv
    (μ ν : OuterMeasure X) (hμ : OuterMeasure.IsBorelRegular μ)
    (hν : OuterMeasure.IsBorelRegular ν) (hopenμ : OuterMeasure.IsOpenSigmaFinite μ)
    (hopenν : OuterMeasure.IsOpenSigmaFinite ν) (hV : HasSymmetricVitaliProperty ν) :
    ∀ᵐ x ∂hν.toBorelMeasure, Tendsto (outerRelativeDensityQuotient μ ν x)
      (𝓝[>] (0 : ℝ)) (𝓝 (hμ.toBorelMeasure.rnDeriv hν.toBorelMeasure x)) := by
  simpa only [hμ.toOuterMeasure_toBorelMeasure, hν.toOuterMeasure_toBorelMeasure] using
    ae_tendsto_outerRelativeDensityQuotient_rnDeriv hμ.toBorelMeasure hν.toBorelMeasure
      (by simpa only [hμ.toOuterMeasure_toBorelMeasure] using hopenμ)
      (by simpa only [hν.toOuterMeasure_toBorelMeasure] using hopenν)
      (by simpa only [hν.toOuterMeasure_toBorelMeasure] using hV)

theorem OuterMeasure.IsBorelRegular.exists_borel_null_exception
    {μ : OuterMeasure X} (hμ : OuterMeasure.IsBorelRegular μ) {P : X → Prop}
    (hP : ∀ᵐ x ∂hμ.toBorelMeasure, P x) :
    ∃ S : Set X, MeasurableSet S ∧ μ S = 0 ∧ ∀ x ∉ S, P x := by
  have hnull : μ {x | ¬ P x} = 0 := by
    simpa only [ae_iff, hμ.toBorelMeasure_apply_all] using hP
  obtain ⟨S, hsub, hS, heq⟩ := hμ.exists_borel_superset {x | ¬ P x}
  exact ⟨S, hS, heq.trans hnull, fun x hx => by
    by_contra hnot
    exact hx (hsub hnot)⟩

theorem relativeDensity_lt_top_of_rnDeriv
    (μ ν : OuterMeasure X) (hμ : OuterMeasure.IsBorelRegular μ)
    (hν : OuterMeasure.IsBorelRegular ν) (hopenμ : OuterMeasure.IsOpenSigmaFinite μ)
    (hopenν : OuterMeasure.IsOpenSigmaFinite ν) (hV : HasSymmetricVitaliProperty ν) :
    ∃ S : Set X, MeasurableSet S ∧ ν S = 0 ∧
      (∀ x ∉ S, Tendsto (outerRelativeDensityQuotient μ ν x)
        (𝓝[>] (0 : ℝ)) (𝓝 (outerRelativeUpperDensity μ ν x)) ∧
        outerRelativeUpperDensity μ ν x < ∞) ∧
      Measurable (fun x : {x // x ∉ S} => outerRelativeUpperDensity μ ν (x : X)) := by
  let _ : SigmaFinite hμ.toBorelMeasure := hμ.toBorelMeasure_sigmaFinite hopenμ
  have hae : ∀ᵐ x ∂hν.toBorelMeasure,
      Tendsto (outerRelativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ))
        (𝓝 (hμ.toBorelMeasure.rnDeriv hν.toBorelMeasure x)) ∧
      hμ.toBorelMeasure.rnDeriv hν.toBorelMeasure x < ∞ :=
    (ae_outerRelativeDensityQuotient_tendsto_rnDeriv μ ν hμ hν hopenμ hopenν hV).and
      (hμ.toBorelMeasure.rnDeriv_lt_top hν.toBorelMeasure)
  obtain ⟨S, hS, hνS, hpoint⟩ := hν.exists_borel_null_exception hae
  have heq : ∀ x ∉ S, outerRelativeUpperDensity μ ν x =
      hμ.toBorelMeasure.rnDeriv hν.toBorelMeasure x := fun x hx => (hpoint x hx).1.limsup_eq
  refine ⟨S, hS, hνS, fun x hx => ?_, ?_⟩
  · rw [heq x hx]
    exact hpoint x hx
  · have hfun : (fun x : {x // x ∉ S} => outerRelativeUpperDensity μ ν (x : X)) =
        (fun x : {x // x ∉ S} => hμ.toBorelMeasure.rnDeriv hν.toBorelMeasure (x : X)) :=
      funext fun x => heq x x.property
    rw [hfun]
    exact (hμ.toBorelMeasure.measurable_rnDeriv hν.toBorelMeasure).comp measurable_subtype_coe

theorem ae_outerRelativeDensityQuotient_tendsto_inv_rnDeriv
    (μ ν : OuterMeasure X) (hμ : OuterMeasure.IsBorelRegular μ)
    (hν : OuterMeasure.IsBorelRegular ν) (hopenμ : OuterMeasure.IsOpenSigmaFinite μ)
    (hopenν : OuterMeasure.IsOpenSigmaFinite ν) (hV : HasSymmetricVitaliProperty μ) :
    ∀ᵐ x ∂hμ.toBorelMeasure, Tendsto (outerRelativeDensityQuotient μ ν x)
      (𝓝[>] (0 : ℝ)) (𝓝 ((hν.toBorelMeasure.rnDeriv hμ.toBorelMeasure x)⁻¹)) := by
  have hzero : ∀ᵐ x ∂hμ.toBorelMeasure, x ∉ zeroBallRegion μ := by
    rw [ae_iff, hμ.toBorelMeasure_apply_all]
    simpa only [not_not, ofPred_mem_eq] using hV.zeroBallRegion_eq_zero_of_openSigmaFinite hopenμ
  filter_upwards [ae_outerRelativeDensityQuotient_tendsto_rnDeriv
    ν μ hν hμ hopenν hopenμ hV, hzero] with x hx hxzero
  apply (tendsto_inv_iff.mpr hx).congr'
  filter_upwards [eventually_closedBall_measure_ne_top μ hopenμ x,
    self_mem_nhdsWithin] with r hrfin hrpos
  exact ENNReal.inv_div (Or.inl hrfin) (Or.inl (fun h => hxzero ⟨r, hrpos, h⟩))

theorem relativeDensity_tendsto_rnDeriv
    (μ ν : OuterMeasure X) (hμ : OuterMeasure.IsBorelRegular μ)
    (hν : OuterMeasure.IsBorelRegular ν) (hopenμ : OuterMeasure.IsOpenSigmaFinite μ)
    (hopenν : OuterMeasure.IsOpenSigmaFinite ν) (hV : HasSymmetricVitaliProperty μ) :
    ∃ S : Set X, MeasurableSet S ∧ μ S = 0 ∧
      (∀ x ∉ S, Tendsto (outerRelativeDensityQuotient μ ν x)
        (𝓝[>] (0 : ℝ)) (𝓝 (outerRelativeUpperDensity μ ν x))) ∧
      Measurable (fun x : {x // x ∉ S} => outerRelativeUpperDensity μ ν (x : X)) := by
  obtain ⟨S, hS, hμS, hpoint⟩ := hμ.exists_borel_null_exception
    (ae_outerRelativeDensityQuotient_tendsto_inv_rnDeriv μ ν hμ hν hopenμ hopenν hV)
  have heq : ∀ x ∉ S, outerRelativeUpperDensity μ ν x =
      (hν.toBorelMeasure.rnDeriv hμ.toBorelMeasure x)⁻¹ := fun x hx => (hpoint x hx).limsup_eq
  refine ⟨S, hS, hμS, fun x hx => ?_, ?_⟩
  · rw [heq x hx]
    exact hpoint x hx
  · have hfun : (fun x : {x // x ∉ S} => outerRelativeUpperDensity μ ν (x : X)) =
        (fun x : {x // x ∉ S} => (hν.toBorelMeasure.rnDeriv hμ.toBorelMeasure (x : X))⁻¹) :=
      funext fun x => heq x x.property
    rw [hfun]
    exact ((hν.toBorelMeasure.measurable_rnDeriv hμ.toBorelMeasure).comp
      measurable_subtype_coe).inv

end Borel

end MeasureTheory
end

open Filter Metric Set
open scoped ENNReal Topology

namespace MeasureTheory

open DifferentialGeometry.Analysis.GeometricMeasure.Covering

variable {X : Type*} [MetricSpace X]

section Borel

local instance LebesgueDecomposition.instMeasurableSpace : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

theorem ae_outerRelativeUpperDensity_eq_rnDeriv
    (μ ν : OuterMeasure X) (hμ : OuterMeasure.IsBorelRegular μ)
    (hν : OuterMeasure.IsBorelRegular ν) (hopenμ : OuterMeasure.IsOpenSigmaFinite μ)
    (hopenν : OuterMeasure.IsOpenSigmaFinite ν) (hV : HasSymmetricVitaliProperty ν) :
    outerRelativeUpperDensity μ ν =ᵐ[hν.toBorelMeasure]
      hμ.toBorelMeasure.rnDeriv hν.toBorelMeasure := by
  filter_upwards [ae_outerRelativeDensityQuotient_tendsto_rnDeriv
    μ ν hμ hν hopenμ hopenν hV] with x hx using hx.limsup_eq

theorem rnDeriv_eq_upperDensity
    (μ ν : OuterMeasure X) (hμ : OuterMeasure.IsBorelRegular μ)
    (hν : OuterMeasure.IsBorelRegular ν) (hopenμ : OuterMeasure.IsOpenSigmaFinite μ)
    (hopenν : OuterMeasure.IsOpenSigmaFinite ν) (hV : HasSymmetricVitaliProperty ν)
    (hAC : ∀ E : Set X, ν E = 0 → μ E = 0)
    {A : Set X} (hA : MeasurableSet A) :
    μ A = ∫⁻ x in A, outerRelativeUpperDensity μ ν x ∂hν.toBorelMeasure := by
  let _ : SigmaFinite hμ.toBorelMeasure := hμ.toBorelMeasure_sigmaFinite hopenμ
  let _ : SigmaFinite hν.toBorelMeasure := hν.toBorelMeasure_sigmaFinite hopenν
  have hAC' : hμ.toBorelMeasure ≪ hν.toBorelMeasure := fun E hE => by
    rw [hμ.toBorelMeasure_apply_all]
    exact hAC E (by simpa only [hν.toBorelMeasure_apply_all] using hE)
  calc
    μ A = (hν.toBorelMeasure.withDensity
        (hμ.toBorelMeasure.rnDeriv hν.toBorelMeasure)) A := by
      rw [Measure.withDensity_rnDeriv_eq _ _ hAC', hμ.toBorelMeasure_apply_all]
    _ = ∫⁻ x in A, hμ.toBorelMeasure.rnDeriv hν.toBorelMeasure x ∂hν.toBorelMeasure :=
      withDensity_apply _ hA
    _ = ∫⁻ x in A, outerRelativeUpperDensity μ ν x ∂hν.toBorelMeasure :=
      lintegral_congr_ae (ae_restrict_of_ae
        (ae_outerRelativeUpperDensity_eq_rnDeriv μ ν hμ hν hopenμ hopenν hV).symm)

private theorem density_decomposition_of_singular_separator
    (μ ν : OuterMeasure X) (hμ : OuterMeasure.IsBorelRegular μ)
    (hν : OuterMeasure.IsBorelRegular ν) (hopenμ : OuterMeasure.IsOpenSigmaFinite μ)
    (hopenν : OuterMeasure.IsOpenSigmaFinite ν) (hV : HasSymmetricVitaliProperty ν)
    {Z : Set X} (hνZ : ν Z = 0)
    (hσZ : (hμ.toBorelMeasure.singularPart hν.toBorelMeasure) Zᶜ = 0)
    {A : Set X} (hA : MeasurableSet A) :
    μ A = (∫⁻ x in A, outerRelativeUpperDensity μ ν x ∂hν.toBorelMeasure) +
      (OuterMeasure.restrict Z μ) A := by
  let _ : SigmaFinite hμ.toBorelMeasure := hμ.toBorelMeasure_sigmaFinite hopenμ
  let _ : SigmaFinite hν.toBorelMeasure := hν.toBorelMeasure_sigmaFinite hopenν
  have hsing : hμ.toBorelMeasure.singularPart hν.toBorelMeasure =
      hμ.toBorelMeasure.restrict Z := Measure.singularPart_eq_restrict hσZ
        (by simpa only [hν.toBorelMeasure_apply_all] using hνZ)
  have heq := ae_outerRelativeUpperDensity_eq_rnDeriv μ ν hμ hν hopenμ hopenν hV
  calc
    μ A = (hν.toBorelMeasure.withDensity
        (hμ.toBorelMeasure.rnDeriv hν.toBorelMeasure) +
        hμ.toBorelMeasure.singularPart hν.toBorelMeasure) A := by
      rw [Measure.rnDeriv_add_singularPart, hμ.toBorelMeasure_apply_all]
    _ = (∫⁻ x in A, hμ.toBorelMeasure.rnDeriv hν.toBorelMeasure x ∂hν.toBorelMeasure) +
        (OuterMeasure.restrict Z μ) A := by
      rw [Measure.add_apply, withDensity_apply _ hA, hsing, Measure.restrict_apply hA,
        hμ.toBorelMeasure_apply_all, OuterMeasure.restrict_apply]
    _ = _ := congrArg (· + (OuterMeasure.restrict Z μ) A)
      (lintegral_congr_ae (ae_restrict_of_ae heq.symm))

theorem lebesgue_decomposition
    (μ ν : OuterMeasure X) (hμ : OuterMeasure.IsBorelRegular μ)
    (hν : OuterMeasure.IsBorelRegular ν) (hopenμ : OuterMeasure.IsOpenSigmaFinite μ)
    (hopenν : OuterMeasure.IsOpenSigmaFinite ν) (hV : HasSymmetricVitaliProperty ν) :
    ∃ Z : Set X, MeasurableSet Z ∧ ν Z = 0 ∧
      ∀ A : Set X, MeasurableSet A →
        μ A = (∫⁻ x in A, outerRelativeUpperDensity μ ν x ∂hν.toBorelMeasure) +
          (OuterMeasure.restrict Z μ) A := by
  obtain ⟨E, hE, hσE, hνEc⟩ := hμ.toBorelMeasure.mutuallySingular_singularPart hν.toBorelMeasure
  have hνZ : ν Eᶜ = 0 := by simpa only [hν.toBorelMeasure_apply_all] using hνEc
  refine ⟨Eᶜ, hE.compl, hνZ, fun A hA => ?_⟩
  exact density_decomposition_of_singular_separator μ ν hμ hν hopenμ hopenν hV hνZ
    (by simpa only [compl_compl] using hσE) hA

def outerInfiniteDensitySet (μ ν : OuterMeasure X) : Set X :=
  {x | Tendsto (outerRelativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ)) (𝓝 ∞)}

theorem outerInfiniteDensitySet_eq_zero
    (μ ν : OuterMeasure X) (hμ : OuterMeasure.IsBorelRegular μ)
    (hν : OuterMeasure.IsBorelRegular ν) (hopenμ : OuterMeasure.IsOpenSigmaFinite μ)
    (hopenν : OuterMeasure.IsOpenSigmaFinite ν) (hV : HasSymmetricVitaliProperty ν) :
    ν (outerInfiniteDensitySet μ ν) = 0 := by
  let _ : SigmaFinite hμ.toBorelMeasure := hμ.toBorelMeasure_sigmaFinite hopenμ
  have hae : ∀ᵐ x ∂hν.toBorelMeasure, x ∉ outerInfiniteDensitySet μ ν := by
    filter_upwards [ae_outerRelativeDensityQuotient_tendsto_rnDeriv μ ν hμ hν hopenμ hopenν hV,
      hμ.toBorelMeasure.rnDeriv_lt_top hν.toBorelMeasure] with x hx hfin htop
    exact hfin.ne (tendsto_nhds_unique hx htop)
  simpa only [ae_iff, not_not, ofPred_mem_eq, hν.toBorelMeasure_apply_all] using hae

theorem lebesgue_decomposition_infiniteDensitySet
    (μ ν : OuterMeasure X) (hμ : OuterMeasure.IsBorelRegular μ)
    (hν : OuterMeasure.IsBorelRegular ν) (hopenμ : OuterMeasure.IsOpenSigmaFinite μ)
    (hopenν : OuterMeasure.IsOpenSigmaFinite ν) (hVν : HasSymmetricVitaliProperty ν)
    (hVμ : HasSymmetricVitaliProperty μ) :
    ν (outerInfiniteDensitySet μ ν) = 0 ∧
      ∀ A : Set X, MeasurableSet A →
        μ A = (∫⁻ x in A, outerRelativeUpperDensity μ ν x ∂hν.toBorelMeasure) +
          (OuterMeasure.restrict (outerInfiniteDensitySet μ ν) μ) A := by
  let _ : SigmaFinite hμ.toBorelMeasure := hμ.toBorelMeasure_sigmaFinite hopenμ
  let _ : SigmaFinite hν.toBorelMeasure := hν.toBorelMeasure_sigmaFinite hopenν
  have hνZ := outerInfiniteDensitySet_eq_zero μ ν hμ hν hopenμ hopenν hVν
  have hσac : hμ.toBorelMeasure.singularPart hν.toBorelMeasure ≪ hμ.toBorelMeasure :=
    Measure.absolutelyContinuous_of_le (Measure.singularPart_le _ _)
  have hσae : ∀ᵐ x ∂(hμ.toBorelMeasure.singularPart hν.toBorelMeasure),
      x ∈ outerInfiniteDensitySet μ ν := by
    filter_upwards [hσac.ae_le
      (ae_outerRelativeDensityQuotient_tendsto_inv_rnDeriv μ ν hμ hν hopenμ hopenν hVμ),
      hν.toBorelMeasure.rnDeriv_eq_zero_ae_singularPart hμ.toBorelMeasure] with x hx hz
    change Tendsto (outerRelativeDensityQuotient μ ν x) (𝓝[>] (0 : ℝ)) (𝓝 ∞)
    simpa only [hz, ENNReal.inv_zero] using hx
  have hσZ : (hμ.toBorelMeasure.singularPart hν.toBorelMeasure)
      (outerInfiniteDensitySet μ ν)ᶜ = 0 := by
    rw [ae_iff] at hσae
    exact hσae
  exact ⟨hνZ, fun A hA => density_decomposition_of_singular_separator
    μ ν hμ hν hopenμ hopenν hVν hνZ hσZ hA⟩

end Borel

end MeasureTheory
