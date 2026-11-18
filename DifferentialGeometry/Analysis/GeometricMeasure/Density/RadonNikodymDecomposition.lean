/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Density.RadonNikodym

@[expose] public section

open Filter Metric Set
open scoped ENNReal Topology

namespace MeasureTheory

open DifferentialGeometry.Analysis.GeometricMeasure.Covering

variable {X : Type*} [MetricSpace X]

section Borel

local instance : MeasurableSpace X := borel X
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
