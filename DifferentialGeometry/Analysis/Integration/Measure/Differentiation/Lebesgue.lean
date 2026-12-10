/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Density.Differentiation

public section

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Integration.Measure.Differentiation

open DifferentialGeometry.Analysis.GeometricMeasure.Covering

theorem general_density_theorem
    {X : Type*} [MetricSpace X] (μ : OuterMeasure X)
    (hμ : OuterMeasure.IsBorelRegular μ) (hopen : OuterMeasure.IsOpenSigmaFinite μ)
    (hV : HasSymmetricVitaliProperty μ) (A : Set X) (hA : μ.IsCaratheodory A) :
    (∀ᵐ x ∂μ, x ∈ A →
      Tendsto (fun ρ : ℝ => μ (A ∩ closedBall x ρ) / μ (closedBall x ρ))
        (𝓝[>] 0) (𝓝 1)) ∧
    (∀ᵐ x ∂μ, x ∉ A →
      Tendsto (fun ρ : ℝ => μ (A ∩ closedBall x ρ) / μ (closedBall x ρ))
        (𝓝[>] 0) (𝓝 0)) := by
  have h : ∀ᵐ x ∂μ, Tendsto (fun ρ : ℝ => μ (A ∩ closedBall x ρ) / μ (closedBall x ρ))
      (𝓝[>] 0) (𝓝 (A.indicator (fun _ => (1 : ℝ≥0∞)) x)) := by
    have h := relativeDensity_tendsto_indicator μ hμ hopen hV hA
    rw [ae_iff] at h ⊢
    rwa [hμ.toBorelMeasure_apply_all] at h
  refine ⟨?_, ?_⟩
  · filter_upwards [h] with x hx hxA
    simpa only [indicator_of_mem hxA] using hx
  · filter_upwards [h] with x hx hxA
    simpa only [indicator_of_notMem hxA] using hx

theorem lebesgue_differentiation
    {X : Type*} [MetricSpace X] (μ : OuterMeasure X)
    (hμ : OuterMeasure.IsBorelRegular μ) (hopen : OuterMeasure.IsOpenSigmaFinite μ)
    (hV : HasSymmetricVitaliProperty μ) (f : X → ℝ) (hf : Measurable[μ.caratheodory] f)
    (hloc : ∀ x : X, ∃ ρ > 0,
      ∫⁻ y in closedBall x ρ, ENNReal.ofReal |f y| ∂(@OuterMeasure.toMeasure X μ.caratheodory μ le_rfl) < ∞) :
    ∀ᵐ x ∂μ, Tendsto
      (fun ρ : ℝ => (μ (closedBall x ρ)).toReal⁻¹ *
        ∫ y in closedBall x ρ, f y ∂(@OuterMeasure.toMeasure X μ.caratheodory μ le_rfl))
      (𝓝[>] 0) (𝓝 (f x)) := by
  have hm : borel X ≤ μ.caratheodory := hμ.borel_le_caratheodory
  have hball : ∀ (x : X) (ρ : ℝ), MeasurableSet[borel X] (closedBall x ρ) := fun _ _ =>
    (MeasurableSpace.measurableSet_generateFrom isClosed_closedBall.isOpen_compl).of_compl
  have htrim : (@OuterMeasure.toMeasure X μ.caratheodory μ le_rfl).trim hm = hμ.toBorelMeasure := by
    refine @Measure.ext X (borel X) _ _ fun s hs => ?_
    rw [trim_measurableSet_eq hm hs]
    exact (toMeasure_apply (ms := μ.caratheodory) μ le_rfl (hm s hs)).trans
      (@MeasureTheory.toMeasure_apply X (borel X) μ hμ.1 s hs).symm
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  have hfae : AEMeasurable f hμ.toBorelMeasure :=
    hμ.aemeasurable_of_caratheodory hopen hf
  have hlint : ∀ x ρ, ∫⁻ y in closedBall x ρ, ENNReal.ofReal |f y| ∂hμ.toBorelMeasure =
      ∫⁻ y in closedBall x ρ, ENNReal.ofReal |f y|
        ∂(@OuterMeasure.toMeasure X μ.caratheodory μ le_rfl) := by
    intro x ρ
    rw [← htrim]
    refine setLIntegral_trim_ae hm ?_ (hball x ρ)
    rw [htrim]
    exact (continuous_abs.measurable.comp_aemeasurable hfae).ennreal_ofReal
  have hint : ∀ x ρ, ∫ y in closedBall x ρ, f y ∂hμ.toBorelMeasure =
      ∫ y in closedBall x ρ, f y ∂(@OuterMeasure.toMeasure X μ.caratheodory μ le_rfl) := by
    intro x ρ
    rw [← htrim, restrict_trim hm _ (hball x ρ), ← integral_trim_ae hm]
    rw [← restrict_trim hm _ (hball x ρ), htrim]
    exact hfae.aestronglyMeasurable.restrict
  have h := locallyIntegrable_tendsto_average_of_caratheodory μ hμ hopen hV hf fun x => by
    obtain ⟨ρ, hρ, hfin⟩ := hloc x
    exact ⟨ρ, hρ, (hlint x ρ).trans_lt hfin⟩
  rw [ae_iff] at h ⊢
  rw [hμ.toBorelMeasure_apply_all] at h
  simpa only [hint] using h

end DifferentialGeometry.Analysis.Integration.Measure.Differentiation
