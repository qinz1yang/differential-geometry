/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Density.RadonNikodymDecomposition

public section

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Integration.Measure

open DifferentialGeometry.Analysis.GeometricMeasure.Covering

theorem radon_nikodym_eq_lintegral_upperDensity_add_restrict
    {X : Type*} [MetricSpace X] (μ μ₀ : OuterMeasure X)
    (hμ : OuterMeasure.IsBorelRegular μ) (hopenμ : OuterMeasure.IsOpenSigmaFinite μ)
    (hμ₀ : OuterMeasure.IsBorelRegular μ₀) (hopenμ₀ : OuterMeasure.IsOpenSigmaFinite μ₀)
    (hV₀ : HasSymmetricVitaliProperty μ₀) :
    (∀ᵐ x ∂μ₀, Tendsto (fun ρ : ℝ => μ (closedBall x ρ) / μ₀ (closedBall x ρ)) (𝓝[>] 0)
      (𝓝 (outerRelativeUpperDensity μ μ₀ x))) ∧
    ((∀ E : Set X, μ₀ E = 0 → μ E = 0) →
      ∀ A : Set X, MeasurableSet[borel X] A →
        μ A = ∫⁻ x in A, outerRelativeUpperDensity μ μ₀ x
          ∂(@OuterMeasure.toMeasure X μ₀.caratheodory μ₀ le_rfl)) ∧
    (∃ Z : Set X, MeasurableSet[borel X] Z ∧ μ₀ Z = 0 ∧
      ∀ A : Set X, MeasurableSet[borel X] A →
        μ A = (∫⁻ x in A, outerRelativeUpperDensity μ μ₀ x
          ∂(@OuterMeasure.toMeasure X μ₀.caratheodory μ₀ le_rfl)) + μ (Z ∩ A)) ∧
    (HasSymmetricVitaliProperty μ →
      μ₀ {x | Tendsto (fun ρ : ℝ => μ (closedBall x ρ) / μ₀ (closedBall x ρ)) (𝓝[>] 0) (𝓝 ∞)} = 0 ∧
      ∀ A : Set X, MeasurableSet[borel X] A →
        μ A = (∫⁻ x in A, outerRelativeUpperDensity μ μ₀ x
          ∂(@OuterMeasure.toMeasure X μ₀.caratheodory μ₀ le_rfl)) +
          μ ({x | Tendsto (fun ρ : ℝ => μ (closedBall x ρ) / μ₀ (closedBall x ρ)) (𝓝[>] 0)
            (𝓝 ∞)} ∩ A)) := by
  have hle : borel X ≤ μ₀.caratheodory := hμ₀.borel_le_caratheodory
  have htrim : (@OuterMeasure.toMeasure X μ₀.caratheodory μ₀ le_rfl).trim hle =
      hμ₀.toBorelMeasure := by
    refine @Measure.ext X (borel X) _ _ fun s hs => ?_
    rw [trim_measurableSet_eq hle hs]
    exact (toMeasure_apply (ms := μ₀.caratheodory) μ₀ le_rfl (hle s hs)).trans
      (@MeasureTheory.toMeasure_apply X (borel X) μ₀ hμ₀.1 s hs).symm
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  have hmeas : AEMeasurable (outerRelativeUpperDensity μ μ₀)
      ((@OuterMeasure.toMeasure X μ₀.caratheodory μ₀ le_rfl).trim hle) := by
    rw [htrim]
    exact (Measure.measurable_rnDeriv _ _).aemeasurable.congr
      (ae_outerRelativeUpperDensity_eq_rnDeriv μ μ₀ hμ hμ₀ hopenμ hopenμ₀ hV₀).symm
  have hint : ∀ A : Set X, MeasurableSet[borel X] A →
      ∫⁻ x in A, outerRelativeUpperDensity μ μ₀ x ∂hμ₀.toBorelMeasure =
        ∫⁻ x in A, outerRelativeUpperDensity μ μ₀ x
          ∂(@OuterMeasure.toMeasure X μ₀.caratheodory μ₀ le_rfl) := by
    intro A hA
    rw [← htrim]
    exact setLIntegral_trim_ae hle hmeas hA
  refine ⟨?_, fun hAC A hA => ?_, ?_, fun hV => ?_⟩
  · obtain ⟨S, -, hS, hconv, -⟩ :=
      relativeDensity_lt_top_of_rnDeriv μ μ₀ hμ hμ₀ hopenμ hopenμ₀ hV₀
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hS
    by_contra hxS
    exact hx (hconv x hxS).1
  · rw [← hint A hA]
    exact rnDeriv_eq_upperDensity μ μ₀ hμ hμ₀ hopenμ hopenμ₀ hV₀ hAC hA
  · obtain ⟨Z, hZ, hμ₀Z, hdec⟩ :=
      lebesgue_decomposition μ μ₀ hμ hμ₀ hopenμ hopenμ₀ hV₀
    refine ⟨Z, hZ, hμ₀Z, fun A hA => ?_⟩
    have h := hdec A hA
    rw [OuterMeasure.restrict_apply, inter_comm, hint A hA] at h
    exact h
  · obtain ⟨hnull, hdec⟩ :=
      lebesgue_decomposition_infiniteDensitySet μ μ₀ hμ hμ₀ hopenμ hopenμ₀ hV₀ hV
    refine ⟨hnull, fun A hA => ?_⟩
    have h := hdec A hA
    rw [OuterMeasure.restrict_apply, inter_comm, hint A hA] at h
    exact h

end DifferentialGeometry.Analysis.Integration.Measure
