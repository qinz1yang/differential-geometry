module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem integral_radial_set_eq_integral_polar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℂ → E) {s : Set ℝ} (hs : MeasurableSet s) (hs0 : s ⊆ Set.Ioi 0) :
    (∫ z in {z : ℂ | ‖z‖ ∈ s}, F z) =
      ∫ p in s ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • F (Complex.polarCoord.symm p) := by
  let A : Set ℂ := {z | ‖z‖ ∈ s}
  let B : Set (ℝ × ℝ) := s ×ˢ (univ : Set ℝ)
  have hA : MeasurableSet A := hs.preimage continuous_norm.measurable
  have hB : MeasurableSet B := hs.prod MeasurableSet.univ
  rw [← integral_indicator hA, ← Complex.integral_comp_polarCoord_symm]
  have heq : (∫ p in polarCoord.target, p.1 • A.indicator F (Complex.polarCoord.symm p)) =
      ∫ p in polarCoord.target, B.indicator
        (fun p => p.1 • F (Complex.polarCoord.symm p)) p := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    have hp₀ : 0 < p.1 := hp.1
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp₀]
    have hm : Complex.polarCoord.symm p ∈ A ↔ p ∈ B := by
      constructor
      · intro h
        simpa only [A, B, Set.mem_ofPred_eq, hnorm, mem_prod, mem_univ, and_true] using h
      · intro h
        simpa only [A, B, Set.mem_ofPred_eq, hnorm, mem_prod, mem_univ, and_true] using h
    by_cases h : p ∈ B
    · simp only [indicator_of_mem (hm.mpr h), indicator_of_mem h]
    · simp only [indicator_of_notMem (mt hm.mp h), indicator_of_notMem h, smul_zero]
  rw [heq, setIntegral_indicator hB]
  have hset : polarCoord.target ∩ B = s ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    simp only [polarCoord_target, B, mem_inter_iff, mem_prod, mem_Ioi, mem_univ,
      and_true, mem_Ioo]
    constructor
    · rintro ⟨⟨_, hθ⟩, hp⟩
      exact ⟨hp, hθ⟩
    · rintro ⟨hp, hθ⟩
      exact ⟨⟨hs0 hp, hθ⟩, hp⟩
  rw [hset]

private theorem integrableOn_radial_polar_of_integrableOn_radial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℂ → E} {s : Set ℝ} (hs : MeasurableSet s) (hs0 : s ⊆ Set.Ioi 0)
    (hF : IntegrableOn F {z : ℂ | ‖z‖ ∈ s}) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • F (Complex.polarCoord.symm p))
      (s ×ˢ Ioo (-Real.pi) Real.pi) := by
  let A : Set ℂ := {z | ‖z‖ ∈ s}
  let f : ℂ → E := A.indicator F
  have hA : MeasurableSet A := hs.preimage continuous_norm.measurable
  have hfi : Integrable f := (integrable_indicator_iff hA).mpr hF
  let G : ℝ × ℝ → E := f ∘ Complex.measurableEquivRealProd.symm
  have hG : Integrable G :=
    Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable hfi
  have hpolar := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarCoord.open_target.measurableSet
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn G).mp hG.integrableOn
  have hsub : s ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hs0 hr, hθ⟩
  apply (hpolar.mono_set hsub).congr
  filter_upwards [ae_restrict_mem (hs.prod measurableSet_Ioo)] with p hp
  have hp' : p.1 ∈ s ∧ p.2 ∈ Ioo (-Real.pi) Real.pi := by
    simpa only [mem_prod] using hp
  have hpos : 0 < p.1 := hs0 hp'.1
  have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hpos]
  have hz : Complex.polarCoord.symm p ∈ A := by
    simpa only [A, Set.mem_ofPred_eq, hnorm] using hp'.1
  simp only [det_fderivPolarCoordSymm, abs_of_pos hpos, G, Function.comp_apply,
    Complex.measurableEquivRealProd_symm_polarCoord_symm_apply, f, indicator_of_mem hz]

theorem integral_radial_set_eq_integral_circle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℂ → E) {s : Set ℝ} (hs : MeasurableSet s) (hs0 : s ⊆ Set.Ioi 0)
    (hF : IntegrableOn F {z : ℂ | ‖z‖ ∈ s}) :
    (∫ z in {z : ℂ | ‖z‖ ∈ s}, F z) =
      ∫ r in s, r • ∫ θ in Ioo (-Real.pi) Real.pi, F (circleMap 0 r θ) := by
  rw [integral_radial_set_eq_integral_polar F hs hs0]
  rw [Measure.volume_eq_prod]
  rw [setIntegral_prod _ (integrableOn_radial_polar_of_integrableOn_radial hs hs0 hF)]
  apply setIntegral_congr_fun hs
  intro r hr
  have hp (θ : ℝ) : Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  simp_rw [hp, integral_smul]

end DifferentialGeometry.Analysis

end
