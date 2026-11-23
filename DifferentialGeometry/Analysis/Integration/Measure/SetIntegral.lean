module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory

theorem setLIntegral_eq_of_subset_of_eq_zero_on_sdiff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {s t : Set X} (hst : s ⊆ t) {f : X → ℝ≥0∞}
    (h : ∀ x ∈ t \ s, f x = 0) : ∫⁻ x in t, f x ∂μ = ∫⁻ x in s, f x ∂μ := by
  rw [lintegral_def, lintegral_def]
  refine iSup_congr fun g => iSup_congr fun hg => ?_
  simp only [SimpleFunc.lintegral]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c = 0
  · simp [hc]
  · have hsets : g ⁻¹' {c} ∩ t = g ⁻¹' {c} ∩ s := by
      ext x
      constructor
      · rintro ⟨hx, hxt⟩
        refine ⟨hx, ?_⟩
        by_contra hxs
        have hfx : f x = 0 := h x ⟨hxt, hxs⟩
        have hgx : g x ≤ f x := hg x
        rw [hfx] at hgx
        have hgx' : g x = c := by simpa using hx
        have hg0 : g x = 0 := le_antisymm hgx (by simp)
        exact hc (hgx'.symm.trans hg0)
      · rintro ⟨hx, hxs⟩
        exact ⟨hx, hst hxs⟩
    rw [Measure.restrict_apply (g.measurableSet_preimage {c}),
      Measure.restrict_apply (g.measurableSet_preimage {c}), hsets]

end MeasureTheory

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Integration

theorem setLIntegral_eq_zero_of_forall_mem_eq_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {s : Set X} {f : X → ℝ≥0∞} (hf : ∀ x ∈ s, f x = 0) :
    ∫⁻ x in s, f x ∂μ = 0 := by
  have h := MeasureTheory.setLIntegral_eq_of_subset_of_eq_zero_on_sdiff μ
    (s := ∅) (t := s) (f := f) (empty_subset s) (fun x hx => hf x hx.1)
  simpa using h

end DifferentialGeometry.Analysis.Integration
