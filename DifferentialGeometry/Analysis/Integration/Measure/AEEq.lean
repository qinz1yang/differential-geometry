module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict

@[expose] public section

open MeasureTheory Filter

namespace DifferentialGeometry.Analysis.Integration.Measure

theorem ae_eq_of_ae_eq_restrict_of_eqOn_compl
    {X : Type*} [MeasurableSpace X] {mu : Measure X}
    {f h : X → ℝ} {s : Set X} (hs : MeasurableSet s)
    (h_restrict : f =ᵐ[mu.restrict s] h)
    (h_compl : ∀ x, x ∉ s → f x = h x) :
    f =ᵐ[mu] h := by
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  have h_diff_subset : {x | ¬ f x = h x} ⊆ s := by
    intro x hx
    by_contra hxs
    exact hx (h_compl x hxs)
  have h_inter : {x | ¬ f x = h x} = {x | ¬ f x = h x} ∩ s :=
    (Set.inter_eq_left.mpr h_diff_subset).symm
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at h_restrict
  rw [MeasureTheory.Measure.restrict_apply₀'] at h_restrict
  · rwa [h_inter]
  · exact hs.nullMeasurableSet


theorem exists_nonneg_integral_eq_zero_not_ae_eq_zero :
    ∃ f : ℝ → ℝ, (∀ x : ℝ, 0 ≤ f x) ∧ (∫ x, f x ∂(volume : Measure ℝ)) = 0 ∧
      ¬ f =ᵐ[(volume : Measure ℝ)] 0 := by
  have htop : (volume : Measure ℝ) Set.univ = ⊤ := by
    have hmono : (volume : Measure ℝ) (Set.Ioi (0 : ℝ)) ≤ volume Set.univ :=
      measure_mono (Set.subset_univ _)
    rw [Real.volume_Ioi] at hmono
    exact top_unique hmono
  refine ⟨fun _ => (1 : ℝ), fun _ => zero_le_one, ?_, ?_⟩
  · rw [MeasureTheory.integral_const]
    change ((volume : Measure ℝ) Set.univ).toReal • (1 : ℝ) = 0
    rw [htop, ENNReal.toReal_top, zero_smul]
  · intro hf
    have hf' : ∀ᵐ x ∂(volume : Measure ℝ), (1 : ℝ) = (0 : ℝ) := hf
    rw [MeasureTheory.ae_iff] at hf'
    have hset : {x : ℝ | ¬ (1 : ℝ) = 0} = Set.univ := by
      ext x
      simp
    rw [hset, htop] at hf'
    exact ENNReal.top_ne_zero hf'

end DifferentialGeometry.Analysis.Integration.Measure
