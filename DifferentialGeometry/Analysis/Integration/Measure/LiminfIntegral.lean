module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

variable {α : Type*} [MeasurableSpace α]

theorem lintegral_le_liminf_of_le_measure
    (μ : ℕ → Measure α) (μ0 : Measure α) (q : ℕ → ℝ≥0∞) (f : ℕ → α → ℝ≥0∞)
    (fLim : α → ℝ≥0∞) (hmeas : ∀ j, AEMeasurable (f j) μ0)
    (hq : Tendsto q atTop (𝓝 1))
    (hpoint : ∀ᵐ x ∂μ0, fLim x ≤ liminf (fun j => f j x) atTop)
    (hdom : ∀ j, ∫⁻ x, f j x ∂μ0 ≤ q j * ∫⁻ x, f j x ∂(μ j)) :
    ∫⁻ x, fLim x ∂μ0 ≤ liminf (fun j => ∫⁻ x, f j x ∂(μ j)) atTop := by
  calc
    ∫⁻ x, fLim x ∂μ0 ≤ ∫⁻ x, liminf (fun j => f j x) atTop ∂μ0 :=
      lintegral_mono_ae hpoint
    _ ≤ liminf (fun j => ∫⁻ x, f j x ∂μ0) atTop := lintegral_liminf_le' hmeas
    _ ≤ liminf (fun j => q j * ∫⁻ x, f j x ∂(μ j)) atTop :=
      liminf_le_liminf (Eventually.of_forall hdom)
    _ ≤ liminf (fun j => ∫⁻ x, f j x ∂(μ j)) atTop := by
      have hmul := ENNReal.liminf_mul_le (u := q)
        (v := fun j => ∫⁻ x, f j x ∂(μ j)) (f := atTop)
        (Or.inl (by rw [hq.limsup_eq]; exact one_ne_zero))
        (Or.inl (by rw [hq.limsup_eq]; exact ENNReal.one_ne_top))
      rw [hq.limsup_eq, one_mul] at hmul
      exact hmul

