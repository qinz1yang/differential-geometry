module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Integration

open Filter MeasureTheory
open scoped ENNReal MeasureTheory

theorem lintegral_le_liminf_lintegral_mul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {A₀ : α → ENNReal} {A : Nat → α → ENNReal} {B : α → ENNReal}
    {C₀ : α → ENNReal} {C : Nat → α → ENNReal}
    (hA : ∀ n, AEMeasurable (A n) μ) (hB : AEMeasurable B μ)
    (hC : ∀ n, AEMeasurable (C n) μ)
    (hBtop : ∀ᵐ x ∂μ, B x ≠ ⊤)
    (hAtend : ∀ᵐ x ∂μ, Tendsto (fun n => A n x) atTop (nhds (A₀ x)))
    (hClim : ∀ᵐ x ∂μ, C₀ x ≤ liminf (fun n => C n x) atTop) :
    ∫⁻ x, A₀ x * (B x * C₀ x) ∂μ ≤
      liminf (fun n => ∫⁻ x, A n x * (B x * C n x) ∂μ) atTop := by
  have hpoint : ∀ᵐ x ∂μ, A₀ x * (B x * C₀ x) ≤
      liminf (fun n => A n x * (B x * C n x)) atTop := by
    filter_upwards [hBtop, hAtend, hClim] with x hBx hAt hCx
    have hAB : Tendsto (fun n => A n x * B x) atTop (nhds (A₀ x * B x)) :=
      ENNReal.Tendsto.mul_const hAt (Or.inr hBx)
    calc
      A₀ x * (B x * C₀ x) = (A₀ x * B x) * C₀ x := by ac_rfl
      _ ≤ liminf (fun n => A n x * B x) atTop *
          liminf (fun n => C n x) atTop := by
        rw [hAB.liminf_eq]
        exact mul_le_mul' le_rfl hCx
      _ ≤ liminf (fun n => (A n x * B x) * C n x) atTop :=
        ENNReal.le_liminf_mul
      _ = liminf (fun n => A n x * (B x * C n x)) atTop := by
        congr 1
        funext n
        ac_rfl
  calc
    ∫⁻ x, A₀ x * (B x * C₀ x) ∂μ ≤
        ∫⁻ x, liminf (fun n => A n x * (B x * C n x)) atTop ∂μ :=
      lintegral_mono_ae hpoint
    _ ≤ liminf (fun n => ∫⁻ x, A n x * (B x * C n x) ∂μ) atTop :=
      lintegral_liminf_le' fun n => (hA n).mul (hB.mul (hC n))

end DifferentialGeometry.Analysis.Integration
