module

public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open Filter MeasureTheory

namespace DifferentialGeometry
namespace Analysis
namespace Integration
namespace Measure

theorem integrable_and_integral_nonneg_of_ae_spatial_integral_eq
    {T X Y : Type*} [MeasurableSpace T] [mX : MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure T) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (σ : T → Measure X) (Q : T × Y → ℝ) (F : T → X → ℝ)
    (hQ : Integrable Q (μ.prod ν)) (hQnonneg : 0 ≤ ∫ z, Q z ∂μ.prod ν)
    (hF : ∀ᵐ t ∂μ, Integrable (F t) (σ t) ∧
      (∫ x, F t x ∂σ t) = ∫ y, Q (t, y) ∂ν) :
    (∀ᵐ t ∂μ, Integrable (F t) (σ t)) ∧
      Integrable (fun t => ∫ x, F t x ∂σ t) μ ∧
      0 ≤ ∫ t, ∫ x, F t x ∂σ t ∂μ := by
  have hspatial : ∀ᵐ t ∂μ, Integrable (F t) (σ t) := hF.mono fun _ h => h.1
  have hintegral : (fun t => ∫ x, F t x ∂σ t) =ᵐ[μ]
      (fun t => ∫ y, Q (t, y) ∂ν) := hF.mono fun _ h => h.2
  refine ⟨hspatial, hQ.integral_prod_left.congr hintegral.symm, ?_⟩
  rw [integral_congr_ae hintegral, ← integral_prod Q hQ]
  exact hQnonneg

end Measure
end Integration
end Analysis
end DifferentialGeometry

end
