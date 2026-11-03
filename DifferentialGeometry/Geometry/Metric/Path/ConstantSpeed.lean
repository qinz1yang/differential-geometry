module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Topology.VectorBundle.Riemannian

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

theorem pathELength_eq_of_const_speed
    {γ : ℝ → M} {s t c : ℝ} (hc : 0 ≤ c)
    (hconst : ∀ τ ∈ Icc s t,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ = ENNReal.ofReal c) :
    pathELength I γ s t = ENNReal.ofReal (c * (t - s)) := by
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  calc
    ∫⁻ τ in Icc s t, ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ =
        ∫⁻ _τ in Icc s t, ENNReal.ofReal c := by
      apply setLIntegral_congr_fun measurableSet_Icc
      exact hconst
    _ = ENNReal.ofReal c * volume (Icc s t) := by rw [setLIntegral_const]
    _ = ENNReal.ofReal c * ENNReal.ofReal (t - s) := by rw [Real.volume_Icc]
    _ = ENNReal.ofReal (c * (t - s)) := by rw [ENNReal.ofReal_mul hc]

end DifferentialGeometry.Geometry.Metric
