module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Integration.Measure.Parametric



theorem hasDerivAt_integral_withDensity
    {X : Type*} [MeasurableSpace X] (mu : MeasureTheory.Measure X)
    {rho f : ℝ → X → ℝ} {t : ℝ}
    (hrho_pos : ∀ s x, 0 < rho s x)
    (hrho_meas : ∀ s, AEMeasurable (rho s) mu)
    (hf_meas : ∀ s, AEMeasurable (f s) mu)
    (hrho_deriv : ∀ x s, HasDerivAt (fun u => rho u x) (deriv (fun u => rho u x) s) s)
    (hf_deriv : ∀ x s, HasDerivAt (fun u => f u x) (deriv (fun u => f u x) s) s)
    (hf_int : Integrable (fun x => f t x * rho t x) mu)
    {bound : X → ℝ} (hbound : Integrable bound mu)
    (hderiv_meas : AEStronglyMeasurable
      (fun x => deriv (fun s => f s x) t * rho t x + f t x * deriv (fun s => rho s x) t) mu)
    (hdom : ∀ᵐ x ∂mu, ∀ s ∈ Metric.ball t 1,
      ‖deriv (fun u => f u x) s * rho s x + f s x * deriv (fun u => rho u x) s‖ ≤ bound x) :
    HasDerivAt
      (fun s => ∫ x, f s x ∂(mu.withDensity (fun x => ENNReal.ofReal (rho s x))))
      (∫ x, (deriv (fun s => f s x) t + deriv (fun s => rho s x) t / rho t x * f t x)
        ∂(mu.withDensity (fun x => ENNReal.ofReal (rho t x)))) t := by
  let F : ℝ → X → ℝ := fun s x => f s x * rho s x
  let F' : ℝ → X → ℝ := fun s x =>
    deriv (fun u => f u x) s * rho s x + f s x * deriv (fun u => rho u x) s
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) mu :=
    Filter.Eventually.of_forall fun s =>
      ((hf_meas s).mul (hrho_meas s)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' t) mu := by
    simpa only [F'] using hderiv_meas
  have hbound' : ∀ᵐ x ∂mu, ∀ s ∈ Metric.ball t 1, ‖F' s x‖ ≤ bound x := by
    simpa only [F'] using hdom
  have hdiff : ∀ᵐ x ∂mu, ∀ s ∈ Metric.ball t 1,
      HasDerivAt (fun u => F u x) (F' s x) s := by
    filter_upwards with x s hs
    exact (hf_deriv x s).mul (hrho_deriv x s)
  obtain ⟨_, hmain⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := mu) (F := F) (x₀ := t) (s := Metric.ball t 1) (bound := bound)
    (Metric.ball_mem_nhds t one_pos) hF_meas hf_int hF'_meas hbound' hbound hdiff
  have hL : ∀ s, (∫ x, f s x ∂(mu.withDensity (fun x => ENNReal.ofReal (rho s x))))
      = ∫ x, F s x ∂mu := by
    intro s
    conv_lhs =>
      rw [integral_withDensity_eq_integral_toReal_smul₀
        (f := fun x => ENNReal.ofReal (rho s x))
        (ENNReal.measurable_ofReal.comp_aemeasurable (hrho_meas s))
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (f s)]
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (hrho_pos s x).le, smul_eq_mul]
    exact mul_comm _ _
  have hR : (∫ x, F' t x ∂mu)
      = ∫ x, (deriv (fun s => f s x) t + deriv (fun s => rho s x) t / rho t x * f t x)
          ∂(mu.withDensity (fun x => ENNReal.ofReal (rho t x))) := by
    conv_rhs =>
      rw [integral_withDensity_eq_integral_toReal_smul₀
        (f := fun x => ENNReal.ofReal (rho t x))
        (ENNReal.measurable_ofReal.comp_aemeasurable (hrho_meas t))
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
        (fun x => deriv (fun s => f s x) t + deriv (fun s => rho s x) t / rho t x * f t x)]
    apply integral_congr_ae
    filter_upwards with x
    change F' t x = (ENNReal.ofReal (rho t x)).toReal •
      (deriv (fun s => f s x) t + deriv (fun s => rho s x) t / rho t x * f t x)
    rw [ENNReal.toReal_ofReal (hrho_pos t x).le, smul_eq_mul]
    change deriv (fun u => f u x) t * rho t x + f t x * deriv (fun u => rho u x) t =
      rho t x * (deriv (fun u => f u x) t + deriv (fun u => rho u x) t / rho t x * f t x)
    field_simp [ne_of_gt (hrho_pos t x)]
  exact (hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hL s)).congr_deriv hR



end DifferentialGeometry.Analysis.Integration.Measure.Parametric
