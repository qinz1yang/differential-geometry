module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace MeasureTheory

theorem exists_pos_forall_integral_le_mul_integral_mul {a b : ℝ} (hab : a ≤ b)
    {J : ℝ → ℝ} (hJ : ContinuousOn J (Icc a b))
    (hJpos : ∀ x ∈ Icc a b, 0 < J x) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ → ℝ, 0 ≤ w →
      (∫ x in a..b, w x) ≤ C * ∫ x in a..b, J x * w x := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hJ
  have hJ0 : 0 < J x₀ := hJpos x₀ hx₀
  refine ⟨(J x₀)⁻¹, inv_pos.2 hJ0, ?_⟩
  intro w hw
  by_cases hwi : IntervalIntegrable w volume a b
  · have hJuIcc : ContinuousOn J (uIcc a b) := by
      simpa only [uIcc_of_le hab] using hJ
    have hJwi : IntervalIntegrable (fun x : ℝ => J x * w x) volume a b :=
      hwi.continuousOn_mul hJuIcc
    have hCwi : IntervalIntegrable (fun x : ℝ => (J x₀)⁻¹ * (J x * w x)) volume a b :=
      hJwi.const_mul (J x₀)⁻¹
    calc
      (∫ x in a..b, w x) ≤
          ∫ x in a..b, (J x₀)⁻¹ * (J x * w x) := by
        apply intervalIntegral.integral_mono_on hab hwi hCwi
        intro x hx
        have hle : J x₀ ≤ J x := hmin hx
        have hw0 : 0 ≤ w x := hw x
        calc
          w x = (J x₀)⁻¹ * (J x₀ * w x) := by
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hJ0), one_mul]
          _ ≤ (J x₀)⁻¹ * (J x * w x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hw0)
              (inv_nonneg.mpr hJ0.le)
      _ = (J x₀)⁻¹ * ∫ x in a..b, J x * w x := by
        rw [intervalIntegral.integral_const_mul]
  · have hJwi : ¬ IntervalIntegrable (fun x : ℝ => J x * w x) volume a b := by
      intro h
      have hJinv : ContinuousOn (fun x : ℝ => (J x)⁻¹) (Icc a b) :=
        ContinuousOn.inv₀ hJ fun x hx => ne_of_gt (hJpos x hx)
      have hprod : IntegrableOn (fun x : ℝ => (J x)⁻¹ * (J x * w x))
          (Ioc a b) volume :=
        IntegrableOn.continuousOn_mul_of_subset hJinv h.1 isCompact_Icc
          measurableSet_Ioc Ioc_subset_Icc_self
      have heq : (fun x : ℝ => (J x)⁻¹ * (J x * w x)) =ᵐ[volume.restrict (Ioc a b)] w := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hxJ : J x ≠ 0 := ne_of_gt (hJpos x (Ioc_subset_Icc_self hx))
        rw [← mul_assoc, inv_mul_cancel₀ hxJ, one_mul]
      have hw_on : IntegrableOn w (Ioc a b) volume := hprod.congr_fun_ae heq
      exact hwi ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hw_on)
    rw [intervalIntegral.integral_undef hwi, intervalIntegral.integral_undef hJwi, mul_zero]

end MeasureTheory
