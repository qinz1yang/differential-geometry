module

public import DifferentialGeometry.Analysis.Integration.Entropy.EntropyJensen

public section

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace DifferentialGeometry.Analysis.Integration.Entropy

theorem weighted_log_entropy_integral_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {U : Set α} {v R gradSq : α → Real} {tau K G C : Real}
    (hvmeas : Measurable v) (hv2i : Integrable (fun x => v x ^ 2) μ)
    (hmass : (∫ x, v x ^ 2 ∂μ) = 1)
    (hent : Integrable (fun x => v x ^ 2 * Real.log (v x ^ 2)) μ)
    (hsupp : Function.support v ⊆ U)
    (hgradi : Integrable gradSq μ) (hgrad : (∫ x, gradSq x ∂μ) ≤ G)
    (hRi : Integrable (fun x => R x * v x ^ 2) μ)
    (hR : ∀ x ∈ U, R x ≤ K) (htau : 0 ≤ tau) :
    (∫ x, 4 * tau * gradSq x + tau * R x * v x ^ 2 -
        v x ^ 2 * Real.log (v x ^ 2) + C * v x ^ 2 ∂μ) ≤
      4 * tau * G + tau * K + Real.log (μ U).toReal + C := by
  have hsupp2 : Function.support (fun x => v x ^ 2) ⊆ U := by
    intro x hx
    apply hsupp
    intro hvx
    exact hx (by norm_num [hvx])
  have hent_le :
      -(∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂μ) ≤ Real.log (μ U).toReal :=
    DifferentialGeometry.Analysis.Integration.entropy_support_le μ
      (hvmeas.pow_const 2) hv2i (fun x => sq_nonneg (v x)) hmass hent hsupp2
  have hscalar : (∫ x, R x * v x ^ 2 ∂μ) ≤ K := by
    calc
      (∫ x, R x * v x ^ 2 ∂μ) ≤ ∫ x, K * v x ^ 2 ∂μ := by
        apply integral_mono hRi (hv2i.const_mul K)
        intro x
        by_cases hvx : v x = 0
        · norm_num [hvx]
        · exact mul_le_mul_of_nonneg_right (hR x (hsupp hvx)) (sq_nonneg (v x))
      _ = K := by
        rw [integral_const_mul, hmass, mul_one]
  have hdir_le :
      4 * tau * (∫ x, gradSq x ∂μ) ≤ 4 * tau * G :=
    mul_le_mul_of_nonneg_left hgrad (mul_nonneg (by norm_num) htau)
  have hscalar_le :
      tau * (∫ x, R x * v x ^ 2 ∂μ) ≤ tau * K :=
    mul_le_mul_of_nonneg_left hscalar htau
  let entropy : α → Real := fun x => v x ^ 2 * Real.log (v x ^ 2)
  have hdir_i : Integrable (fun x => (4 * tau) * gradSq x) μ :=
    hgradi.const_mul _
  have hscal_i : Integrable (fun x => tau * (R x * v x ^ 2)) μ :=
    hRi.const_mul _
  have hnorm_i : Integrable (fun x => C * v x ^ 2) μ :=
    hv2i.const_mul _
  calc
    (∫ x, 4 * tau * gradSq x + tau * R x * v x ^ 2 -
        v x ^ 2 * Real.log (v x ^ 2) + C * v x ^ 2 ∂μ) =
        4 * tau * (∫ x, gradSq x ∂μ) +
          tau * (∫ x, R x * v x ^ 2 ∂μ) -
          (∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂μ) + C := by
      calc
        (∫ x, 4 * tau * gradSq x + tau * R x * v x ^ 2 -
            v x ^ 2 * Real.log (v x ^ 2) + C * v x ^ 2 ∂μ) =
            (∫ x, (4 * tau) * gradSq x + tau * (R x * v x ^ 2) - entropy x ∂μ) +
              ∫ x, C * v x ^ 2 ∂μ := by
          simpa only [entropy, Pi.add_apply, Pi.sub_apply, mul_assoc] using
            integral_add ((hdir_i.add hscal_i).sub hent) hnorm_i
        _ = ((∫ x, (4 * tau) * gradSq x + tau * (R x * v x ^ 2) ∂μ) -
              ∫ x, entropy x ∂μ) + ∫ x, C * v x ^ 2 ∂μ := by
          congr 1
          simpa only [Pi.add_apply] using integral_sub (hdir_i.add hscal_i) hent
        _ = (((∫ x, (4 * tau) * gradSq x ∂μ) +
              ∫ x, tau * (R x * v x ^ 2) ∂μ) -
              ∫ x, entropy x ∂μ) + ∫ x, C * v x ^ 2 ∂μ := by
          rw [integral_add hdir_i hscal_i]
        _ = 4 * tau * (∫ x, gradSq x ∂μ) +
              tau * (∫ x, R x * v x ^ 2 ∂μ) -
              (∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂μ) + C := by
          dsimp only [entropy]
          rw [integral_const_mul, integral_const_mul, integral_const_mul, hmass]
          ring
    _ ≤ 4 * tau * G + tau * K + Real.log (μ U).toReal + C := by
      linarith

end DifferentialGeometry.Analysis.Integration.Entropy
