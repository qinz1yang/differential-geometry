module

public import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiniteProductHolder

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Integration.L2

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}

theorem integral_rpow_le_of_two_anchor_bounds
    {F : α → ℝ}
    (hF : ∀ x, 0 ≤ F x) {pA pB θ lam Λ R KA KB : ℝ}
    (hpA : 0 < pA) (hpB : 0 < pB) (hθ : 0 < θ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hmix : 1 / θ = lam * pA + (1 - lam) * pB)
    (hθA : θ * pA ≤ 1) (hθB : θ * pB ≤ 2)
    (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hKA : 1 ≤ KA) (hKB : 1 ≤ KB)
    (hIA : MeasureTheory.Integrable (fun x => F x ^ pA) μ)
    (hIB : MeasureTheory.Integrable (fun x => F x ^ pB) μ)
    (hEA : ∫ x, F x ^ pA ∂μ ≤ KA ^ pA * R ^ (2 : ℝ))
    (hEB : ∫ x, F x ^ pB ∂μ ≤ KB ^ pB * Λ ^ (2 * (pB - 1)) * R ^ (2 : ℝ)) :
    (∫ x, F x ^ (1 / θ) ∂μ) ^ θ ≤
      KA * KB ^ (2 : ℝ) * Λ ^ (2 * (pB - 1) * (1 - lam) * θ) * R ^ (2 * θ) := by
  have hKA0 : (0 : ℝ) ≤ KA := le_trans zero_le_one hKA
  have hKB0 : (0 : ℝ) ≤ KB := le_trans zero_le_one hKB
  have hR2 : (0 : ℝ) ≤ R ^ (2 : ℝ) := Real.rpow_nonneg hR _
  have hΛe : (0 : ℝ) ≤ Λ ^ (2 * (pB - 1)) := Real.rpow_nonneg hΛ _
  have hlam1' : (0 : ℝ) ≤ 1 - lam := by linarith
  have hIAnn : 0 ≤ ∫ x, F x ^ pA ∂μ :=
    MeasureTheory.integral_nonneg (fun x => Real.rpow_nonneg (hF x) _)
  have hIBnn : 0 ≤ ∫ x, F x ^ pB ∂μ :=
    MeasureTheory.integral_nonneg (fun x => Real.rpow_nonneg (hF x) _)
  have hIθnn : 0 ≤ ∫ x, F x ^ (1 / θ) ∂μ :=
    MeasureTheory.integral_nonneg (fun x => Real.rpow_nonneg (hF x) _)
  have e3 : (R ^ (2 : ℝ)) ^ lam * (R ^ (2 : ℝ)) ^ (1 - lam) = R ^ (2 : ℝ) := by
    rw [← Real.rpow_add' hR2 (by intro hcon; linarith)]
    norm_num
  have key : ∫ x, F x ^ (1 / θ) ∂μ ≤
      KA ^ (pA * lam) * KB ^ (pB * (1 - lam)) * Λ ^ (2 * (pB - 1) * (1 - lam)) *
        R ^ (2 : ℝ) := by
    have h1 := Tensor.lyapunov_pow_le (μ := μ) F (Filter.Eventually.of_forall hF) hpA hpB
      hlam0 hlam1 hmix hIA hIB
    have h2 : (∫ x, F x ^ pA ∂μ) ^ lam * (∫ x, F x ^ pB ∂μ) ^ (1 - lam) ≤
        (KA ^ pA * R ^ (2 : ℝ)) ^ lam *
          (KB ^ pB * Λ ^ (2 * (pB - 1)) * R ^ (2 : ℝ)) ^ (1 - lam) := by
      refine mul_le_mul (Real.rpow_le_rpow hIAnn hEA hlam0)
        (Real.rpow_le_rpow hIBnn hEB hlam1') (Real.rpow_nonneg hIBnn _)
        (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hKA0 _) hR2) _)
    have e1 : (KA ^ pA * R ^ (2 : ℝ)) ^ lam = KA ^ (pA * lam) * (R ^ (2 : ℝ)) ^ lam := by
      rw [Real.mul_rpow (Real.rpow_nonneg hKA0 _) hR2, ← Real.rpow_mul hKA0]
    have e2 : (KB ^ pB * Λ ^ (2 * (pB - 1)) * R ^ (2 : ℝ)) ^ (1 - lam) =
        KB ^ (pB * (1 - lam)) * Λ ^ (2 * (pB - 1) * (1 - lam)) *
          (R ^ (2 : ℝ)) ^ (1 - lam) := by
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hKB0 _) hΛe) hR2,
        Real.mul_rpow (Real.rpow_nonneg hKB0 _) hΛe, ← Real.rpow_mul hKB0,
        ← Real.rpow_mul hΛ]
    refine le_trans h1 (le_trans h2 (le_of_eq ?_))
    rw [e1, e2]
    calc KA ^ (pA * lam) * (R ^ (2 : ℝ)) ^ lam *
          (KB ^ (pB * (1 - lam)) * Λ ^ (2 * (pB - 1) * (1 - lam)) *
            (R ^ (2 : ℝ)) ^ (1 - lam))
        = KA ^ (pA * lam) * KB ^ (pB * (1 - lam)) * Λ ^ (2 * (pB - 1) * (1 - lam)) *
            ((R ^ (2 : ℝ)) ^ lam * (R ^ (2 : ℝ)) ^ (1 - lam)) := by ring
      _ = KA ^ (pA * lam) * KB ^ (pB * (1 - lam)) * Λ ^ (2 * (pB - 1) * (1 - lam)) *
            R ^ (2 : ℝ) := by rw [e3]
  have h5 : (∫ x, F x ^ (1 / θ) ∂μ) ^ θ ≤
      (KA ^ (pA * lam) * KB ^ (pB * (1 - lam)) * Λ ^ (2 * (pB - 1) * (1 - lam)) *
        R ^ (2 : ℝ)) ^ θ := Real.rpow_le_rpow hIθnn key hθ.le
  have h6 : (KA ^ (pA * lam) * KB ^ (pB * (1 - lam)) * Λ ^ (2 * (pB - 1) * (1 - lam)) *
        R ^ (2 : ℝ)) ^ θ =
      KA ^ (pA * lam * θ) * KB ^ (pB * (1 - lam) * θ) *
        Λ ^ (2 * (pB - 1) * (1 - lam) * θ) * R ^ (2 * θ) := by
    rw [Real.mul_rpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg hKA0 _)
        (Real.rpow_nonneg hKB0 _)) (Real.rpow_nonneg hΛ _)) hR2,
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hKA0 _) (Real.rpow_nonneg hKB0 _))
        (Real.rpow_nonneg hΛ _),
      Real.mul_rpow (Real.rpow_nonneg hKA0 _) (Real.rpow_nonneg hKB0 _),
      ← Real.rpow_mul hKA0, ← Real.rpow_mul hKB0, ← Real.rpow_mul hΛ, ← Real.rpow_mul hR]
  rw [h6] at h5
  refine le_trans h5 ?_
  have hcA : KA ^ (pA * lam * θ) ≤ KA := by
    have hθA0 : 0 ≤ θ * pA := mul_nonneg hθ.le hpA.le
    have hexp : pA * lam * θ ≤ 1 := by
      calc
        pA * lam * θ = lam * (θ * pA) := by ring
        _ ≤ 1 * (θ * pA) := mul_le_mul_of_nonneg_right hlam1 hθA0
        _ ≤ 1 := by simpa using hθA
    calc KA ^ (pA * lam * θ) ≤ KA ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hKA hexp
      _ = KA := Real.rpow_one KA
  have hcB : KB ^ (pB * (1 - lam) * θ) ≤ KB ^ (2 : ℝ) := by
    have hθB0 : 0 ≤ θ * pB := mul_nonneg hθ.le hpB.le
    have h1mlam_le : 1 - lam ≤ 1 := by linarith only [hlam0]
    have hexp : pB * (1 - lam) * θ ≤ 2 := by
      calc
        pB * (1 - lam) * θ = (1 - lam) * (θ * pB) := by ring
        _ ≤ 1 * (θ * pB) := mul_le_mul_of_nonneg_right h1mlam_le hθB0
        _ ≤ 2 := by simpa using hθB
    exact Real.rpow_le_rpow_of_exponent_le hKB hexp
  have hrest : (0 : ℝ) ≤ Λ ^ (2 * (pB - 1) * (1 - lam) * θ) * R ^ (2 * θ) :=
    mul_nonneg (Real.rpow_nonneg hΛ _) (Real.rpow_nonneg hR _)
  calc KA ^ (pA * lam * θ) * KB ^ (pB * (1 - lam) * θ) *
        Λ ^ (2 * (pB - 1) * (1 - lam) * θ) * R ^ (2 * θ)
      = (KA ^ (pA * lam * θ) * KB ^ (pB * (1 - lam) * θ)) *
          (Λ ^ (2 * (pB - 1) * (1 - lam) * θ) * R ^ (2 * θ)) := by ring
    _ ≤ (KA * KB ^ (2 : ℝ)) *
          (Λ ^ (2 * (pB - 1) * (1 - lam) * θ) * R ^ (2 * θ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hcA hcB (Real.rpow_nonneg hKB0 _) hKA0) hrest
    _ = KA * KB ^ (2 : ℝ) * Λ ^ (2 * (pB - 1) * (1 - lam) * θ) * R ^ (2 * θ) := by ring


end DifferentialGeometry.Analysis.Integration.L2

end
