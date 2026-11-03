module

public import Mathlib.Analysis.Convolution

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure Metric
open scoped Convolution

namespace MeasureTheory

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]

theorem norm_convolution_sub_le
    {μ : Measure G} [IsAddLeftInvariant μ] [IsNegInvariant μ]
    {f η : G → ℝ} (hf : Integrable f μ) {L : ℝ}
    (hη : ∀ x y, ‖η x - η y‖ ≤ L * ‖x - y‖) {M : ℝ}
    (hη_bnd : ∀ y, ‖η y‖ ≤ M) (x y : G) :
    ‖(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] η) x -
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] η) y‖ ≤
      L * (∫ t, ‖f t‖ ∂μ) * ‖x - y‖ := by
  classical
  by_cases hL : 0 ≤ L
  · have hη_lip : LipschitzWith ⟨L, hL⟩ η := by
      refine LipschitzWith.of_dist_le_mul (fun a b => ?_)
      rw [dist_eq_norm, dist_eq_norm]
      exact hη a b
    have hη_cont : Continuous η := hη_lip.continuous
    have hη_meas : AEStronglyMeasurable η μ := hη_cont.aestronglyMeasurable
    have hη_meas_sub : ∀ z : G,
        AEStronglyMeasurable (fun t : G => η (z - t)) μ := fun z =>
      hη_meas.comp_measurePreserving (μ.measurePreserving_sub_left z)
    have hint : ∀ z : G, Integrable (fun t : G => f t • η (z - t)) μ := by
      intro z
      refine Integrable.mono' (g := fun t => M * ‖f t‖) (hf.norm.const_mul M) ?_ ?_
      · exact hf.aestronglyMeasurable.smul (hη_meas_sub z)
      · filter_upwards with t
        rw [norm_smul, mul_comm M ‖f t‖]
        exact mul_le_mul_of_nonneg_left (hη_bnd _) (norm_nonneg _)
    have hconv_eq : ∀ z : G,
        (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] η) z =
          ∫ t, f t • η (z - t) ∂μ := by
      intro z
      rw [convolution_lsmul]
    rw [hconv_eq x, hconv_eq y, ← integral_sub (hint x) (hint y)]
    have hpt : ∀ t : G,
        ‖f t • η (x - t) - f t • η (y - t)‖ ≤ L * ‖x - y‖ * ‖f t‖ := by
      intro t
      rw [show f t • η (x - t) - f t • η (y - t) =
        f t • (η (x - t) - η (y - t)) from by rw [smul_sub]]
      rw [norm_smul]
      have h1 : ‖η (x - t) - η (y - t)‖ ≤ L * ‖(x - t) - (y - t)‖ :=
        hη (x - t) (y - t)
      have hxy : (x - t) - (y - t) = x - y := by abel
      rw [hxy] at h1
      calc
        ‖f t‖ * ‖η (x - t) - η (y - t)‖ ≤ ‖f t‖ * (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = L * ‖x - y‖ * ‖f t‖ := by ring
    have hint_diff : Integrable (fun t : G =>
        f t • η (x - t) - f t • η (y - t)) μ :=
      (hint x).sub (hint y)
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono :
        ∫ t, ‖f t • η (x - t) - f t • η (y - t)‖ ∂μ ≤
          ∫ t, L * ‖x - y‖ * ‖f t‖ ∂μ := by
      refine integral_mono_ae hint_diff.norm
        (hf.norm.const_mul (L * ‖x - y‖)) ?_
      filter_upwards with t using hpt t
    refine hmono.trans ?_
    refine le_of_eq ?_
    calc
      ∫ t, L * ‖x - y‖ * ‖f t‖ ∂μ
          = (L * ‖x - y‖) * ∫ t, ‖f t‖ ∂μ := integral_const_mul _ _
      _ = L * (∫ t, ‖f t‖ ∂μ) * ‖x - y‖ := by ring
  · have hxy0 : ‖x - y‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have hle : ‖η x - η y‖ ≤ L * ‖x - y‖ := hη x y
      have hneg : L * ‖x - y‖ < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hL) hpos
      have hnonneg : (0 : ℝ) ≤ L * ‖x - y‖ := le_trans (norm_nonneg _) hle
      linarith
    have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hxy0)
    subst hxy
    simp

end MeasureTheory
