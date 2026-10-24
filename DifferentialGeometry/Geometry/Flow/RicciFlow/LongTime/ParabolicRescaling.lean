import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RescaleTrace

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

variable (H : RetainedCoreHistory.{u}) {c : ℝ} (hc : 0 < c)

theorem castRescale_surjective (t : Icc (0 : ℝ) H.toHistory.horizon) :
    Function.Surjective (H.castRescale hc t) := by
  intro y
  let x : (H.toHistory.stageAt t).Carrier :=
    cast (congrArg (fun j => (H.stage j).Carrier)
      (H.activeStage_rescaleTime hc t)) y
  refine ⟨x, eq_of_heq ?_⟩
  exact (H.heq_castRescale hc t x).trans (cast_heq _ _)

variable {H} in
theorem ball_castRescale_iff {t : Icc (0 : ℝ) H.toHistory.horizon}
    {p x : (H.toHistory.stageAt t).Carrier} {r : ℝ} :
    H.castRescale hc t x ∈ riemannianBallOf
      ((H.rescale c hc).toHistory.stageMetric
        ((H.rescale c hc).toHistory.activeStage (H.rescaleTime hc t))
        (H.rescaleTime hc t)) (H.castRescale hc t p) (r / Real.sqrt c) ↔
      x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) p r := by
  change riemannianEDistOf _ _ _ < _ ↔ riemannianEDistOf _ _ _ < _
  rw [H.edist_castRescale hc t p x]
  have hs : 0 < Real.sqrt c⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hc)
  have heq : ENNReal.ofReal (r / Real.sqrt c) =
      ENNReal.ofReal (Real.sqrt c⁻¹) * ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul hs.le, Real.sqrt_inv, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hs).ne'
    ENNReal.ofReal_ne_top

private theorem radius_clock_rescale_CXSP {a t r c : ℝ} (hc : 0 < c) :
    a / c = t / c - (r / Real.sqrt c) ^ 2 ↔ a = t - r ^ 2 := by
  rw [div_pow, Real.sq_sqrt hc.le, ← sub_div]
  exact div_left_inj' hc.ne'

variable {H} in
theorem isParabolicallyRmControlledBall_rescale_iff
    {t : Icc (0 : ℝ) H.toHistory.horizon} {p : (H.toHistory.stageAt t).Carrier} {r : ℝ} :
    (H.rescale c hc).toHistory.isParabolicallyRmControlledBall
      (H.rescaleTime hc t) (H.castRescale hc t p) (r / Real.sqrt c) ↔
      H.toHistory.isParabolicallyRmControlledBall t p r := by
  constructor
  · rintro ⟨hr, a', hat', hclock', htrace'⟩
    obtain ⟨a, rfl⟩ : ∃ a, H.rescaleTime hc a = a' :=
      ⟨H.unscaleTime hc a', H.rescale_unscaleTime hc a'⟩
    have hat : a ≤ t := (div_le_div_iff_of_pos_right hc).mp
      (show (a : ℝ) / c ≤ (t : ℝ) / c from hat')
    have hclock : (a : ℝ) = (t : ℝ) - r ^ 2 :=
      (radius_clock_rescale_CXSP hc).mp hclock'
    refine ⟨(div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hc)).mp hr, a, hat, hclock, ?_⟩
    intro x hx
    obtain ⟨B, hB⟩ := htrace' (H.castRescale hc t x)
      ((ball_castRescale_iff hc).mpr hx)
    let A := H.unscaleTrace hc hat B
    refine ⟨A, (isRmControlled_rescaleTrace_iff (H := H) hc (A := A) (r := r)).mp ?_⟩
    have hAB : H.rescaleTrace hc hat A = B := H.rescaleTrace_unscaleTrace hc hat B
    simpa only [hAB] using hB
  · rintro ⟨hr, a, hat, hclock, htrace⟩
    refine ⟨div_pos hr (Real.sqrt_pos.mpr hc), H.rescaleTime hc a,
      H.rescaleTime_mono hc hat, (radius_clock_rescale_CXSP hc).mpr hclock, ?_⟩
    intro x' hx'
    obtain ⟨x, rfl⟩ := H.castRescale_surjective hc t x'
    obtain ⟨A, hA⟩ := htrace x ((ball_castRescale_iff hc).mp hx')
    exact ⟨H.rescaleTrace hc hat A,
      (isRmControlled_rescaleTrace_iff (H := H) hc (A := A) (r := r)).mpr hA⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
