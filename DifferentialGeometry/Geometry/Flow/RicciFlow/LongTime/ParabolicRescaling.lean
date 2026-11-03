module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RescaleTrace
public import DifferentialGeometry.Topology.Metric.Homothety

@[expose] public section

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
  let g₀ := H.toHistory.stageMetric (H.toHistory.activeStage t) t
  let g₁ := (H.rescale c hc).toHistory.stageMetric
    ((H.rescale c hc).toHistory.activeStage (H.rescaleTime hc t)) (H.rescaleTime hc t)
  let instα : PseudoEMetricSpace (H.toHistory.stageAt t).Carrier :=
    PseudoEMetricSpace.ofEDist (fun x y => riemannianEDistOf g₀ x y)
      (riemannianEDistOf_self g₀)
      (riemannianEDistOf_comm g₀)
      (DifferentialGeometry.riemannianEDistOf_triangle g₀)
  let instβ : PseudoEMetricSpace
      ((H.rescale c hc).toHistory.stageAt (H.rescaleTime hc t)).Carrier :=
    PseudoEMetricSpace.ofEDist (fun x y => riemannianEDistOf g₁ x y)
      (riemannianEDistOf_self g₁)
      (riemannianEDistOf_comm g₁)
      (DifferentialGeometry.riemannianEDistOf_triangle g₁)
  have hinj : Function.Injective (H.castRescale hc t) := by
    intro u v huv
    exact eq_of_heq (((H.heq_castRescale hc t u).symm.trans (heq_of_eq huv)).trans
      (H.heq_castRescale hc t v))
  let e : (H.toHistory.stageAt t).Carrier ≃
      ((H.rescale c hc).toHistory.stageAt (H.rescaleTime hc t)).Carrier :=
    Equiv.ofBijective (H.castRescale hc t) ⟨hinj, H.castRescale_surjective hc t⟩
  have he_apply (u : (H.toHistory.stageAt t).Carrier) :
      e u = H.castRescale hc t u := rfl
  have hedist (u v : (H.toHistory.stageAt t).Carrier) :
      @edist _ instβ.toEDist (e u) (e v) =
        ENNReal.ofReal (Real.sqrt c⁻¹) * @edist _ instα.toEDist u v := by
    change riemannianEDistOf g₁ (e u) (e v) =
      ENNReal.ofReal (Real.sqrt c⁻¹) * riemannianEDistOf g₀ u v
    exact H.edist_castRescale hc t u v
  have hs : 0 < Real.sqrt c⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hc)
  have hc0 : ENNReal.ofReal (Real.sqrt c⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hs).ne'
  have hctop : ENNReal.ofReal (Real.sqrt c⁻¹) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hgen := @DifferentialGeometry.MetricSpace.mem_eball_map_iff_of_edist_mul
    (H.toHistory.stageAt t).Carrier
    ((H.rescale c hc).toHistory.stageAt (H.rescaleTime hc t)).Carrier
    instα instβ e (c := ENNReal.ofReal (Real.sqrt c⁻¹)) (r := ENNReal.ofReal r)
    hc0 hctop hedist (p := p) (x := x)
  have hrad : ENNReal.ofReal (Real.sqrt c⁻¹) * ENNReal.ofReal r =
      ENNReal.ofReal (r / Real.sqrt c) := by
    rw [← ENNReal.ofReal_mul hs.le, Real.sqrt_inv, div_eq_mul_inv, mul_comm]
  rw [hrad] at hgen
  rw [Metric.mem_eball, Metric.mem_eball] at hgen
  rw [he_apply p, he_apply x] at hgen
  rw [edist_comm] at hgen
  have hgen' : riemannianEDistOf g₁ (H.castRescale hc t p) (H.castRescale hc t x) <
      ENNReal.ofReal (r / Real.sqrt c) ↔
      riemannianEDistOf g₀ x p < ENNReal.ofReal r := hgen
  rw [riemannianEDistOf_comm g₀ x p] at hgen'
  exact hgen'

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
