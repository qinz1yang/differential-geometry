module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

section

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis

theorem exists_integral_sq_threshold_of_holder {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasureSpace X] [BorelSpace X]
    [MeasureTheory.IsFiniteMeasureOnCompacts (volume : Measure X)]
    [Measure.IsOpenPosMeasure (volume : Measure X)]
    [NormedAddCommGroup Y]
    {R alpha H : ℝ} (hR : 0 < R) (halpha : 0 < alpha)
    {e : Y} (he : ‖e‖ = 1) :
    ∃ epsilon > 0, ∀ G : X → Y,
      (∀ x ∈ Metric.ball (0 : X) R, ∀ y ∈ Metric.ball (0 : X) R,
        ‖G x - G y‖ ≤ H * ‖x - y‖ ^ alpha) →
      IntegrableOn (fun x => ‖G x - e‖ ^ 2) (Metric.ball (0 : X) R) →
      (∫ x in Metric.ball (0 : X) R, ‖G x - e‖ ^ 2) < epsilon →
      G 0 ≠ 0 := by
  have hmod : Continuous (fun x : X => H * ‖x‖ ^ alpha) :=
    continuous_const.mul (continuous_norm.rpow_const (fun _ => Or.inr halpha.le))
  have hcenter : H * ‖(0 : X)‖ ^ alpha < 1 / 2 := by
    rw [norm_zero, Real.zero_rpow halpha.ne']
    nlinarith
  have hsmallN : ∀ᶠ x : X in 𝓝 0, H * ‖x‖ ^ alpha < 1 / 2 :=
    hmod.continuousAt.eventually (gt_mem_nhds hcenter)
  obtain ⟨r, hr, hrsmall⟩ := Metric.mem_nhds_iff.mp hsmallN
  let delta : ℝ := min r R / 2
  have hdelta : 0 < delta := half_pos (lt_min hr hR)
  have hdeltar : delta ≤ r :=
    (half_le_self (le_of_lt (lt_min hr hR))).trans (min_le_left _ _)
  have hdeltaR : delta ≤ R :=
    (half_le_self (le_of_lt (lt_min hr hR))).trans (min_le_right _ _)
  have hsubset : Metric.ball (0 : X) delta ⊆ Metric.ball 0 R :=
    _root_.Metric.ball_subset_ball hdeltaR
  have hfinite : volume (Metric.ball (0 : X) delta) ≠ ∞ :=
    measure_ball_lt_top.ne
  have hvolume : 0 < (volume (Metric.ball (0 : X) delta)).toReal :=
    ENNReal.toReal_pos
      (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hdelta⟩).ne' hfinite
  refine ⟨(1 / 4 : ℝ) * (volume (Metric.ball (0 : X) delta)).toReal, by positivity, ?_⟩
  intro G hHolder hInt hError hzero
  have hlower : ∀ x ∈ Metric.ball (0 : X) delta, (1 / 4 : ℝ) ≤ ‖G x - e‖ ^ 2 := by
    intro x hx
    have hG := hHolder x (hsubset hx) 0 (mem_ball_self hR)
    simp only [hzero, sub_zero] at hG
    have hGsmall : ‖G x‖ < 1 / 2 :=
      lt_of_le_of_lt hG (hrsmall ((_root_.Metric.ball_subset_ball hdeltar) hx))
    have htriangle : ‖e‖ ≤ ‖G x - e‖ + ‖G x‖ := by
      calc
        ‖e‖ = ‖e - G x + G x‖ := by rw [sub_add_cancel]
        _ ≤ ‖e - G x‖ + ‖G x‖ := norm_add_le _ _
        _ = ‖G x - e‖ + ‖G x‖ := by rw [norm_sub_rev e (G x)]
    rw [he] at htriangle
    have herr : (1 / 2 : ℝ) ≤ ‖G x - e‖ := by linarith
    nlinarith [sq_nonneg (‖G x - e‖ - (1 / 2 : ℝ))]
  have hinner : (1 / 4 : ℝ) * (volume (Metric.ball (0 : X) delta)).toReal ≤
      ∫ x in Metric.ball (0 : X) delta, ‖G x - e‖ ^ 2 :=
    setIntegral_ge_of_const_le_real measurableSet_ball hfinite hlower (hInt.mono_set hsubset)
  have hmono : (∫ x in Metric.ball (0 : X) delta, ‖G x - e‖ ^ 2) ≤
      ∫ x in Metric.ball (0 : X) R, ‖G x - e‖ ^ 2 :=
    setIntegral_mono_set hInt (Filter.Eventually.of_forall (fun x => sq_nonneg ‖G x - e‖))
      (Filter.Eventually.of_forall (fun _ hx => hsubset hx))
  exact (not_lt_of_ge (hinner.trans hmono)) hError

end DifferentialGeometry.Analysis
end
end

set_option autoImplicit false
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem exists_l2_threshold_for_nonzero_at_center_of_uniform_holder
    (R : ℝ) (hR : 0 < R) (H : ℝ≥0) (e : V) (he : ‖e‖ = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ G : V → V,
      (∀ x ∈ Metric.ball (0 : V) R, ∀ y ∈ Metric.ball (0 : V) R,
        ‖G x - G y‖ ≤ (H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ)) →
      IntegrableOn (fun x => ‖G x - e‖ ^ 2) (Metric.ball (0 : V) R) volume →
      (∫ x in Metric.ball (0 : V) R, ‖G x - e‖ ^ 2) < ε →
      G 0 ≠ 0 := by
  obtain ⟨epsilon, hepsilon, hthreshold⟩ :=
    exists_integral_sq_threshold_of_holder (X := V) (Y := V)
      (R := R) (alpha := 1 / 2) (H := (H : ℝ)) hR (by norm_num) he
  refine ⟨epsilon, hepsilon, ?_⟩
  intro G hHolder hInt hError
  exact hthreshold G hHolder hInt hError

end DifferentialGeometry.Analysis
