module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace MeasureTheory

theorem prod_halfEllipsoid_volume_eq {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (x : X) (z₀ r : ℝ) (hr : 0 ≤ r) :
    (μ.prod volume) {p : X × ℝ | 0 ≤ p.2 ∧
      (p.2 - z₀) ^ 2 + (edist x p.1).toReal ^ 2 < r ^ 2} =
      ENNReal.ofReal (∫ y in max (-r) (-z₀)..r,
        (μ (Metric.ball x (Real.sqrt (r ^ 2 - y ^ 2)))).toReal) := by
  let D : X → ℝ := fun t => (edist x t).toReal
  have hne (t : X) : edist x t ≠ ⊤ := edist_ne_top x t
  have hcont : Continuous fun t : X => edist x t :=
    continuous_edist.comp (continuous_const.prodMk continuous_id)
  have hDcont : Continuous D := ENNReal.continuousOn_toReal.comp_continuous hcont hne
  let S : Set (X × ℝ) := {p | 0 ≤ p.2 ∧ (p.2 - z₀) ^ 2 + D p.1 ^ 2 < r ^ 2}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt (((measurable_snd.sub_const z₀).pow_const 2).add
        ((hDcont.measurable.comp measurable_fst).pow_const 2)) measurable_const)
  have hSfinite : (μ.prod volume) S < ⊤ := by
    have hSsub : S ⊆ Set.univ ×ˢ Set.Icc (z₀ - r) (z₀ + r) := by
      intro p hp
      refine ⟨mem_univ _, ?_⟩
      have hpS : 0 ≤ p.2 ∧ (p.2 - z₀) ^ 2 + (edist x p.1).toReal ^ 2 < r ^ 2 := by
        simpa only [S, D, mem_ofPred_eq] using hp
      have hsq : (p.2 - z₀) ^ 2 < r ^ 2 := by
        nlinarith [hpS.2, sq_nonneg (edist x p.1).toReal]
      have habs : |p.2 - z₀| < r := by
        have := (sq_lt_sq.mp hsq)
        simpa only [abs_of_nonneg hr] using this
      rcases abs_lt.mp habs with ⟨hlo, hhi⟩
      constructor <;> linarith
    have hfin : (μ.prod volume) (Set.univ ×ˢ Set.Icc (z₀ - r) (z₀ + r)) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (measure_lt_top μ Set.univ)
        (isCompact_Icc (a := z₀ - r) (b := z₀ + r)).measure_lt_top
    exact lt_of_le_of_lt (measure_mono hSsub) hfin
  let B : ℝ → ℝ≥0∞ := fun y => μ (Metric.ball x (Real.sqrt (r ^ 2 - y ^ 2)))
  have hBtop (y : ℝ) : B y ≠ ⊤ := (measure_lt_top μ _).ne
  have hB0 (y : ℝ) (hy : r ^ 2 - y ^ 2 ≤ 0) : B y = 0 := by
    refine le_antisymm ?_ zero_le
    simp only [B, Real.sqrt_eq_zero'.2 hy, Metric.ball_zero, measure_empty, le_refl]
  have hslice (z : ℝ) : μ ((fun t => (t, z)) ⁻¹' S) =
      (Ici (0 : ℝ)).indicator (fun z => B (z - z₀)) z := by
    by_cases hz : 0 ≤ z
    · rw [indicator_of_mem (mem_Ici.2 hz)]
      have hset : (fun t => (t, z)) ⁻¹' S =
          Metric.ball x (Real.sqrt (r ^ 2 - (z - z₀) ^ 2)) := by
        ext t
        simp only [S, mem_preimage, mem_ofPred_eq, Metric.mem_ball', D, dist_edist]
        rw [Real.lt_sqrt ENNReal.toReal_nonneg]
        constructor
        · rintro ⟨-, h⟩
          nlinarith
        · intro h
          exact ⟨hz, by nlinarith⟩
      rw [hset]
    · rw [indicator_of_notMem (fun h => hz (mem_Ici.1 h))]
      have hset : (fun t => (t, z)) ⁻¹' S = ∅ := by
        ext t
        simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd h hz
      rw [hset, measure_empty]
  have hμ₀ : (μ.prod volume) S = ∫⁻ y, (Ici (-z₀)).indicator B y := by
    have hfub : (μ.prod volume) S = ∫⁻ z, μ ((fun t => (t, z)) ⁻¹' S) :=
      Measure.prod_apply_symm hS
    rw [hfub, lintegral_congr hslice, ← lintegral_add_right_eq_self _ z₀]
    refine lintegral_congr fun y => ?_
    simp only [indicator_apply, mem_Ici, add_sub_cancel_right, neg_le_iff_add_nonneg]
  have hmeasA : Monotone fun s : ℝ => (μ (Metric.ball x s)).toReal := by
    intro s t hst
    exact ENNReal.toReal_mono (measure_lt_top μ _).ne
      (measure_mono (Metric.ball_subset_ball hst))
  have hreal : (μ.prod volume) S =
      ENNReal.ofReal (∫ y in max (-r) (-z₀)..r, (B y).toReal) := by
    rw [show (μ.prod volume) S = ENNReal.ofReal ((μ.prod volume) S).toReal from
      (ENNReal.ofReal_toReal hSfinite.ne).symm]
    congr 1
    rcases le_or_gt (max (-r) (-z₀)) r with hle | hlt
    · have hind : (fun y => (Ici (-z₀)).indicator B y) =
          fun y => (Icc (max (-r) (-z₀)) r).indicator B y := by
        funext y
        by_cases hy : y ∈ Icc (max (-r) (-z₀)) r
        · rw [indicator_of_mem hy, indicator_of_mem (mem_Ici.2 ((le_max_right _ _).trans hy.1))]
        · rw [indicator_of_notMem hy]
          by_cases hy' : -z₀ ≤ y
          · rw [indicator_of_mem (mem_Ici.2 hy')]
            apply hB0
            simp only [mem_Icc, max_le_iff, not_and_or, not_le] at hy
            rcases hy with (h | h) | h
            · nlinarith
            · exact absurd hy' (not_le.2 h)
            · nlinarith
          · exact indicator_of_notMem (fun h => hy' (mem_Ici.1 h)) _
      have hlin : (μ.prod volume) S = ∫⁻ y in Ioc (max (-r) (-z₀)) r, B y := by
        rw [hμ₀, hind, lintegral_indicator measurableSet_Icc,
          Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hmeasB : Measurable fun y : ℝ => (B y).toReal :=
        hmeasA.measurable.comp (Real.continuous_sqrt.comp
          (continuous_const.sub (continuous_pow 2))).measurable
      rw [intervalIntegral.integral_of_le hle,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
          hmeasB.aestronglyMeasurable, hlin]
      congr 1
      exact lintegral_congr fun y => (ENNReal.ofReal_toReal (hBtop y)).symm
    · have hz : r < -z₀ := by
        rcases max_choice (-r) (-z₀) with h | h
        · rw [h] at hlt
          linarith
        · rwa [h] at hlt
      have hzero : (μ.prod volume) S = 0 := by
        rw [hμ₀]
        refine (lintegral_congr fun y => ?_).trans lintegral_zero
        by_cases hy : -z₀ ≤ y
        · rw [indicator_of_mem (mem_Ici.2 hy)]
          exact hB0 y (by nlinarith)
        · exact indicator_of_notMem (fun h => hy (mem_Ici.1 h)) _
      rw [hzero, ENNReal.toReal_zero]
      have hint : ∫ y in max (-r) (-z₀)..r, (B y).toReal =
          ∫ _y in max (-r) (-z₀)..r, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_ge hlt.le] at hy
        rw [hB0 y (by nlinarith [hy.1]), ENNReal.toReal_zero]
      rw [hint, intervalIntegral.integral_zero]
  exact hreal

end MeasureTheory
