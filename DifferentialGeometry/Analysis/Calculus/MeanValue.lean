module

public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous.Energy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open Set Filter MeasureTheory

namespace DifferentialGeometry.Analysis

theorem dist_le_of_norm_deriv_le_of_mem_closedBall
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c c' : ℝ → F} {z0 : F} {R M T : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hMT : M * T ≤ R)
    (h0 : c 0 = z0)
    (hderiv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt c (c' s) (Set.Icc 0 T) s)
    (hbound : ∀ s ∈ Set.Icc 0 T, dist (c s) z0 ≤ R → ‖c' s‖ ≤ M) :
    ∀ s ∈ Set.Icc 0 T, dist (c s) z0 ≤ M * s := by
  classical
  have hR_pos : 0 < R := lt_of_lt_of_le (mul_pos hM hT) hMT
  set G : Set ℝ := {t ∈ Set.Icc (0:ℝ) T | ∀ s ∈ Set.Icc (0:ℝ) t, dist (c s) z0 ≤ R}
    with hG_def
  have hbd_on_G : ∀ t ∈ G, ∀ s ∈ Set.Icc (0:ℝ) t, dist (c s) z0 ≤ M * s := by
    intro t ht s hs
    obtain ⟨ht_Icc, ht_R⟩ := ht
    have hsT : s ∈ Set.Icc (0:ℝ) T := ⟨hs.1, le_trans hs.2 ht_Icc.2⟩
    have hsub : Set.Icc (0:ℝ) s ⊆ Set.Icc (0:ℝ) T := Set.Icc_subset_Icc le_rfl hsT.2
    have hderiv' : ∀ r ∈ Set.Icc (0:ℝ) s, HasDerivWithinAt c (c' r) (Set.Icc 0 s) r :=
      fun r hr => (hderiv r (hsub hr)).mono hsub
    have hbnd' : ∀ r ∈ Set.Icc (0:ℝ) s, ‖c' r‖ ≤ M := fun r hr =>
      hbound r (hsub hr) (ht_R r ⟨hr.1, le_trans hr.2 hs.2⟩)
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (f := c) (f' := c')
      (C := M) (a := (0:ℝ)) (b := s) hderiv'
      (fun r hr => hbnd' r ⟨hr.1, le_of_lt hr.2⟩) s (Set.right_mem_Icc.mpr hs.1)
    rw [dist_eq_norm]
    calc ‖c s - z0‖ = ‖c s - c 0‖ := by rw [h0]
      _ ≤ M * (s - 0) := hseg
      _ = M * s := by rw [sub_zero]
  have h0_G : (0:ℝ) ∈ G := by
    refine ⟨⟨le_refl _, le_of_lt hT⟩, fun s hs => ?_⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rw [hs0, h0, dist_self]
    exact le_of_lt hR_pos
  have hG_bdd : BddAbove G := ⟨T, fun t ht => ht.1.2⟩
  have hG_ne : G.Nonempty := ⟨0, h0_G⟩
  set t0 : ℝ := sSup G with ht0_def
  have ht0_nonneg : 0 ≤ t0 := le_csSup hG_bdd h0_G
  have ht0_le : t0 ≤ T := csSup_le hG_ne (fun t ht => ht.1.2)
  have ht0_G : t0 ∈ G := by
    refine ⟨⟨ht0_nonneg, ht0_le⟩, fun s hs => ?_⟩
    rcases lt_or_eq_of_le hs.2 with hst | hst
    · obtain ⟨t, ht_G, hst'⟩ := exists_lt_of_lt_csSup hG_ne hst
      exact ht_G.2 s ⟨hs.1, le_of_lt hst'⟩
    · rw [hst]
      rcases eq_or_lt_of_le ht0_nonneg with h0' | h0'
      · rw [← h0', h0, dist_self]
        exact le_of_lt hR_pos
      · have hsub_cwa : ContinuousWithinAt (fun r => c r - z0) (Set.Ico 0 t0) t0 :=
          (((hderiv t0 ⟨ht0_nonneg, ht0_le⟩).continuousWithinAt).mono
            (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl ht0_le))).sub
            continuousWithinAt_const
        have hφ_within : ContinuousWithinAt (fun r => dist (c r) z0) (Set.Ico 0 t0) t0 := by
          simpa only [dist_eq_norm] using hsub_cwa.norm
        have : (nhdsWithin t0 (Set.Ico (0:ℝ) t0)).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (ne_of_lt h0')]
          exact ⟨ht0_nonneg, le_refl _⟩
        refine le_of_tendsto hφ_within.tendsto ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        obtain ⟨t, ht_G, hrt⟩ := exists_lt_of_lt_csSup hG_ne hr.2
        exact ht_G.2 r ⟨hr.1, le_of_lt hrt⟩
  have ht0_eq : t0 = T := by
    by_contra hne
    have ht0_lt : t0 < T := lt_of_le_of_ne ht0_le hne
    have hstrict : dist (c t0) z0 ≤ M * t0 := hbd_on_G t0 ht0_G t0 ⟨ht0_nonneg, le_refl _⟩
    have hstrict' : dist (c t0) z0 < R :=
      lt_of_le_of_lt hstrict (lt_of_lt_of_le (mul_lt_mul_of_pos_left ht0_lt hM) hMT)
    have hball_nhds : {x : F | dist x z0 < R} ∈ nhds (c t0) :=
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds hstrict'
    have hpreim : c ⁻¹' {x : F | dist x z0 < R} ∈ nhdsWithin t0 (Set.Icc 0 T) :=
      (hderiv t0 ⟨ht0_nonneg, ht0_le⟩).continuousWithinAt.preimage_mem_nhdsWithin hball_nhds
    rw [Metric.mem_nhdsWithin_iff] at hpreim
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hpreim
    set t1 : ℝ := min (t0 + δ / 2) T with ht1_def
    have ht1_gt : t0 < t1 := by
      rw [ht1_def]
      exact lt_min (by linarith) ht0_lt
    have ht1_le : t1 ≤ T := min_le_right _ _
    have ht1_G : t1 ∈ G := by
      refine ⟨⟨le_trans ht0_nonneg (le_of_lt ht1_gt), ht1_le⟩, fun s hs => ?_⟩
      by_cases hsl : s ≤ t0
      · exact ht0_G.2 s ⟨hs.1, hsl⟩
      · push Not at hsl
        have hs_time : s ∈ Metric.ball t0 δ ∩ Set.Icc (0:ℝ) T := by
          refine ⟨?_, ⟨hs.1, le_trans hs.2 ht1_le⟩⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          refine ⟨by linarith, ?_⟩
          have h1 : t1 ≤ t0 + δ / 2 := min_le_left _ _
          linarith [hs.2]
        have hres := hδ_sub hs_time
        rw [Set.mem_preimage, Set.mem_ofPred_eq] at hres
        exact le_of_lt hres
    exact absurd (le_csSup hG_bdd ht1_G) (not_le.mpr ht1_gt)
  intro s hs
  rw [← ht0_eq] at hs
  exact hbd_on_G t0 ht0_G s hs

namespace Calculus

theorem norm_sub_sq_le_integral_lineMap_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (x y : E) :
    ‖u x - u y‖ ^ 2 ≤ ‖x - y‖ ^ 2 *
      ∫ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (AffineMap.lineMap x y t)‖ ^ 2 := by
  let v : ℝ → ℝ := u ∘ AffineMap.lineMap x y
  have hv (t : ℝ) : HasDerivAt v
      (fderiv ℝ u (AffineMap.lineMap x y t) (y - x)) t :=
    hu.differentiable (by norm_num) |>.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      AffineMap.hasDerivAt_lineMap
  have hline : Continuous (fun t : ℝ => AffineMap.lineMap x y t) := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hcont : Continuous (fun t => fderiv ℝ u (AffineMap.lineMap x y t) (y - x)) :=
    ((hu.continuous_fderiv (by norm_num)).comp hline).clm_apply continuous_const
  have heq : (∫ t in Icc (0 : ℝ) 1,
      fderiv ℝ u (AffineMap.lineMap x y t) (y - x)) = u y - u x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simpa only [v, Function.comp_apply, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hv t)
        (hcont.intervalIntegrable 0 1)
  have hm : MemLp (fun t => fderiv ℝ u (AffineMap.lineMap x y t) (y - x)) 2
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    obtain ⟨R, hR⟩ := (isCompact_Icc.image hcont).isBounded.exists_norm_le
    apply MemLp.of_bound hcont.aestronglyMeasurable R
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hR _ (mem_image_of_mem _ ht)
  have hcs := integral_sq_le_measure_mul_integral_sq hm
  rw [heq] at hcs
  have hmeasure : (volume.restrict (Icc (0 : ℝ) 1)).real univ = 1 := by
    simp [Measure.real]
  rw [hmeasure, one_mul] at hcs
  have hi : IntegrableOn (fun t => ‖fderiv ℝ u (AffineMap.lineMap x y t)‖ ^ 2)
      (Icc (0 : ℝ) 1) := by
    apply Continuous.integrableOn_Icc
    exact (((hu.continuous_fderiv (by norm_num)).comp hline).norm).pow 2
  calc
    _ = (u y - u x) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; ring
    _ ≤ ∫ t in Icc (0 : ℝ) 1, (fderiv ℝ u (AffineMap.lineMap x y t) (y - x)) ^ 2 := hcs
    _ ≤ ∫ t in Icc (0 : ℝ) 1, ‖x - y‖ ^ 2 * ‖fderiv ℝ u (AffineMap.lineMap x y t)‖ ^ 2 := by
      apply integral_mono_ae hm.integrable_sq (hi.const_mul _)
      apply Eventually.of_forall
      intro t
      have h := (fderiv ℝ u (AffineMap.lineMap x y t)).le_opNorm (y - x)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
      simpa only [Real.norm_eq_abs, sq_abs, mul_pow, norm_sub_rev y x, mul_comm] using hsq
    _ = _ := integral_const_mul _ _

end Calculus

end DifferentialGeometry.Analysis
end
section IntegralMeanValue

noncomputable section

namespace DifferentialGeometry.Analysis

open MeasureTheory Set
open scoped ENNReal

theorem abs_sub_le_of_abs_deriv_le_mul_of_lintegral_le
    {f fp v : ℝ → ℝ} {a b c d K B : ℝ}
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Icc c d) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hderiv : ∀ w ∈ Set.Icc a b, HasDerivAt f (fp w) w)
    (hbd : ∀ w ∈ Set.Icc a b, |fp w| ≤ K * v w)
    (hint : (∫⁻ w in Set.Icc c d, ENNReal.ofReal (v w)) ≤ ENNReal.ofReal B) :
    |f b - f a| ≤ K * B := by
  have hderiv' : ∀ w ∈ Set.uIcc a b, HasDerivAt f (deriv f w) w := by
    intro w hw
    rw [Set.uIcc_of_le hab] at hw
    have h := hderiv w hw
    rw [h.deriv]
    exact h
  have hbd' : ∀ w ∈ Set.Icc a b, |deriv f w| ≤ K * v w := by
    intro w hw
    rw [(hderiv w hw).deriv]
    exact hbd w hw
  have hmono : (∫⁻ w in Set.Ioc a b, ‖deriv f w‖ₑ) ≤
      ENNReal.ofReal K * ENNReal.ofReal B := by
    have h1 : (∫⁻ w in Set.Ioc a b, ‖deriv f w‖ₑ) ≤
        ∫⁻ w in Set.Ioc a b, ENNReal.ofReal K * ENNReal.ofReal (v w) := by
      refine lintegral_mono_ae ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with w hw
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal (hbd' w (Set.Ioc_subset_Icc_self hw))
    have h2 : (∫⁻ w in Set.Ioc a b, ENNReal.ofReal K * ENNReal.ofReal (v w)) =
        ENNReal.ofReal K * ∫⁻ w in Set.Ioc a b, ENNReal.ofReal (v w) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have h3 : (∫⁻ w in Set.Ioc a b, ENNReal.ofReal (v w)) ≤ ENNReal.ofReal B :=
      le_trans (lintegral_mono_set (Set.Ioc_subset_Icc_self.trans hsub)) hint
    calc (∫⁻ w in Set.Ioc a b, ‖deriv f w‖ₑ)
        ≤ ∫⁻ w in Set.Ioc a b, ENNReal.ofReal K * ENNReal.ofReal (v w) := h1
      _ = ENNReal.ofReal K * ∫⁻ w in Set.Ioc a b, ENNReal.ofReal (v w) := h2
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal B := mul_le_mul' le_rfl h3
  have hfin : HasFiniteIntegral (deriv f) (volume.restrict (Set.Ioc a b)) := by
    rw [hasFiniteIntegral_iff_enorm]
    exact lt_of_le_of_lt hmono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hintg : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      ⟨(stronglyMeasurable_deriv f).aestronglyMeasurable, hfin⟩
  have hFTC : ∫ w in a..b, deriv f w = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv' hintg
  have hnorm : ‖f b - f a‖ ≤
      (∫⁻ w in Set.Ioc a b, ENNReal.ofReal ‖deriv f w‖).toReal := by
    rw [← hFTC, intervalIntegral.integral_of_le hab]
    exact norm_integral_le_lintegral_norm _
  have heq : (∫⁻ w in Set.Ioc a b, ENNReal.ofReal ‖deriv f w‖) =
      ∫⁻ w in Set.Ioc a b, ‖deriv f w‖ₑ := by
    refine lintegral_congr fun w => ?_
    rw [ofReal_norm]
  rw [heq] at hnorm
  have htoReal : (∫⁻ w in Set.Ioc a b, ‖deriv f w‖ₑ).toReal ≤ K * B := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne hmono
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, ENNReal.toReal_ofReal hB] at h
  rw [Real.norm_eq_abs] at hnorm
  linarith

end DifferentialGeometry.Analysis
end
end IntegralMeanValue
