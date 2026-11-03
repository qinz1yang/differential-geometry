module

public import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotient.WeakDerivative
public import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotient.WeakDerivativeBound

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma integral_indicator_sq_mul
    {a u : E → ℝ} (k : Fin d) (h c : ℝ) :
    (∫ x, c * (Set.indicator (tsupport a) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2) =
      c * ∫ x in tsupport a, (diffQuot k h u x)^2 := by
  rw [show (fun x : E => c *
        (Set.indicator (tsupport a) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2) =
      fun x : E => c * (Set.indicator (tsupport a)
        (fun y : E => (diffQuot k h u y)^2) x) from by
      funext x
      by_cases hx : x ∈ tsupport a
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
        ring]
  rw [integral_const_mul,
    MeasureTheory.integral_indicator (isClosed_tsupport a).measurableSet]

omit [NeZero d] in
private lemma pointwise_sq_bound
    {a u g : E → ℝ} (N : ℝ)
    (k : Fin d) (h : ℝ)
    (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    (hderiv : ∀ x, |(fderiv ℝ a x) (EuclideanSpace.single k 1)| ≤ 2 * N) :
    ∀ x : E,
      (a x * diffQuot k h g x +
        (fderiv ℝ a x) (EuclideanSpace.single k 1) *
          diffQuot k h u x)^2 ≤
        8 * N^2 *
          (Set.indicator (tsupport a) (fun _ : E => (1 : ℝ)) x) *
          (diffQuot k h u x)^2 +
        2 * a x * (diffQuot k h g x)^2 := by
  intro x
  set T1 : ℝ := a x * diffQuot k h g x with hT1_def
  set T2 : ℝ :=
    (fderiv ℝ a x) (EuclideanSpace.single k 1) *
      diffQuot k h u x with hT2_def
  have h_sq_sum : (T1 + T2)^2 ≤ 2 * T1^2 + 2 * T2^2 := by
    nlinarith [sq_nonneg (T1 - T2)]
  refine h_sq_sum.trans ?_
  have hT1 : 2 * T1^2 ≤ 2 * a x * (diffQuot k h g x)^2 := by
    have ha_sq_le : (a x)^2 ≤ a x := by
      nlinarith [ha0 x, ha1 x]
    calc
      2 * T1^2 = 2 * ((a x)^2 * (diffQuot k h g x)^2) := by
        rw [hT1_def]
        ring
      _ ≤ 2 * (a x * (diffQuot k h g x)^2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ha_sq_le (sq_nonneg _)) (by norm_num)
      _ = 2 * a x * (diffQuot k h g x)^2 := by ring
  have hT2 : 2 * T2^2 ≤
      8 * N^2 * (Set.indicator (tsupport a) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2 := by
    rw [hT2_def]
    by_cases hx : x ∈ tsupport a
    · rw [Set.indicator_of_mem hx]
      have hsquare :
          ((fderiv ℝ a x) (EuclideanSpace.single k 1))^2 ≤
            4 * N^2 := by
        have habs_sq := pow_le_pow_left₀
          (abs_nonneg ((fderiv ℝ a x) (EuclideanSpace.single k 1)))
          (hderiv x) 2
        rw [sq_abs] at habs_sq
        nlinarith [habs_sq]
      calc
        2 * (((fderiv ℝ a x) (EuclideanSpace.single k 1) *
              diffQuot k h u x)^2)
            = 2 * (((fderiv ℝ a x)
                (EuclideanSpace.single k 1))^2 * (diffQuot k h u x)^2) := by ring
        _ ≤ 2 * ((4 * N^2) * (diffQuot k h u x)^2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)) (by norm_num)
        _ = 8 * N^2 * 1 * (diffQuot k h u x)^2 := by ring
    · rw [Set.indicator_of_notMem hx]
      have heq : a =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
        refine eventually_of_mem ((isClosed_tsupport a).isOpen_compl.mem_nhds hx) ?_
        intro y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfderiv : fderiv ℝ a x = fderiv ℝ (fun _ : E => (0 : ℝ)) x :=
        Filter.EventuallyEq.fderiv_eq heq
      rw [hfderiv]
      simp
  calc
    2 * T1^2 + 2 * T2^2 ≤
        2 * a x * (diffQuot k h g x)^2 +
          8 * N^2 *
            (Set.indicator (tsupport a) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2 := add_le_add hT1 hT2
    _ = 8 * N^2 *
          (Set.indicator (tsupport a) (fun _ : E => (1 : ℝ)) x) *
          (diffQuot k h u x)^2 +
        2 * a x * (diffQuot k h g x)^2 := by ring

omit [NeZero d] in
private lemma diffQuot_mul_zero_off_cthickening
    {a u : E → ℝ} (k : Fin d) (h : ℝ) :
    ∀ x, x ∉ cthickening (|h| + 1) (tsupport a) →
      diffQuot k (-h) (fun y => a y * diffQuot k h u y) x = 0 := by
  intro x hx
  by_cases hh : h = 0
  · subst h
    simp [diffQuot_zero_h]
  · have h_radius : 0 < |h| + 1 := by positivity
    have hx_not_thick : x ∉ thickening (|h| + 1) (tsupport a) :=
      fun hmem => hx (thickening_subset_cthickening _ _ hmem)
    have hx_not_supp : x ∉ tsupport a := by
      intro hxs
      exact hx_not_thick (self_subset_thickening h_radius _ hxs)
    have hx_shift_not_supp : x + (-h) • EuclideanSpace.single k 1 ∉ tsupport a := by
      intro hxs
      apply hx_not_thick
      rw [mem_thickening_iff]
      refine ⟨x + (-h) • EuclideanSpace.single k 1, hxs, ?_⟩
      have hdist : dist x (x + (-h) • EuclideanSpace.single k 1) = |h| := by
        rw [dist_eq_norm]
        have hsub : x - (x + (-h) • EuclideanSpace.single k 1) =
            h • EuclideanSpace.single k 1 := by
          module
        rw [hsub, norm_smul, PiLp.norm_single, norm_one, mul_one]
        exact Real.norm_eq_abs h
      rw [hdist]
      linarith [le_abs_self h]
    have hx0 : a x = 0 := image_eq_zero_of_notMem_tsupport hx_not_supp
    have hx1 : a (x + (-h) • EuclideanSpace.single k 1) = 0 :=
      image_eq_zero_of_notMem_tsupport hx_shift_not_supp
    rw [diffQuot_apply_of_ne k (neg_ne_zero.mpr hh)]
    have hx1' : a (x + -(h • EuclideanSpace.single k 1)) = 0 := by
      simpa only [neg_smul] using hx1
    simp [hx0, hx1']

omit [NeZero d] in
theorem integral_sq_diffQuot_mul_diffQuot_le
    {u g a : E → ℝ} {k : Fin d} {h : ℝ}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hwp : DeGiorgi.HasWeakPartialDeriv k g u Set.univ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hac : HasCompactSupport a)
    (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    {N : ℝ} (hN : 0 ≤ N)
    (hda : ∀ x, |(fderiv ℝ a x) (EuclideanSpace.single k 1)| ≤ 2 * N) :
    ∫ x, (diffQuot k (-h) (fun y => a y * diffQuot k h u y) x) ^ 2 ≤
      (8 * N ^ 2 * ∫ x in tsupport a, (diffQuot k h u x) ^ 2) +
        2 * ∫ x, a x * (diffQuot k h g x) ^ 2 := by
  classical
  by_cases hh : h = 0
  · subst h
    simp [diffQuot_zero_h]
  have hu_loc : LocallyIntegrable u ((volume : Measure E).restrict Set.univ) := by
    simpa only [Measure.restrict_univ] using hu.locallyIntegrable (by norm_num)
  have hg_loc : LocallyIntegrable g ((volume : Measure E).restrict Set.univ) := by
    simpa only [Measure.restrict_univ] using hg.locallyIntegrable (by norm_num)
  let F : E → ℝ := fun y => a y * diffQuot k h u y
  let G : E → ℝ := fun y =>
    a y * diffQuot k h g y +
      (fderiv ℝ a y) (EuclideanSpace.single k 1) * diffQuot k h u y
  have hF_wp : DeGiorgi.HasWeakPartialDeriv k G F Set.univ := by
    dsimp only [F, G]
    exact DeGiorgi.HasWeakPartialDeriv.mul_smooth (Ω := Set.univ) isOpen_univ
      (hasWeakPartialDeriv_diffQuot k k h hu_loc hg_loc hwp) ha
      (by
        simpa only [Measure.restrict_univ] using
          locallyIntegrable_diffQuot k h (by
            simpa only [Measure.restrict_univ] using hu.locallyIntegrable (by norm_num)))
      (by
        simpa only [Measure.restrict_univ] using
          locallyIntegrable_diffQuot k h (by
            simpa only [Measure.restrict_univ] using hg.locallyIntegrable (by norm_num)))
  have h_dq_u_l2 : MemLp (diffQuot k h u) 2 (volume : Measure E) :=
    memLp_diffQuot k h hu
  have h_dq_g_l2 : MemLp (diffQuot k h g) 2 (volume : Measure E) :=
    memLp_diffQuot k h hg
  have ha_abs : ∀ x, |a x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (ha0 x)]
    exact ha1 x
  have hF_l2 : MemLp F 2 (volume : Measure E) := by
    refine MemLp.mono h_dq_u_l2
      (ha.continuous.aestronglyMeasurable.mul h_dq_u_l2.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc
      |a x| * |diffQuot k h u x| ≤ 1 * |diffQuot k h u x| :=
        mul_le_mul_of_nonneg_right (ha_abs x) (abs_nonneg _)
      _ = |diffQuot k h u x| := one_mul _
  have hG_l2 : MemLp G 2 (volume : Measure E) := by
    have hT1 : MemLp (fun y : E => a y * diffQuot k h g y) 2
        (volume : Measure E) := by
      refine MemLp.mono h_dq_g_l2
        (ha.continuous.aestronglyMeasurable.mul h_dq_g_l2.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      calc
        |a x| * |diffQuot k h g x| ≤ 1 * |diffQuot k h g x| :=
          mul_le_mul_of_nonneg_right (ha_abs x) (abs_nonneg _)
        _ = |diffQuot k h g x| := one_mul _
    have hderiv_cont : Continuous
        (fun y : E => (fderiv ℝ a y) (EuclideanSpace.single k 1)) :=
      (ha.continuous_fderiv (by simp)).clm_apply continuous_const
    have hT2 : MemLp (fun y : E =>
        (fderiv ℝ a y) (EuclideanSpace.single k 1) *
          diffQuot k h u y) 2 (volume : Measure E) := by
      refine MemLp.mono (h_dq_u_l2.const_mul (2 * N))
        (hderiv_cont.aestronglyMeasurable.mul h_dq_u_l2.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (mul_nonneg (by norm_num) hN)]
      exact mul_le_mul_of_nonneg_right (hda x) (abs_nonneg _)
    dsimp only [G]
    exact hT1.add hT2
  let Ω'' : Set E := cthickening (|h| + 1) (tsupport a)
  have hΩ_meas : MeasurableSet Ω'' := isClosed_cthickening.measurableSet
  have hΩ_compact : IsCompact (closure Ω'') := by
    simpa only [Ω'', closure_eq_iff_isClosed.mpr isClosed_cthickening] using
      hac.cthickening
  have h_outer :
      ∫ x in Ω'', (diffQuot k (-h) F x)^2 ≤
        ∫ x, (G x)^2 := by
    have h_energy := integral_sq_diffQuot_le_integral_sq_weakPartial_meas
      (d := d) hF_l2 hG_l2 k hF_wp MeasurableSet.univ hΩ_meas hΩ_compact
      (abs_pos.mpr (neg_ne_zero.mpr hh)) (fun _ _ => trivial)
      (neg_ne_zero.mpr hh) (le_refl |-h|)
    simpa only [Measure.restrict_univ] using h_energy
  have h_test_int : (∫ x, (diffQuot k (-h) F x)^2) =
      ∫ x in Ω'', (diffQuot k (-h) F x)^2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hzero : diffQuot k (-h) F x = 0 := by
        dsimp only [F]
        exact diffQuot_mul_zero_off_cthickening k h x hx
      simp [hzero])).symm
  rw [h_test_int]
  refine h_outer.trans ?_
  have hpoint : ∀ x : E, (G x)^2 ≤
      8 * N^2 *
        (Set.indicator (tsupport a) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2 +
      2 * a x * (diffQuot k h g x)^2 := by
    intro x
    dsimp only [G]
    exact pointwise_sq_bound N k h ha0 ha1 hda x
  have h_t1_int : Integrable (fun x : E =>
      8 * N^2 * (Set.indicator (tsupport a) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2) volume := by
    have hbase := (h_dq_u_l2.integrable_sq.indicator
      (isClosed_tsupport a).measurableSet).const_mul (8 * N^2)
    rw [show (fun x : E =>
          8 * N^2 * (Set.indicator (tsupport a) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2) =
        fun x : E => 8 * N^2 *
          (Set.indicator (tsupport a) (fun y : E => (diffQuot k h u y)^2) x) from by
        funext x
        by_cases hx : x ∈ tsupport a
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          ring
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
          ring]
    exact hbase
  have hsqrt_a_cont : Continuous (fun x : E => Real.sqrt (a x)) :=
    Real.continuous_sqrt.comp ha.continuous
  have hsqrt_a_dq_g_l2 : MemLp
      (fun x : E => Real.sqrt (a x) * diffQuot k h g x) 2 (volume : Measure E) := by
    refine MemLp.mono h_dq_g_l2
      (hsqrt_a_cont.aestronglyMeasurable.mul h_dq_g_l2.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs : Real.sqrt (a x) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact ha1 x
    calc
      Real.sqrt (a x) * |diffQuot k h g x| ≤ 1 * |diffQuot k h g x| :=
        mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ = |diffQuot k h g x| := one_mul _
  have h_t2_int : Integrable
      (fun x : E => 2 * a x * (diffQuot k h g x)^2) volume := by
    have hsquare : Integrable
        (fun x : E => (Real.sqrt (a x) * diffQuot k h g x)^2) volume :=
      hsqrt_a_dq_g_l2.integrable_sq
    refine (hsquare.const_mul 2).congr ?_
    filter_upwards with x
    have hsqrt_sq : (Real.sqrt (a x)) ^ 2 = a x := Real.sq_sqrt (ha0 x)
    nlinarith
  refine (integral_mono hG_l2.integrable_sq (h_t1_int.add h_t2_int) hpoint).trans ?_
  change (∫ x : E,
      8 * N^2 * (Set.indicator (tsupport a) (fun _ : E => (1 : ℝ)) x) *
          (diffQuot k h u x)^2 +
        2 * a x * (diffQuot k h g x)^2) ≤ _
  rw [integral_add h_t1_int h_t2_int]
  rw [integral_indicator_sq_mul (a := a) (u := u) k h (8 * N^2)]
  have h_t2_eq : (∫ x, 2 * a x * (diffQuot k h g x)^2) =
      2 * ∫ x, a x * (diffQuot k h g x)^2 := by
    rw [show (fun x : E => 2 * a x * (diffQuot k h g x)^2) =
        fun x : E => 2 * (a x * (diffQuot k h g x)^2) from by
      funext x
      ring]
    rw [integral_const_mul]
  rw [h_t2_eq]

end DifferentialGeometry.Analysis.Sobolev

end
