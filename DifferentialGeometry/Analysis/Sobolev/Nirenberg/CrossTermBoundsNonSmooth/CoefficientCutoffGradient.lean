import DifferentialGeometry.Analysis.Sobolev.Nirenberg.CrossTermBoundsNonSmooth.CrossBoundsNonSmooth
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality.CrossBoundsPointwiseProductBounds
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality.CrossBoundsSummandContinuityIntegrability
import DifferentialGeometry.Analysis.Integration.WeightedL2

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBounds
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem diffQuot_coeff_cutoff_gradient_pointwise_bound_nonsmooth
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    (u : E → ℝ) (g : Fin d → E → ℝ)
    {η : E → ℝ} (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    (i j k : Fin d)
    {Ω' : Set E} {M : ℝ} (hM_nn : 0 ≤ M)
    (h_M : ∀ i j : Fin d, ∀ x ∈ closure Ω',
      |(fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single k 1)| ≤ M)
    {h : ℝ}
    (hh_support_in_Ω' : Metric.cthickening |h| (tsupport η) ⊆ Ω') (x : E) :
    |2 * diffQuot k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        diffQuot k h u x| ≤
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2 +
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2 := by
  classical
  let w : E → ℝ := Set.indicator (tsupport η) (fun _ : E => (1 : ℝ))
  let A : E → ℝ := fun y => w y *
    (diffQuot k h (fun z => B.a z i j) y *
      ((fderiv ℝ η y) (EuclideanSpace.single j 1)))
  let P : E → ℝ := fun y => η y * (g i) y
  let Q : E → ℝ := diffQuot k h u
  have hw : ∀ y, 0 ≤ w y := by
    intro y
    dsimp only [w]
    by_cases hy : y ∈ tsupport η
    · rw [Set.indicator_of_mem hy]; norm_num
    · rw [Set.indicator_of_notMem hy]
  have hN_nn : 0 ≤ N := le_trans (norm_nonneg _) (h_fderiv_eta x)
  have hMN_nn : 0 ≤ M * N := mul_nonneg hM_nn hN_nn
  have hη_sq_le_indicator : ∀ y, (η y) ^ 2 ≤
      Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) y := by
    intro y
    by_cases hy : y ∈ tsupport η
    · rw [Set.indicator_of_mem hy]
      have hy_range : η y ∈ Set.Icc (0 : ℝ) 1 := hη_range ⟨y, rfl⟩
      nlinarith [hy_range.1, hy_range.2, sq_nonneg (η y - 1)]
    · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]
      norm_num
  have hη_sq_indicator_eq : ∀ y,
      Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) y * (η y) ^ 2 = (η y) ^ 2 := by
    intro y
    by_cases hy : y ∈ tsupport η
    · rw [Set.indicator_of_mem hy, one_mul]
    · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]
      ring
  have hA : ∀ y, |A y| ≤ M * N := by
    intro y
    by_cases hy : y ∈ tsupport η
    · have h_dq : |diffQuot k h (fun z => B.a z i j) y| ≤ M :=
        abs_diffQuot_a_le_of_bound_on_set (d := d)
          (B.contDiff_a i j |>.of_le (by norm_cast)) k h
          (h_M i j) ((singleton_cthick_subset (d := d) η hh_support_in_Ω' (le_refl _) hy).trans
            subset_closure)
      have hDη : |(fderiv ℝ η y) (EuclideanSpace.single j 1)| ≤ N := by
        have hsing_norm : ‖(EuclideanSpace.single j (1 : ℝ) : E)‖ = 1 := by simp
        have h_apply : ‖(fderiv ℝ η y) (EuclideanSpace.single j 1)‖ ≤
            ‖fderiv ℝ η y‖ * ‖(EuclideanSpace.single j (1 : ℝ) : E)‖ :=
          (fderiv ℝ η y).le_opNorm _
        rw [hsing_norm, mul_one] at h_apply
        have h2 := h_apply.trans (h_fderiv_eta y)
        rwa [Real.norm_eq_abs] at h2
      dsimp only [A]
      rw [show w y = 1 by
        dsimp only [w]
        rw [Set.indicator_of_mem hy]]
      rw [one_mul, abs_mul]
      exact mul_le_mul h_dq hDη (abs_nonneg _) hM_nn
    · dsimp only [A]
      rw [show w y = 0 by
        dsimp only [w]
        rw [Set.indicator_of_notMem hy]]
      rw [zero_mul, abs_zero]
      exact hMN_nn
  have hLHS_eq :
      |2 * diffQuot k h (fun y => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) * diffQuot k h u x| =
        |2 * A x * w x * P x * Q x| := by
    by_cases hx : x ∈ tsupport η
    · have hw1 : w x = 1 := by
        dsimp only [w]
        rw [Set.indicator_of_mem hx]
      have hind1 : Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x = 1 :=
        Set.indicator_of_mem hx _
      dsimp only [A, P, Q]
      rw [hw1]
      ring_nf
    · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hw0 : w x = 0 := by
        dsimp only [w]
        rw [Set.indicator_of_notMem hx]
      dsimp only [A, P, Q]
      rw [hw0, hη0]
      simp
  by_cases hMN : M * N = 0
  · have hA_zero : ∀ y, A y = 0 := by
      intro y
      have hy := hA y
      rw [hMN] at hy
      exact abs_eq_zero.mp (le_antisymm hy (abs_nonneg _))
    have hmain_zero : |2 * A x * w x * P x * Q x| = 0 := by
      rw [hA_zero x]
      simp
    have hLHS_zero : |2 * diffQuot k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) * diffQuot k h u x| = 0 := hLHS_eq.trans hmain_zero
    rw [hLHS_zero]
    have hRHS_zero : M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) * ((g i) x) ^ 2 +
        M * N * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          (diffQuot k h u x) ^ 2 = 0 := by
      rw [hMN]
      ring
    rw [hRHS_zero]
  · have hMN_pos : 0 < M * N := lt_of_le_of_ne hMN_nn (Ne.symm hMN)
    have hmain := DifferentialGeometry.Analysis.Integration.abs_mul_weight_sq_le
      (A := A) (w := w) (P := P) (Q := Q) hMN_nn hMN_pos hw hA x
    have hRHS_le : M * N * w x * (P x) ^ 2 +
        (M * N) ^ 2 / (M * N) * w x * (Q x) ^ 2 ≤
        M * N * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) * ((g i) x) ^ 2 +
          M * N * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x) ^ 2 := by
      have hη_sq_mul : (η x) ^ 2 * ((g i) x) ^ 2 ≤
          (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) * ((g i) x) ^ 2 :=
        mul_le_mul_of_nonneg_right (hη_sq_le_indicator x) (sq_nonneg _)
      have hfirst : M * N * w x * (P x) ^ 2 ≤
          M * N * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) * ((g i) x) ^ 2 := by
        dsimp only [P]
        rw [show w x = Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x from rfl]
        calc
          M * N * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (η x * (g i) x) ^ 2 =
            M * N * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((η x) ^ 2 * ((g i) x) ^ 2) := by ring
          _ = M * N * ((η x) ^ 2 * ((g i) x) ^ 2) := by
            calc
              M * N * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
                  ((η x) ^ 2 * ((g i) x) ^ 2) =
                M * N * ((Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
                  (η x) ^ 2) * ((g i) x) ^ 2 := by ring
              _ = M * N * ((η x) ^ 2 * ((g i) x) ^ 2) := by
                rw [hη_sq_indicator_eq x]
                ring
          _ ≤ M * N * ((Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x) ^ 2) := mul_le_mul_of_nonneg_left hη_sq_mul hMN_nn
          _ = M * N * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x) ^ 2 := by ring
      have hsecond : (M * N) ^ 2 / (M * N) * w x * (Q x) ^ 2 =
          M * N * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x) ^ 2 := by
        have hcoef : (M * N) ^ 2 / (M * N) = M * N := by
          field_simp [hMN]
        rw [show w x = Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x from rfl, hcoef]
      linarith [hfirst]
    exact (hLHS_eq.trans_le hmain).trans hRHS_le

private lemma diffQuot_a_continuous
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    (i j k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    Continuous (fun x : E =>
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => B.a y i j) x) :=
  continuous_diffQuot_smooth (d := d) (B.contDiff_a i j) k hh

private lemma integrable_cross_3_summand_nonsmooth
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u : E → ℝ} (hu_l2 : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (i j k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    Integrable (fun x : E =>
      2 * diffQuot k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        diffQuot k h u x) volume := by
  classical
  have h_dq_a : Continuous (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
      (fun y : E => B.a y i j)) :=
    diffQuot_a_continuous (d := d) B i j k hh
  have hη_C1 : ContDiff ℝ 1 η := hη.of_le (by norm_cast)
  have h_partial_η : Continuous
      (fun x : E => (fderiv ℝ η x) (EuclideanSpace.single j 1)) :=
    ((hη_C1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  set f₃ : E → ℝ := fun x =>
    2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
      (fun y : E => B.a y i j) x * (η x) *
      ((fderiv ℝ η x) (EuclideanSpace.single j 1)) with hf₃_def
  have hf₃_cont : Continuous f₃ :=
    ((continuous_const.mul h_dq_a).mul hη.continuous).mul h_partial_η
  have hf₃_support : HasCompactSupport f₃ := by
    have h_step1 : HasCompactSupport (fun x : E =>
        2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => B.a y i j) x * (η x)) := by
      exact hη_support.mul_left
    exact h_step1.mul_right
  obtain ⟨M, hM_nn, hM⟩ :=
    exists_bound_of_continuous_compactSupport hf₃_cont hf₃_support
  have h_dq_u_l2 : MemLp (diffQuot k h u) 2 (volume : Measure E) :=
    memLp_diffQuot_two k h hu_l2
  have hf₃_gi_l2 : MemLp (fun x => f₃ x * (g i) x) 2
      (volume : Measure E) :=
    memLp_bounded_mul hf₃_cont.aestronglyMeasurable hM (hg_l2 i)
  have h_target_eq :
      (fun x : E =>
        2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) =
      (fun x => f₃ x * (g i) x) *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u) := by
    funext x
    change 2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x =
      (f₃ x * (g i) x) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
    simp only [hf₃_def]
  rw [h_target_eq]
  exact MemLp.integrable_mul (p := 2) (q := 2) hf₃_gi_l2 h_dq_u_l2

omit [NeZero d] in
private lemma integrable_const_indicator_g_sq
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    (η : E → ℝ)
    (i : Fin d) (c : ℝ) :
    Integrable (fun x : E => c *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2)
      (volume : Measure E) := by
  classical
  have h_tsupp_meas : MeasurableSet (tsupport η) :=
    isClosed_tsupport η |>.measurableSet
  have h_g_sq_int : Integrable (fun x : E => ((g i) x)^2)
      (volume : Measure E) := by
    have h_g_norm_sq_int : Integrable
        (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) (volume : Measure E) := by
      have hh := (hg_l2 i).integrable_norm_rpow
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      have h_pow_eq : (2 : ℝ≥0∞).toReal = 2 := by
        show ENNReal.toReal 2 = 2; rfl
      rw [h_pow_eq] at hh
      have heq : (fun x : E => ‖(g i) x‖ ^ (2 : ℝ)) =
          (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
        funext x
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast,
          Real.rpow_natCast]
      rw [heq] at hh
      exact hh
    have heq2 : (fun x : E => ((g i) x)^2) =
        (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
      funext x
      rw [Real.norm_eq_abs, sq_abs]
    rw [heq2]
    exact h_g_norm_sq_int
  have h_aesm : AEStronglyMeasurable
      (fun x : E => c *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2) (volume : Measure E) := by
    have h_ind_aesm :
        AEStronglyMeasurable (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)))
          (volume : Measure E) := by
      refine (aestronglyMeasurable_indicator_iff h_tsupp_meas).mpr ?_
      exact aestronglyMeasurable_const
    have h_g_aesm : AEStronglyMeasurable (g i) (volume : Measure E) :=
      (hg_l2 i).aestronglyMeasurable
    have h_g_sq_aesm : AEStronglyMeasurable
        (fun x : E => ((g i) x)^2) (volume : Measure E) :=
      h_g_aesm.pow 2
    exact ((aestronglyMeasurable_const.mul h_ind_aesm).mul h_g_sq_aesm)
  refine (h_g_sq_int.const_mul |c|).mono' h_aesm ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ tsupport η
  · rw [Set.indicator_of_mem hx, mul_one]
    have h_g_sq_nn : 0 ≤ ((g i) x)^2 := sq_nonneg _
    rw [abs_mul, abs_of_nonneg h_g_sq_nn]
  · rw [Set.indicator_of_notMem hx, mul_zero, zero_mul]
    rw [abs_zero]
    have h_g_sq_nn : 0 ≤ ((g i) x)^2 := sq_nonneg _
    refine mul_nonneg (abs_nonneg _) h_g_sq_nn

omit [NeZero d] in
private lemma integral_const_indicator_g_sq_eq
    {g : Fin d → E → ℝ} (η : E → ℝ) (i : Fin d) (c : ℝ) :
    ∫ x, c * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2 ∂(volume : Measure E) =
      c * ∫ x in tsupport η, ((g i) x)^2 ∂(volume : Measure E) := by
  have h_eq : (fun x : E => c *
      (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
      ((g i) x)^2) =
      (fun x : E => c * ((Set.indicator (tsupport η)
        (fun _ : E => (1 : ℝ)) x) * ((g i) x)^2)) := by
    funext x; ring
  rw [h_eq, integral_const_mul]
  congr 1
  rw [show (fun x : E => (Set.indicator (tsupport η)
        (fun _ : E => (1 : ℝ)) x) * ((g i) x)^2) =
      (fun x : E => Set.indicator (tsupport η)
        (fun y : E => ((g i) y)^2) x) from by
    funext x
    by_cases hx : x ∈ tsupport η
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring]
  rw [MeasureTheory.integral_indicator (isClosed_tsupport η).measurableSet]

theorem diffQuot_coeff_cutoff_gradient_bound_nonsmooth_quantitative
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E}
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η, (diffQuot k h u x)^2 ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E)) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      |- ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : E => B.a y i j)) x *
            (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((g i) x) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
          ∂(volume : Measure E)| ≤
        (2 * (Classical.choose
              (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
                (d := d) B k hΩ'_compact))
            * N * (Fintype.card (Fin d) : ℝ)^2) * ∫ x in Ω',
            ∑ i : Fin d, ((g i) x) ^ 2
          ∂(volume : Measure E) := by
  classical
  set M : ℝ := Classical.choose
    (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact (d := d) B k hΩ'_compact)
    with hM_eq
  have hM_nn : 0 ≤ M :=
    (Classical.choose_spec
      (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
        (d := d) B k hΩ'_compact)).1
  have h_M : ∀ i j : Fin d, ∀ x ∈ closure Ω',
      |(fderiv ℝ (fun x : E => B.a x i j) x) (EuclideanSpace.single k 1)| ≤ M :=
    (Classical.choose_spec
      (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
        (d := d) B k hΩ'_compact)).2
  set d_real : ℝ := (Fintype.card (Fin d) : ℝ) with hd_real
  have hd_pos : 0 < d_real := by
    rw [hd_real]; exact_mod_cast Fintype.card_pos
  have hd_ge_one : 1 ≤ d_real := by
    rw [hd_real]; exact_mod_cast Fintype.card_pos
  have hd_nn : 0 ≤ d_real := hd_pos.le
  set C : ℝ := 2 * M * N * d_real^2 with hC_def
  have hC_nn : 0 ≤ C := by
    rw [hC_def]
    refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg ?_ hN
    exact mul_nonneg (by linarith) hM_nn
  intro h hh hh_le
  have h_thick_in_Ω' : Metric.cthickening |h| (tsupport η) ⊆ Ω' := hh_support_in_Ω' hh_le
  have h_each_pointwise := fun (i j : Fin d) (x : E) =>
    diffQuot_coeff_cutoff_gradient_pointwise_bound_nonsmooth (d := d) B u g hη_range h_fderiv_eta i
      j k hM_nn h_M
      h_thick_in_Ω' x
  set S : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
        diffQuot k h (fun y : E => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        diffQuot k h u x
      ∂(volume : Measure E) with hS_def
  rw [abs_neg]
  have h_abs_sum : |S| ≤
      ∑ i : Fin d, ∑ j : Fin d, |∫ x, 2 *
          diffQuot k h (fun y : E => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) *
          diffQuot k h u x ∂(volume : Measure E)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
  refine h_abs_sum.trans ?_
  have h_integrand_int : ∀ i j : Fin d, Integrable (fun x : E =>
      2 * diffQuot k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        diffQuot k h u x) volume :=
    fun i j => integrable_cross_3_summand_nonsmooth (d := d) B hu_l2 hg_l2 hη hη_support
      i j k hh
  have h_pt_bound1_int : ∀ i : Fin d, Integrable (fun x : E =>
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2) volume :=
    fun i => integrable_const_indicator_g_sq (d := d) hg_l2 η i (M * N)
  have h_pt_bound2_int : Integrable (fun x : E =>
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2) volume :=
    integrable_const_indicator_diffQuot_u_sq (d := d) hu_l2 hη_support k h (M * N)
  have h_pt_bound_int : ∀ i j : Fin d, Integrable (fun x : E =>
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2 +
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2) volume :=
    fun i j => (h_pt_bound1_int i).add h_pt_bound2_int
  have h_per_pair_bound : ∀ i j : Fin d,
      |∫ x, 2 * diffQuot k h (fun y => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) *
          diffQuot k h u x ∂(volume : Measure E)| ≤
      ∫ x, (M * N *
          (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          ((g i) x)^2 +
        M * N *
          (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          (diffQuot k h u x)^2) ∂(volume : Measure E) := by
    intro i j
    have h_tri := abs_integral_le_integral_abs (μ := (volume : Measure E))
      (f := fun x : E => 2 * diffQuot k h (fun y => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) *
          diffQuot k h u x)
    refine h_tri.trans ?_
    refine integral_mono_ae ((h_integrand_int i j).abs) (h_pt_bound_int i j) ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    exact h_each_pointwise i j x
  have h_outer_sum :
      ∑ i : Fin d, ∑ j : Fin d, |∫ x, 2 *
          diffQuot k h (fun y => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) *
          diffQuot k h u x ∂(volume : Measure E)| ≤
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ x, (M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 +
          M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2) ∂(volume : Measure E) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h_per_pair_bound i j))
  refine h_outer_sum.trans ?_
  have h_total_bound :
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ x, (M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 +
          M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2) ∂(volume : Measure E) ≤
      C * ∫ x in Ω',
          ∑ i : Fin d, ((g i) x) ^ 2
        ∂(volume : Measure E) := by
    have h_split_integral : ∀ i j : Fin d,
        ∫ x, (M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 +
          M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2) ∂(volume : Measure E) =
        ∫ x, M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 ∂(volume : Measure E) +
        ∫ x, M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2 ∂(volume : Measure E) := by
      intro i j
      rw [integral_add (h_pt_bound1_int i) h_pt_bound2_int]
    have h_A_factor : ∀ i : Fin d,
        ∫ x, M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 ∂(volume : Measure E) =
        M * N * ∫ x in tsupport η,
          ((g i) x)^2 ∂(volume : Measure E) := by
      intro i
      exact integral_const_indicator_g_sq_eq (d := d) η i (M * N)
    have h_B_factor :
        ∫ x, M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2 ∂(volume : Measure E) =
        M * N * ∫ x in tsupport η,
          (diffQuot k h u x)^2 ∂(volume : Measure E) :=
      integral_const_indicator_eq (d := d) k h η (M * N) (u := u)
    rw [show (∑ i : Fin d, ∑ j : Fin d, ∫ x, (M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 +
          M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2) ∂(volume : Measure E)) =
        ∑ i : Fin d, ∑ j : Fin d,
          (∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E) +
          ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E)) from
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h_split_integral i j))]
    rw [show (∑ i : Fin d, ∑ j : Fin d,
          (∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E) +
          ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E))) =
        ∑ i : Fin d, (∑ j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E)) +
        ∑ i : Fin d, (∑ j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E)) from by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.sum_add_distrib]]
    have h_step1 : (∑ i : Fin d, (∑ _j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E))) =
        d_real * ∑ i : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E) := by
      rw [show (∑ i : Fin d, (∑ _j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E))) =
          ∑ i : Fin d, d_real * ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E) from
            Finset.sum_congr rfl (fun i _ => by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])]
      rw [← Finset.mul_sum]
    have h_step2 : (∑ _i : Fin d, (∑ _j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E))) =
        d_real^2 * ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E) := by
      have h_inner : ∀ _i : Fin d, (∑ _j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E)) =
            d_real * ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E) := by
        intro _i
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [show (∑ _i : Fin d, (∑ _j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E))) =
          ∑ _i : Fin d, d_real * ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E) from
            Finset.sum_congr rfl (fun i _ => h_inner i)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, ← hd_real]
      ring
    rw [h_step1, h_step2]
    rw [show (∑ i : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E)) =
        ∑ i : Fin d, M * N * ∫ x in tsupport η,
          ((g i) x)^2 ∂(volume : Measure E) from
        Finset.sum_congr rfl (fun i _ => h_A_factor i)]
    rw [h_B_factor]
    have h_MN_nn : 0 ≤ M * N := mul_nonneg hM_nn hN
    have h_d_le_d_sq : d_real ≤ d_real^2 := by nlinarith
    have h_J_nn : 0 ≤ ∫ x in Ω',
        ∑ i : Fin d, ((g i) x)^2
          ∂(volume : Measure E) :=
      integral_nonneg (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))
    have h_g_sq_int : ∀ i : Fin d, Integrable (fun x : E => ((g i) x)^2)
        (volume : Measure E) := by
      intro i
      have h_g_norm_sq_int : Integrable
          (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) (volume : Measure E) := by
        have hh' := (hg_l2 i).integrable_norm_rpow
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        have h_pow_eq : (2 : ℝ≥0∞).toReal = 2 := by
          show ENNReal.toReal 2 = 2; rfl
        rw [h_pow_eq] at hh'
        have heq : (fun x : E => ‖(g i) x‖ ^ (2 : ℝ)) =
            (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
          funext x
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast,
            Real.rpow_natCast]
        rw [heq] at hh'
        exact hh'
      have heq2 : (fun x : E => ((g i) x)^2) =
          (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
        funext x
        rw [Real.norm_eq_abs, sq_abs]
      rw [heq2]
      exact h_g_norm_sq_int
    have h_int_Ω' : ∀ i : Fin d, IntegrableOn
        (fun x : E => ((g i) x)^2) Ω' (volume : Measure E) :=
      fun i => (h_g_sq_int i).integrableOn
    have h_tsupp_subset_Ω' : tsupport η ⊆ Ω' :=
      fun x hx => h_thick_in_Ω' (self_subset_cthickening _ hx)
    have h_part_bound : ∀ i : Fin d,
        ∫ x in tsupport η, ((g i) x)^2 ∂(volume : Measure E) ≤
        ∫ x in Ω', ((g i) x)^2 ∂(volume : Measure E) := by
      intro i
      refine setIntegral_mono_set (h_int_Ω' i) ?_ ?_
      · exact Filter.Eventually.of_forall (fun x => sq_nonneg _)
      · exact Filter.Eventually.of_forall h_tsupp_subset_Ω'
    have h_sum_part_bound :
        ∑ i : Fin d, ∫ x in tsupport η,
          ((g i) x)^2 ∂(volume : Measure E) ≤
        ∫ x in Ω',
          ∑ i : Fin d, ((g i) x)^2 ∂(volume : Measure E) := by
      have h_sum_eq :
          ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E) =
          ∑ i : Fin d, ∫ x in Ω',
              ((g i) x)^2 ∂(volume : Measure E) := by
        exact integral_finsetSum (Finset.univ : Finset (Fin d))
          (fun i _ => h_int_Ω' i)
      rw [h_sum_eq]
      exact Finset.sum_le_sum (fun i _ => h_part_bound i)
    have h_diff_bound :
        ∫ x in tsupport η, (diffQuot k h u x)^2 ∂(volume : Measure E) ≤
        ∫ x in Ω',
          ∑ i : Fin d, ((g i) x)^2 ∂(volume : Measure E) :=
      h_FK_diffQuot_u_bound hh hh_le
    have h_term1 :
        d_real * ∑ i : Fin d, M * N *
            ∫ x in tsupport η,
              ((g i) x)^2 ∂(volume : Measure E) ≤
        d_real^2 * (M * N * ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) := by
      rw [show (d_real * ∑ i : Fin d, M * N *
            ∫ x in tsupport η,
              ((g i) x)^2 ∂(volume : Measure E)) =
          (d_real * (M * N)) * (∑ i : Fin d, ∫ x in tsupport η,
              ((g i) x)^2 ∂(volume : Measure E)) from by
        rw [← Finset.mul_sum]; ring]
      have h_step_a : (d_real * (M * N)) * (∑ i : Fin d, ∫ x in tsupport η,
              ((g i) x)^2 ∂(volume : Measure E)) ≤
          (d_real * (M * N)) * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) := by
        refine mul_le_mul_of_nonneg_left h_sum_part_bound ?_
        exact mul_nonneg hd_nn h_MN_nn
      refine h_step_a.trans ?_
      rw [show d_real^2 * (M * N * ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) =
          (d_real^2 * (M * N)) * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) from by ring]
      refine mul_le_mul_of_nonneg_right ?_ h_J_nn
      exact mul_le_mul_of_nonneg_right h_d_le_d_sq h_MN_nn
    have h_term2 :
        d_real^2 * (M * N * ∫ x in tsupport η, (diffQuot k h u x)^2 ∂(volume : Measure E)) ≤
        d_real^2 * (M * N * ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left h_diff_bound h_MN_nn
    have h_sum_le : d_real * ∑ i : Fin d, M * N *
            ∫ x in tsupport η,
              ((g i) x)^2 ∂(volume : Measure E) +
        d_real^2 * (M * N * ∫ x in tsupport η, (diffQuot k h u x)^2 ∂(volume : Measure E)) ≤
        2 * (d_real^2 * (M * N * ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E))) := by linarith
    refine h_sum_le.trans ?_
    have h_C_eq : C = 2 * d_real^2 * M * N := by
      rw [hC_def]; ring
    rw [show 2 * (d_real^2 * (M * N * ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E))) =
        (2 * d_real^2 * M * N) *
          ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E) from by ring]
    rw [← h_C_eq]
  exact h_total_bound

theorem diffQuot_coeff_cutoff_gradient_bound_nonsmooth
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E}
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η, (diffQuot k h u x)^2 ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      |- ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : E => B.a y i j)) x *
            (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((g i) x) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
          ∂(volume : Measure E)| ≤
        C * ∫ x in Ω',
            ∑ i : Fin d, ((g i) x) ^ 2
          ∂(volume : Measure E) := by
  classical
  refine ⟨2 * (Classical.choose
        (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
          (d := d) B k hΩ'_compact))
      * N * (Fintype.card (Fin d) : ℝ)^2, ?_, ?_⟩
  · have hM_nn : 0 ≤ Classical.choose
        (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
          (d := d) B k hΩ'_compact) :=
      (Classical.choose_spec
        (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
          (d := d) B k hΩ'_compact)).1
    refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg ?_ hN
    exact mul_nonneg (by linarith) hM_nn
  · intro h hh hh_le
    exact diffQuot_coeff_cutoff_gradient_bound_nonsmooth_quantitative (d := d) B hu_l2 hg_l2
      hη hη_support hη_range hN h_fderiv_eta hΩ'_compact hh_support_in_Ω' k
      h_FK_diffQuot_u_bound hh hh_le

end DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth
