import DifferentialGeometry.Analysis.Sobolev.Nirenberg.CrossTermBoundsNonSmooth.CrossBoundsNonSmooth
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.Basic
import DifferentialGeometry.Analysis.Integration.L2
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.Operator

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBounds
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma nirenbergTestFunction_tsupport_subset_of_thickening_nonsmooth_fterm
    {u : E → ℝ}
    {η : E → ℝ}
    {Ω' : Set E}
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) {h : ℝ} (hh_le : |h| ≤ R₀) :
    tsupport
      (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
        k h η u) ⊆ Ω' :=
  (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.tsupport_nirenbergTestFunction_subset
    (d := d) η u k h).trans (hh_support_in_Ω' hh_le)

omit [NeZero d] in
private lemma memLp_v_test_nonsmooth_fterm
    {u : E → ℝ} (hu_l2 : MemLp u 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (k : Fin d) (h : ℝ) :
    MemLp
      (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
        k h η u) 2 (volume : Measure E) := by
  exact DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.memLp_nirenbergTestFunction
    hη.continuous hη_support hu_l2 k h

omit [NeZero d] in
theorem forcing_term_bound_nonsmooth_quantitative
    {Ω : Set E}
    {f : E → ℝ} (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {u : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    {N : ℝ}
    {Ω' : Set E} (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_l2_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2
          ∂(volume : Measure E))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      |∫ x in Ω, f x *
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x| ≤
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
          ∂(volume : Measure E) +
        (max (4 * ε * N ^ 2) (1 / (2 * ε))) * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x) ^ 2
            ∂(volume : Measure E) +
          ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E)) := by
  classical
  set C : ℝ := max (4 * ε * N ^ 2) (1 / (2 * ε)) with hC_def
  have hC_nn : 0 ≤ C := by
    rw [hC_def]
    refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε.le
  intro h hh hh_le
  have h_thick_in_Ω' : Metric.cthickening |h| (tsupport η) ⊆ Ω' := hh_support_in_Ω' hh_le
  set v_test : E → ℝ :=
    DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
      k h η u with hv_test_def
  have h_v_test_support : tsupport v_test ⊆ Ω' :=
    nirenbergTestFunction_tsupport_subset_of_thickening_nonsmooth_fterm (d := d) hh_support_in_Ω' k hh_le
  have h_v_test_memLp : MemLp v_test 2 (volume : Measure E) :=
    memLp_v_test_nonsmooth_fterm (d := d) hu_l2 hη hη_support k h
  have h_v_test_zero_outside : ∀ x ∉ Ω, v_test x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport
      (fun hy => hx (hΩ'_closure (subset_closure (h_v_test_support hy))))
  have h_v_test_zero_outside_Ω' : ∀ x ∉ Ω', v_test x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hy => hx (h_v_test_support hy))
  have h_int_E : ∫ x in Ω, f x * v_test x ∂(volume : Measure E) =
      ∫ x in Ω', f x * v_test x ∂(volume : Measure E) := by
    have h_eq_zero_Ω : ∀ x, x ∉ Ω → f x * v_test x = 0 := by
      intro x hx; rw [h_v_test_zero_outside x hx]; ring
    have h_eq_zero_Ω' : ∀ x, x ∉ Ω' → f x * v_test x = 0 := by
      intro x hx; rw [h_v_test_zero_outside_Ω' x hx]; ring
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero_Ω,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero_Ω']
  rw [h_int_E]
  have h_f_lp : MemLp f 2 ((volume : Measure E).restrict Ω') :=
    hf_l2_local hΩ'_compact
  have h_v_test_lp : MemLp v_test 2 ((volume : Measure E).restrict Ω') :=
    h_v_test_memLp.mono_measure Measure.restrict_le_self
  have h_young :=
    DifferentialGeometry.Analysis.Integration.abs_integral_mul_le_of_memLp_two
      ((volume : Measure E).restrict Ω') h_f_lp h_v_test_lp hε
  refine h_young.trans ?_
  have h_v_test_sq_Ω'_le_E :
      ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) ≤
      ∫ x, (v_test x) ^ 2 ∂(volume : Measure E) := by
    have h_v_test_sq_eq : ∫ x, (v_test x) ^ 2 ∂(volume : Measure E) =
        ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) := by
      have h_eq_zero : ∀ x, x ∉ Ω' → (v_test x) ^ 2 = 0 := by
        intro x hx
        rw [h_v_test_zero_outside_Ω' x hx]; ring
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero).symm
    rw [h_v_test_sq_eq]
  have h_v_test_bound := h_v_test_l2_bound hh hh_le
  have h_v_sq_le_8N_2I :
      ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η, (diffQuot k h u x) ^ 2 ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, (diffQuot k h (g i) x) ^ 2
          ∂(volume : Measure E) :=
    h_v_test_sq_Ω'_le_E.trans h_v_test_bound
  have h_diff_bound :
      ∫ x in tsupport η, (diffQuot k h u x) ^ 2 ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
          ∂(volume : Measure E) :=
    h_FK_diffQuot_u_bound hh hh_le
  have h_gradL2_nn : 0 ≤ ∫ x in Ω',
        ∑ i : Fin d, ((g i) x) ^ 2
          ∂(volume : Measure E) :=
    integral_nonneg (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have h_fL2_nn : 0 ≤ ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E) :=
    integral_nonneg (fun x => sq_nonneg _)
  have h_v_full_bound :
      (ε/2) * ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) ≤
      4 * ε * N ^ 2 *
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
          ∂(volume : Measure E) +
      ε * ∫ x, (η x) ^ 2 *
          ∑ i : Fin d, (diffQuot k h (g i) x) ^ 2
        ∂(volume : Measure E) := by
    have h_step_a := mul_le_mul_of_nonneg_left h_v_sq_le_8N_2I (by linarith : 0 ≤ ε/2)
    have h_step_b : (ε/2) * (8 * N ^ 2 *
            ∫ x in tsupport η, (diffQuot k h u x) ^ 2 ∂(volume : Measure E) +
          2 * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, (diffQuot k h (g i) x) ^ 2
            ∂(volume : Measure E)) ≤
        4 * ε * N ^ 2 *
            ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, (diffQuot k h (g i) x) ^ 2
            ∂(volume : Measure E) := by
      have h1 : (ε/2) * (8 * N ^ 2 *
            ∫ x in tsupport η, (diffQuot k h u x) ^ 2 ∂(volume : Measure E)) =
          4 * ε * N ^ 2 *
            ∫ x in tsupport η, (diffQuot k h u x) ^ 2 ∂(volume : Measure E) := by ring
      have h2 : (ε/2) * (2 * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, (diffQuot k h (g i) x) ^ 2
            ∂(volume : Measure E)) =
          ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, (diffQuot k h (g i) x) ^ 2
            ∂(volume : Measure E) := by ring
      have h_diff_pos : 0 ≤ 4 * ε * N ^ 2 := by
        refine mul_nonneg ?_ (sq_nonneg _)
        exact mul_nonneg (by linarith) hε.le
      have h_step_c : 4 * ε * N ^ 2 *
            ∫ x in tsupport η, (diffQuot k h u x) ^ 2 ∂(volume : Measure E) ≤
          4 * ε * N ^ 2 *
            ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) :=
        mul_le_mul_of_nonneg_left h_diff_bound h_diff_pos
      linarith [h1, h2]
    linarith
  have h_C_grad_le : 4 * ε * N ^ 2 ≤ C := le_max_left _ _
  have h_C_fL2_le : 1 / (2 * ε) ≤ C := le_max_right _ _
  have h_combine :
      4 * ε * N ^ 2 *
          ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
            ∂(volume : Measure E) +
      (1 / (2 * ε)) * ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E) ≤
      C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E)) := by
    have h_left_le := mul_le_mul_of_nonneg_right h_C_grad_le h_gradL2_nn
    have h_right_le := mul_le_mul_of_nonneg_right h_C_fL2_le h_fL2_nn
    have h_C_dist : C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E)) =
        C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E)) +
        C * ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E) := by ring
    linarith
  linarith

omit [NeZero d] in
theorem forcing_term_bound_nonsmooth
    {Ω : Set E}
    {f : E → ℝ} (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {u : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    {N : ℝ}
    {Ω' : Set E} (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_l2_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2
          ∂(volume : Measure E))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      |∫ x in Ω, f x *
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x| ≤
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
          ∂(volume : Measure E) +
        C * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x) ^ 2
            ∂(volume : Measure E) +
          ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E)) := by
  classical
  refine ⟨max (4 * ε * N ^ 2) (1 / (2 * ε)), ?_, ?_⟩
  · refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε.le
  · intro h hh hh_le
    exact forcing_term_bound_nonsmooth_quantitative (d := d) hf_l2_local hu_l2
      hη hη_support hΩ'_closure hΩ'_compact hh_support_in_Ω' k h_FK_diffQuot_u_bound
      h_v_test_l2_bound ε hε hh hh_le

end DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth
