module

public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.CrossTermBoundsNonSmooth.CoefficientCutoffGradient
public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.CrossTermBoundsNonSmooth.CrossBoundsNonSmooth
public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.Operator

@[expose] public section

section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality

theorem abs_integral_mul_le_of_memLp_two {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {F v : α → ℝ} (hF : MemLp F 2 μ)
    (hv : MemLp v 2 μ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    |∫ x, F x * v x ∂μ| ≤
      (epsilon / 2) * ∫ x, (v x) ^ 2 ∂μ + (1 / (2 * epsilon)) * ∫ x, (F x) ^ 2 ∂μ := by
  have hHolder : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := by
    constructor
    rw [show (1 : ℝ≥0∞)⁻¹ = 1 from inv_one]
    rw [ENNReal.inv_two_add_inv_two]
  have hFv : Integrable (fun x => F x * v x) μ := by
    have := hHolder
    exact MemLp.integrable_mul hF hv
  have hFsq : Integrable (fun x => (F x) ^ 2) μ := hF.integrable_sq
  have hvsq : Integrable (fun x => (v x) ^ 2) μ := hv.integrable_sq
  have hRHS : Integrable
      (fun x => (epsilon / 2) * (v x) ^ 2 + (1 / (2 * epsilon)) * (F x) ^ 2) μ :=
    (hvsq.const_mul (epsilon / 2)).add (hFsq.const_mul (1 / (2 * epsilon)))
  have hpt : ∀ x : α,
      |F x * v x| ≤ (epsilon / 2) * (v x) ^ 2 + (1 / (2 * epsilon)) * (F x) ^ 2 := by
    intro x
    have h := two_mul_le_add_mul_sq (a := |v x|) (b := |F x|) hepsilon
    rw [sq_abs, sq_abs] at h
    have h2 : |F x * v x| = |v x| * |F x| := by rw [abs_mul, mul_comm]
    rw [h2]
    have h1 : (1 : ℝ) / (2 * epsilon) = epsilon⁻¹ / 2 := by
      field_simp
    rw [h1]
    nlinarith [h]
  calc |∫ x, F x * v x ∂μ| ≤ ∫ x, |F x * v x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, ((epsilon / 2) * (v x) ^ 2 + (1 / (2 * epsilon)) * (F x) ^ 2) ∂μ :=
        integral_mono_ae hFv.abs hRHS (Filter.Eventually.of_forall hpt)
    _ = (epsilon / 2) * ∫ x, (v x) ^ 2 ∂μ + (1 / (2 * epsilon)) * ∫ x, (F x) ^ 2 ∂μ := by
        rw [integral_add (hvsq.const_mul (epsilon / 2)) (hFsq.const_mul (1 / (2 * epsilon))),
          integral_const_mul, integral_const_mul]

end DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality

end
end

section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality

theorem abs_sum_integral_le_of_pointwise_bound {iota alpha : Type*} [Fintype iota]
    [MeasurableSpace alpha] (mu : Measure alpha) (F : iota → iota → alpha → ℝ)
    (P Q : iota → alpha → ℝ) {a b : ℝ}
    (hF : ∀ i j, Integrable (F i j) mu) (hP : ∀ j, Integrable (P j) mu)
    (hQ : ∀ i, Integrable (Q i) mu)
    (h : ∀ i j x, |F i j x| ≤ a * P j x + b * Q i x) :
    |∑ i, ∑ j, ∫ x, F i j x ∂mu| ≤
      (Fintype.card iota : ℝ) * (a * ∫ x, ∑ j, P j x ∂mu) +
      (Fintype.card iota : ℝ) * (b * ∫ x, ∑ i, Q i x ∂mu) := by
  classical
  let C : ℝ := (Fintype.card iota : ℝ)
  have hP_int (j : iota) : Integrable (fun x => a * P j x) mu :=
    (hP j).const_mul a
  have hQ_int (i : iota) : Integrable (fun x => b * Q i x) mu :=
    (hQ i).const_mul b
  have hPsum_int : Integrable (fun x => ∑ j, P j x) mu :=
    integrable_finsetSum Finset.univ (fun j _ => hP j)
  have hQsum_int : Integrable (fun x => ∑ i, Q i x) mu :=
    integrable_finsetSum Finset.univ (fun i _ => hQ i)
  have hPsum_eq : (∫ x, ∑ j, P j x ∂mu) = ∑ j, ∫ x, P j x ∂mu :=
    integral_finsetSum Finset.univ (fun j _ => hP j)
  have hQsum_eq : (∫ x, ∑ i, Q i x ∂mu) = ∑ i, ∫ x, Q i x ∂mu :=
    integral_finsetSum Finset.univ (fun i _ => hQ i)
  have hpair (i j : iota) :
      |∫ x, F i j x ∂mu| ≤ a * ∫ x, P j x ∂mu + b * ∫ x, Q i x ∂mu := by
    calc
      |∫ x, F i j x ∂mu| ≤ ∫ x, |F i j x| ∂mu := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := mu) (f := F i j)
      _ ≤ ∫ x, (a * P j x + b * Q i x) ∂mu := by
        refine integral_mono_ae ?_ ((hP_int j).add (hQ_int i)) ?_
        · simpa only [Real.norm_eq_abs] using (hF i j).abs
        · exact Filter.Eventually.of_forall (fun x => h i j x)
      _ = a * ∫ x, P j x ∂mu + b * ∫ x, Q i x ∂mu := by
        rw [integral_add (hP_int j) (hQ_int i), integral_const_mul, integral_const_mul]
  have hinner (i : iota) :
      |∑ j, ∫ x, F i j x ∂mu| ≤
        a * ∑ j, ∫ x, P j x ∂mu + C * (b * ∫ x, Q i x ∂mu) := by
    calc
      |∑ j, ∫ x, F i j x ∂mu| ≤ ∑ j, |∫ x, F i j x ∂mu| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (a * ∫ x, P j x ∂mu + b * ∫ x, Q i x ∂mu) :=
        Finset.sum_le_sum (fun j _ => hpair i j)
      _ = a * ∑ j, ∫ x, P j x ∂mu + C * (b * ∫ x, Q i x ∂mu) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const]
        simp only [C, Finset.card_univ, nsmul_eq_mul]
  calc
    |∑ i, ∑ j, ∫ x, F i j x ∂mu| ≤ ∑ i, |∑ j, ∫ x, F i j x ∂mu| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (a * ∑ j, ∫ x, P j x ∂mu + C * (b * ∫ x, Q i x ∂mu)) :=
      Finset.sum_le_sum (fun i _ => hinner i)
    _ = C * (a * ∫ x, ∑ j, P j x ∂mu) + C * (b * ∫ x, ∑ i, Q i x ∂mu) := by
      have hsumQ : (∑ i : iota, b * ∫ x, Q i x ∂mu) =
          b * ∑ i : iota, ∫ x, Q i x ∂mu := by
        rw [← Finset.mul_sum]
      rw [hPsum_eq, hQsum_eq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [show (Finset.univ.card : ℝ) = C by simp [C]]
      rw [← Finset.mul_sum Finset.univ (fun i => b * ∫ x, Q i x ∂mu) C]
      rw [hsumQ]

end DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality

end
end

section

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
lemma memLp_two_nirenbergTestFunction
    {u : E → ℝ} (hu_l2 : MemLp u 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (k : Fin d) (h : ℝ) :
    MemLp (DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
        k h η u) 2 (volume : Measure E) := by
  exact DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.memLp_nirenbergTestFunction
    hη.continuous hη_support hu_l2 k h

omit [NeZero d] in
private lemma aestronglyMeasurable_v_test
    {u : E → ℝ} (hu_l2 : MemLp u 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (k : Fin d) (h : ℝ) :
    AEStronglyMeasurable
      (DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
        k h η u) (volume : Measure E) := by
  exact DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.aestronglyMeasurable_nirenbergTestFunction
    hη.continuous hu_l2.aestronglyMeasurable k h

omit [NeZero d] in
theorem c_term_bound_nonsmooth_quantitative
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    {N : ℝ}
    {Ω' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) (ε : ℝ) (hε : 0 < ε)
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
          k h η u x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
          ∂(volume : Measure E))
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
          ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E)) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      |∫ x in Ω, B.c x * u x *
          DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
            k h η u x ∂(volume : Measure E)| ≤
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
          ∂(volume : Measure E) +
        (max (4 * ε * N ^ 2)
            ((Classical.choose
                (SmoothEllipticBilinearForm.bounded_c_on_compact
                  (d := d) B hΩ'_compact)) ^ 2 / (2 * ε)))
          * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x) ^ 2
            ∂(volume : Measure E) +
          ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E)) := by
  classical
  set Mc : ℝ := Classical.choose
    (SmoothEllipticBilinearForm.bounded_c_on_compact (d := d) B hΩ'_compact)
    with hMc_eq
  have hMc_nn : 0 ≤ Mc :=
    (Classical.choose_spec
      (SmoothEllipticBilinearForm.bounded_c_on_compact (d := d) B hΩ'_compact)).1
  have h_Mc : ∀ x ∈ closure Ω', |B.c x| ≤ Mc :=
    (Classical.choose_spec
      (SmoothEllipticBilinearForm.bounded_c_on_compact (d := d) B hΩ'_compact)).2
  set C : ℝ := max (4 * ε * N ^ 2) (Mc^2 / (2 * ε)) with hC_def
  have hC_nn : 0 ≤ C := by
    rw [hC_def]
    refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε.le
  intro h hh hh_le
  have h_thick_in_Ω' : Metric.cthickening |h| (tsupport η) ⊆ Ω' := hh_support_in_Ω' hh_le
  set v_test : E → ℝ :=
    DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
      k h η u with hv_test_def
  have h_v_test_support : tsupport v_test ⊆ Ω' :=
    (Nirenberg.TestFunction.tsupport_nirenbergTestFunction_subset
      (d := d) η u k h).trans h_thick_in_Ω'
  have h_v_test_in_Ω : tsupport v_test ⊆ Ω := fun x hx =>
    hΩ'_closure (subset_closure (h_v_test_support hx))
  have h_c_cont : Continuous B.c := B.continuous_c
  have h_v_test_aesm : AEStronglyMeasurable v_test (volume : Measure E) :=
    aestronglyMeasurable_v_test (d := d) hu_l2 hη k h
  have h_v_test_l2 : MemLp v_test 2 (volume : Measure E) :=
    memLp_two_nirenbergTestFunction (d := d) hu_l2 hη hη_support k h
  have h_v_test_zero_outside : ∀ x ∉ Ω, v_test x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hy => hx (h_v_test_in_Ω hy))
  have h_v_test_zero_outside_Ω' : ∀ x ∉ Ω', v_test x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hy => hx (h_v_test_support hy))
  have h_uv_l1 : Integrable (fun x : E => u x * v_test x) (volume : Measure E) :=
    MemLp.integrable_mul (p := 2) (q := 2) hu_l2 h_v_test_l2
  have h_pointwise_cuv :
      ∀ x : E, |B.c x * u x * v_test x| ≤ Mc * |u x * v_test x| := by
    intro x
    by_cases hx : x ∈ Ω'
    · have hx_cl : x ∈ closure Ω' := subset_closure hx
      have h_c_le : |B.c x| ≤ Mc := h_Mc x hx_cl
      have h_uv_nn : 0 ≤ |u x * v_test x| := abs_nonneg _
      calc |B.c x * u x * v_test x|
          = |B.c x| * |u x * v_test x| := by
            rw [show B.c x * u x * v_test x = B.c x * (u x * v_test x) from by ring,
              abs_mul]
        _ ≤ Mc * |u x * v_test x| :=
              mul_le_mul_of_nonneg_right h_c_le h_uv_nn
    · have h_v_zero : v_test x = 0 := h_v_test_zero_outside_Ω' x hx
      have h_lhs_zero : B.c x * u x * v_test x = 0 := by rw [h_v_zero]; ring
      rw [h_lhs_zero, abs_zero]
      have h_rhs_nn : 0 ≤ Mc * |u x * v_test x| :=
        mul_nonneg hMc_nn (abs_nonneg _)
      exact h_rhs_nn
  have h_cuv_aesm : AEStronglyMeasurable (fun x : E => B.c x * u x * v_test x)
      (volume : Measure E) := by
    have h1 : AEStronglyMeasurable B.c (volume : Measure E) :=
      h_c_cont.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x : E => B.c x * u x) (volume : Measure E) :=
      h1.mul hu_l2.aestronglyMeasurable
    exact h2.mul h_v_test_aesm
  have h_cuv_int : Integrable (fun x : E => B.c x * u x * v_test x)
      (volume : Measure E) := by
    have h_uv_abs_l1 : Integrable (fun x : E => |u x * v_test x|)
        (volume : Measure E) := h_uv_l1.abs
    refine (h_uv_abs_l1.const_mul Mc).mono' h_cuv_aesm ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    rw [Real.norm_eq_abs]
    exact h_pointwise_cuv x
  have h_int_E : ∫ x in Ω, B.c x * u x * v_test x ∂(volume : Measure E) =
      ∫ x, B.c x * u x * v_test x ∂(volume : Measure E) := by
    have h_eq_zero : ∀ x, x ∉ Ω → B.c x * u x * v_test x = 0 := by
      intro x hx
      rw [h_v_test_zero_outside x hx]; ring
    exact setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero
  rw [h_int_E]
  have h_int_Ω' : ∫ x, B.c x * u x * v_test x ∂(volume : Measure E) =
      ∫ x in Ω', B.c x * u x * v_test x ∂(volume : Measure E) := by
    have h_eq_zero : ∀ x, x ∉ Ω' → B.c x * u x * v_test x = 0 := by
      intro x hx
      rw [h_v_test_zero_outside_Ω' x hx]; ring
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero).symm
  rw [h_int_Ω']
  have h_u_sq_int_Ω' : IntegrableOn (fun x : E => (u x) ^ 2) Ω' volume := by
    have h_u_sq_int_E : Integrable (fun x : E => (u x) ^ 2) (volume : Measure E) :=
      hu_l2.integrable_sq
    exact h_u_sq_int_E.integrableOn
  have h_cu_sq_bound : ∀ x ∈ Ω', (B.c x * u x) ^ 2 ≤ Mc^2 * (u x) ^ 2 := by
    intro x hx
    have h_x_in_clΩ' : x ∈ closure Ω' := subset_closure hx
    have h_c_le : |B.c x| ≤ Mc := h_Mc x h_x_in_clΩ'
    have h_c_sq_le : (B.c x) ^ 2 ≤ Mc^2 := by
      rw [← sq_abs (B.c x)]; exact pow_le_pow_left₀ (abs_nonneg _) h_c_le 2
    have h_u_sq_nn : 0 ≤ (u x) ^ 2 := sq_nonneg _
    calc (B.c x * u x) ^ 2 = (B.c x) ^ 2 * (u x) ^ 2 := by ring
      _ ≤ Mc^2 * (u x) ^ 2 := mul_le_mul_of_nonneg_right h_c_sq_le h_u_sq_nn
  have h_cu_sq_int_Ω' : IntegrableOn (fun x : E => (B.c x * u x) ^ 2) Ω' volume := by
    have h_cu_sq_aesm : AEStronglyMeasurable
        (fun x : E => (B.c x * u x) ^ 2) ((volume : Measure E).restrict Ω') :=
      ((h_c_cont.aestronglyMeasurable.mul hu_l2.aestronglyMeasurable).pow 2).restrict
    have h_const_int : IntegrableOn (fun x : E => Mc^2 * (u x) ^ 2) Ω' volume :=
      h_u_sq_int_Ω'.const_mul (Mc^2)
    refine ⟨h_cu_sq_aesm, ?_⟩
    refine HasFiniteIntegral.mono' h_const_int.hasFiniteIntegral ?_
    refine (ae_restrict_iff' hΩ'.measurableSet).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro x hx
    rw [Real.norm_eq_abs]
    have h_cu_sq_nn : 0 ≤ (B.c x * u x) ^ 2 := sq_nonneg _
    rw [abs_of_nonneg h_cu_sq_nn]
    exact h_cu_sq_bound x hx
  have h_cu_lp : MemLp (fun x : E => B.c x * u x) 2 ((volume : Measure E).restrict Ω') := by
    refine MemLp.of_le_mul (c := Mc) (hu_l2.mono_measure Measure.restrict_le_self) ?_ ?_
    · exact (h_c_cont.aestronglyMeasurable.mul hu_l2.aestronglyMeasurable).restrict
    · refine (ae_restrict_iff' hΩ'.measurableSet).mpr (Filter.Eventually.of_forall ?_)
      intro x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (h_Mc x (subset_closure hx)) (abs_nonneg _)
  have h_v_test_lp : MemLp v_test 2 ((volume : Measure E).restrict Ω') :=
    h_v_test_l2.mono_measure Measure.restrict_le_self
  have h_young :=
    DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality.abs_integral_mul_le_of_memLp_two
      ((volume : Measure E).restrict Ω') h_cu_lp h_v_test_lp hε
  refine h_young.trans ?_
  have h_v_test_sq_Ω'_le_E :
      ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) ≤
      ∫ x, (v_test x) ^ 2 ∂(volume : Measure E) := by
    have h_eq : ∫ x, (v_test x) ^ 2 ∂(volume : Measure E) =
        ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) := by
      have h_eq_zero : ∀ x, x ∉ Ω' → (v_test x) ^ 2 = 0 := by
        intro x hx; rw [h_v_test_zero_outside_Ω' x hx]; ring
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero).symm
    rw [h_eq]
  have h_v_test_bound := h_v_test_sq_bound hh hh_le
  have h_cu_sq_int_Ω'_le : ∫ x in Ω', (B.c x * u x) ^ 2 ∂(volume : Measure E) ≤
      Mc^2 * ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) := by
    have h_const_int : IntegrableOn (fun x : E => Mc^2 * (u x) ^ 2) Ω' volume :=
      h_u_sq_int_Ω'.const_mul (Mc^2)
    have h_step :
        ∫ x in Ω', (B.c x * u x) ^ 2 ∂(volume : Measure E) ≤
        ∫ x in Ω', Mc^2 * (u x) ^ 2 ∂(volume : Measure E) :=
      setIntegral_mono_on h_cu_sq_int_Ω' h_const_int hΩ'.measurableSet h_cu_sq_bound
    rw [integral_const_mul] at h_step
    exact h_step
  have h_v_sq_le_8N_2I :
      ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
          ∂(volume : Measure E) :=
    h_v_test_sq_Ω'_le_E.trans h_v_test_bound
  have h_diff_bound :
      ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
          ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) :=
    h_FK_diffQuot_u_bound hh hh_le
  have h_partial_le_sum : ∀ x : E,
      (η x) ^ 2 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2 ≤
      (η x) ^ 2 *
        ∑ i : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2 := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact Finset.single_le_sum
      (f := fun i => (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  have h_eta_sq_partial_int : Integrable (fun x : E =>
      (η x) ^ 2 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2) volume := by
    have hint := CrossTermBoundsNonSmooth.integrable_const_eta_sq_diffQuot_g_sq (d := d) hg_l2 hη hη_support k k h 1
    have h_eq : (fun x : E => (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2) =
        fun x : E => 1 * (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2 := by
      funext x; ring
    rw [h_eq]; exact hint
  have h_eta_sq_sum_int : Integrable (fun x : E =>
      (η x) ^ 2 *
        ∑ i : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2) volume := by
    have h_per_i : ∀ i : Fin d, Integrable (fun x : E =>
        (η x) ^ 2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2) volume := by
      intro i
      have hint := CrossTermBoundsNonSmooth.integrable_const_eta_sq_diffQuot_g_sq (d := d) hg_l2 hη hη_support i k h 1
      have h_eq : (fun x : E => (η x) ^ 2 *
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2) =
          fun x : E => 1 * (η x) ^ 2 *
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2 := by
        funext x; ring
      rw [h_eq]; exact hint
    have h_sum_int : Integrable (fun x : E =>
        ∑ i : Fin d, (η x) ^ 2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2) volume :=
      integrable_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => h_per_i i)
    have h_eq : (fun x : E => ∑ i : Fin d, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2) =
        (fun x : E => (η x) ^ 2 *
            ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2) := by
      funext x; rw [Finset.mul_sum]
    rw [h_eq] at h_sum_int; exact h_sum_int
  have h_partial_int_le :
      ∫ x, (η x) ^ 2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
        ∂(volume : Measure E) ≤
      ∫ x, (η x) ^ 2 *
          ∑ i : Fin d,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2
        ∂(volume : Measure E) :=
    integral_mono h_eta_sq_partial_int h_eta_sq_sum_int h_partial_le_sum
  have h_gradL2_nn : 0 ≤ ∫ x in Ω',
        ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) :=
    integral_nonneg (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have h_uL2_nn : 0 ≤ ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) :=
    integral_nonneg (fun x => sq_nonneg _)
  have h_v_full_bound :
      (ε/2) * ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) ≤
      4 * ε * N ^ 2 *
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) +
      ε * ∫ x, (η x) ^ 2 *
          ∑ i : Fin d,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2
        ∂(volume : Measure E) := by
    have h_step_a := mul_le_mul_of_nonneg_left h_v_sq_le_8N_2I (by linarith : 0 ≤ ε/2)
    have h_step_b : (ε/2) * (8 * N ^ 2 *
            ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
              ∂(volume : Measure E) +
          2 * ∫ x, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
            ∂(volume : Measure E)) ≤
        4 * ε * N ^ 2 *
            ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) +
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2
            ∂(volume : Measure E) := by
      have h1 : (ε/2) * (8 * N ^ 2 *
            ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
              ∂(volume : Measure E)) =
          4 * ε * N ^ 2 *
            ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
              ∂(volume : Measure E) := by ring
      have h2 : (ε/2) * (2 * ∫ x, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
            ∂(volume : Measure E)) =
          ε * ∫ x, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
            ∂(volume : Measure E) := by ring
      have h_diff_pos : 0 ≤ 4 * ε * N ^ 2 := by
        refine mul_nonneg ?_ (sq_nonneg _)
        exact mul_nonneg (by linarith) hε.le
      have h_step_c : 4 * ε * N ^ 2 *
            ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
              ∂(volume : Measure E) ≤
          4 * ε * N ^ 2 *
            ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) :=
        mul_le_mul_of_nonneg_left h_diff_bound h_diff_pos
      have h_step_d : ε * ∫ x, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
            ∂(volume : Measure E) ≤
          ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2
            ∂(volume : Measure E) :=
        mul_le_mul_of_nonneg_left h_partial_int_le hε.le
      linarith
    linarith
  have h_cu_full_bound :
      (1/(2*ε)) * ∫ x in Ω', (B.c x * u x) ^ 2 ∂(volume : Measure E) ≤
      (Mc^2 / (2 * ε)) * ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) := by
    have h_div_pos : 0 < 1/(2*ε) := by
      refine one_div_pos.mpr ?_; linarith
    have h_step := mul_le_mul_of_nonneg_left h_cu_sq_int_Ω'_le h_div_pos.le
    have h_eq : (1 / (2 * ε)) * (Mc ^ 2 * ∫ x in Ω', u x ^ 2 ∂(volume : Measure E)) =
        Mc^2 / (2*ε) * ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) := by ring
    linarith [h_step, h_eq]
  have h_C_grad_le : 4 * ε * N ^ 2 ≤ C := le_max_left _ _
  have h_C_uL2_le : Mc^2 / (2*ε) ≤ C := le_max_right _ _
  have h_combine :
      4 * ε * N ^ 2 *
          ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) +
      (Mc^2 / (2 * ε)) * ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) ≤
      C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) +
          ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E)) := by
    have h_left_le := mul_le_mul_of_nonneg_right h_C_grad_le h_gradL2_nn
    have h_right_le := mul_le_mul_of_nonneg_right h_C_uL2_le h_uL2_nn
    have h_C_dist : C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) +
          ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E)) =
        C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E)) +
        C * ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) := by ring
    linarith
  linarith

omit [NeZero d] in
theorem c_term_bound_nonsmooth
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    {N : ℝ}
    {Ω' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) (ε : ℝ) (hε : 0 < ε)
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
          k h η u x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
          ∂(volume : Measure E))
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
          ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      |∫ x in Ω, B.c x * u x *
          DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
            k h η u x ∂(volume : Measure E)| ≤
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
          ∂(volume : Measure E) +
        C * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x) ^ 2
            ∂(volume : Measure E) +
          ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E)) := by
  classical
  refine ⟨max (4 * ε * N ^ 2)
      ((Classical.choose
          (SmoothEllipticBilinearForm.bounded_c_on_compact
            (d := d) B hΩ'_compact)) ^ 2 / (2 * ε)), ?_, ?_⟩
  · refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε.le
  · intro h hh hh_le
    exact c_term_bound_nonsmooth_quantitative (d := d) B hu_l2 hg_l2
      hη hη_support hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω' k ε hε h_v_test_sq_bound
      h_FK_diffQuot_u_bound hh hh_le

end DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality

end
end

section

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem cross_2_pointwise_bound_nonsmooth
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    (g : Fin d → E → ℝ)
    {η : E → ℝ}
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    (i j k : Fin d)
    {Ω' : Set E} {M : ℝ} (hM_nn : 0 ≤ M)
    (h_M : ∀ i j : Fin d, ∀ x ∈ closure Ω',
      |(fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single k 1)| ≤ M)
    {h : ℝ}
    (hh_support_in_Ω' : Metric.cthickening |h| (tsupport η) ⊆ Ω')
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    |diffQuot k h (fun y => B.a y i j) x * (η x)^2 *
        ((g i) x) *
        diffQuot k h (g j) x| ≤
      ε * (η x)^2 *
        (diffQuot k h (g j) x)^2 +
      (M^2 / (4 * ε)) * (η x)^2 *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2 := by
  classical
  let w : E → ℝ := fun y => (η y) ^ 2
  let A : E → ℝ := fun y => (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) y) *
    (diffQuot k h (fun z => B.a z i j) y / 2)
  let P : E → ℝ := diffQuot k h (g j)
  let Q : E → ℝ := g i
  have hw : ∀ y, 0 ≤ w y := by
    intro y
    dsimp only [w]
    exact sq_nonneg _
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
      (η y) ^ 2 * Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) y = (η y) ^ 2 := by
    intro y
    by_cases hy : y ∈ tsupport η
    · rw [Set.indicator_of_mem hy, mul_one]
    · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]
      ring
  have hA : ∀ y, |A y| ≤ M / 2 := by
    intro y
    by_cases hy : y ∈ tsupport η
    · have h_dq : |diffQuot k h (fun z => B.a z i j) y| ≤ M :=
        abs_diffQuot_a_le_of_bound_on_set (d := d)
          (B.smooth_a i j |>.of_le (by norm_cast)) k h
          (h_M i j) ((singleton_cthick_subset (d := d) η hh_support_in_Ω' (le_refl _) hy).trans
            subset_closure)
      dsimp only [A]
      rw [show Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) y = 1 by
        rw [Set.indicator_of_mem hy]]
      rw [one_mul, abs_div]
      norm_num
      exact div_le_div_of_nonneg_right h_dq (by norm_num : (0 : ℝ) ≤ 2)
    · dsimp only [A]
      rw [show Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) y = 0 by
        rw [Set.indicator_of_notMem hy]]
      rw [zero_mul, abs_zero]
      exact div_nonneg hM_nn (by norm_num : (0 : ℝ) ≤ 2)
  have hLHS_eq :
      |diffQuot k h (fun y => B.a y i j) x * (η x) ^ 2 *
          ((g i) x) * diffQuot k h (g j) x| =
        |2 * A x * w x * P x * Q x| := by
    by_cases hx : x ∈ tsupport η
    · have hind1 : Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x = 1 :=
        Set.indicator_of_mem hx _
      dsimp only [A, P, Q, w]
      rw [hind1]
      ring_nf
    · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hind0 : Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x = 0 :=
        Set.indicator_of_notMem hx _
      dsimp only [A, P, Q, w]
      rw [hind0, hη0]
      simp
  have hmain := DifferentialGeometry.Analysis.Integration.abs_mul_weight_sq_le
    (A := A) (w := w) (P := P) (Q := Q) (div_nonneg hM_nn (by norm_num : (0 : ℝ) ≤ 2))
    hε hw hA x
  have hRHS_le : ε * w x * (P x) ^ 2 + ((M / 2) ^ 2 / ε) * w x * (Q x) ^ 2 ≤
      ε * (η x) ^ 2 * (diffQuot k h (g j) x) ^ 2 +
        (M ^ 2 / (4 * ε)) * (η x) ^ 2 *
          (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          ((g i) x) ^ 2 := by
    have hcoef : (M / 2) ^ 2 / ε = M ^ 2 / (4 * ε) := by
      field_simp
      norm_num
    have hsecond : ((M / 2) ^ 2 / ε) * w x * (Q x) ^ 2 ≤
        (M ^ 2 / (4 * ε)) * (η x) ^ 2 *
          (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          ((g i) x) ^ 2 := by
      rw [hcoef]
      dsimp only [w, Q]
      have hRHS_eq : M ^ 2 / (4 * ε) * η x ^ 2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) * (g i x) ^ 2 =
          M ^ 2 / (4 * ε) * η x ^ 2 * (g i x) ^ 2 := by
        calc
          M ^ 2 / (4 * ε) * η x ^ 2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) * (g i x) ^ 2 =
            M ^ 2 / (4 * ε) * (η x ^ 2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x)) * (g i x) ^ 2 := by ring
          _ = M ^ 2 / (4 * ε) * η x ^ 2 * (g i x) ^ 2 := by rw [hη_sq_indicator_eq x]
      rw [hRHS_eq]
    have hfirst : ε * w x * (P x) ^ 2 = ε * (η x) ^ 2 * (diffQuot k h (g j) x) ^ 2 := by
      dsimp only [w, P]
    linarith [hfirst]
  exact (hLHS_eq.trans_le hmain).trans hRHS_le

omit [NeZero d] in
private lemma exists_bound_cross_2_coefficient
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (i j k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E,
      |diffQuot k h (fun y => B.a y i j) x * (η x)^2| ≤ M := by
  classical
  have h_dq_a : Continuous (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
      (fun y : E => B.a y i j)) :=
    continuous_diffQuot_smooth (d := d) (B.smooth_a i j) k hh
  have hη_sq_cont : Continuous (fun x : E => (η x)^2) := hη.continuous.pow 2
  have hη_sq_support : HasCompactSupport (fun y : E => η y ^ 2) := by
    have heq : (fun y : E => η y ^ 2) = (fun y : E => η y * η y) := by
      funext y; ring
    rw [heq]; exact hη_support.mul_right
  have h_prod_cont : Continuous
      (fun x : E => DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => B.a y i j) x * (η x)^2) :=
    h_dq_a.mul hη_sq_cont
  have h_prod_support : HasCompactSupport
      (fun x : E => DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => B.a y i j) x * (η x)^2) :=
    hη_sq_support.mul_left
  exact CrossTermBoundsNonSmooth.exists_bound_of_continuous_compactSupport h_prod_cont h_prod_support

omit [NeZero d] in
private lemma integrable_cross_2_summand_nonsmooth
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (i j k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    Integrable (fun x : E =>
      diffQuot k h (fun y => B.a y i j) x * (η x)^2 *
        ((g i) x) *
        diffQuot k h (g j) x) volume := by
  classical
  have h_dq_a : Continuous (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
      (fun y : E => B.a y i j)) :=
    continuous_diffQuot_smooth (d := d) (B.smooth_a i j) k hh
  have hη_sq_cont : Continuous (fun x : E => (η x)^2) := hη.continuous.pow 2
  have hη_sq_support : HasCompactSupport (fun y : E => η y ^ 2) := by
    have heq : (fun y : E => η y ^ 2) = (fun y : E => η y * η y) := by
      funext y; ring
    rw [heq]; exact hη_support.mul_right
  set f₂ : E → ℝ := fun x =>
    DifferentialGeometry.Analysis.Sobolev.diffQuot k h
      (fun y : E => B.a y i j) x * (η x)^2 with hf₂_def
  have hf₂_cont : Continuous f₂ := h_dq_a.mul hη_sq_cont
  have hf₂_support : HasCompactSupport f₂ := hη_sq_support.mul_left
  obtain ⟨M, hM_nn, hM⟩ :=
    CrossTermBoundsNonSmooth.exists_bound_of_continuous_compactSupport hf₂_cont hf₂_support
  have h_dq_g_l2 : MemLp (diffQuot k h (g j)) 2 (volume : Measure E) :=
    CrossTermBoundsNonSmooth.memLp_diffQuot_two k h (hg_l2 j)
  have hf₂_gi_l2 : MemLp (fun x => f₂ x * (g i) x) 2
      (volume : Measure E) :=
    CrossTermBoundsNonSmooth.memLp_bounded_mul hf₂_cont.aestronglyMeasurable hM (hg_l2 i)
  have h_target_eq :
      (fun x : E =>
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => B.a y i j) x * (η x)^2 *
          ((g i) x) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x) =
      (fun x => f₂ x * (g i) x) *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j)) := by
    funext x
    change DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => B.a y i j) x * (η x)^2 *
        ((g i) x) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x =
      (f₂ x * (g i) x) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
    simp only [hf₂_def]
  rw [h_target_eq]
  exact MemLp.integrable_mul (p := 2) (q := 2) hf₂_gi_l2 h_dq_g_l2

omit [NeZero d] in
private lemma integrable_const_eta_sq_indicator_g_sq
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (i : Fin d) (c : ℝ) :
    Integrable (fun x : E => c * (η x)^2 *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2)
      (volume : Measure E) := by
  classical
  have hη_sq_cont : Continuous (fun x : E => η x ^ 2) := hη.continuous.pow 2
  have hη_sq_support : HasCompactSupport (fun x : E => η x ^ 2) := by
    have heq : (fun y : E => η y ^ 2) = (fun y : E => η y * η y) := by
      funext y; ring
    rw [heq]; exact hη_support.mul_right
  obtain ⟨M, hM_nn, hM⟩ :=
    CrossTermBoundsNonSmooth.exists_bound_of_continuous_compactSupport hη_sq_cont hη_sq_support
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
  have h_tsupp_meas : MeasurableSet (tsupport η) :=
    isClosed_tsupport η |>.measurableSet
  have h_aesm : AEStronglyMeasurable
      (fun x : E => c * (η x)^2 *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2) (volume : Measure E) := by
    have h1 : AEStronglyMeasurable (fun x : E => c * (η x)^2)
        (volume : Measure E) :=
      (continuous_const.mul hη_sq_cont).aestronglyMeasurable
    have h_ind_aesm :
        AEStronglyMeasurable (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)))
          (volume : Measure E) := by
      refine (aestronglyMeasurable_indicator_iff h_tsupp_meas).mpr ?_
      exact aestronglyMeasurable_const
    have h_g_aesm : AEStronglyMeasurable (g i) (volume : Measure E) :=
      (hg_l2 i).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x : E => ((g i) x)^2)
        (volume : Measure E) := h_g_aesm.pow 2
    exact (h1.mul h_ind_aesm).mul h2
  have h_const_mul_int : Integrable
      (fun x : E => |c| * M * ((g i) x)^2)
      (volume : Measure E) := h_g_sq_int.const_mul (|c| * M)
  refine h_const_mul_int.mono' h_aesm ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  have h_eta_sq_nn : 0 ≤ (η x)^2 := sq_nonneg _
  have h_g_sq_nn : 0 ≤ ((g i) x)^2 := sq_nonneg _
  have h_eta_sq_le : (η x)^2 ≤ M := by
    have hM_apply := hM x
    rw [abs_of_nonneg h_eta_sq_nn] at hM_apply
    exact hM_apply
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ tsupport η
  · rw [Set.indicator_of_mem hx, mul_one]
    have h_LHS_eq : |c * (η x)^2 * ((g i) x)^2| =
        |c| * (η x)^2 * ((g i) x)^2 := by
      rw [show c * (η x)^2 * ((g i) x)^2 =
        c * ((η x)^2 * ((g i) x)^2) from by ring]
      rw [abs_mul, abs_mul]
      rw [abs_of_nonneg h_eta_sq_nn, abs_of_nonneg h_g_sq_nn]
      ring
    rw [h_LHS_eq]
    have h_ic_nn : 0 ≤ |c| := abs_nonneg _
    have h_ic_eta_sq : |c| * (η x)^2 ≤ |c| * M :=
      mul_le_mul_of_nonneg_left h_eta_sq_le h_ic_nn
    exact mul_le_mul_of_nonneg_right h_ic_eta_sq h_g_sq_nn
  · rw [Set.indicator_of_notMem hx, mul_zero, zero_mul, abs_zero]
    refine mul_nonneg (mul_nonneg (abs_nonneg _) hM_nn) h_g_sq_nn

omit [NeZero d] in
private lemma cross2_abs_sum_integral_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : Fin d → Fin d → α → ℝ) (P Q : Fin d → α → ℝ) (a b : ℝ)
    (hF : ∀ i j, Integrable (F i j) μ)
    (hP : ∀ j, Integrable (P j) μ) (hQ : ∀ i, Integrable (Q i) μ)
    (hbound : ∀ i j x, |F i j x| ≤ a * P j x + b * Q i x) :
    |∑ i : Fin d, ∑ j : Fin d, ∫ x, F i j x ∂μ| ≤
      (Fintype.card (Fin d) : ℝ) * (a * ∫ x, ∑ j : Fin d, P j x ∂μ) +
      (Fintype.card (Fin d) : ℝ) * (b * ∫ x, ∑ i : Fin d, Q i x ∂μ) := by
  classical
  exact DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality.abs_sum_integral_le_of_pointwise_bound
    μ F P Q hF hP hQ hbound

theorem coefficient_difference_quotient_mixed_term_bound_nonsmooth_quantitative
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {Ω' : Set E} (hΩ' : IsOpen Ω')
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) (ε : ℝ) (hε : 0 < ε) :
  ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
    |- ∑ i : Fin d, ∑ j : Fin d, ∫ x,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => B.a y i j)) x *
          (η x)^2 *
          ((g i) x) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
        ∂(volume : Measure E)| ≤
      ε * ∫ x, (η x)^2 *
          ∑ j : Fin d,
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x ^ 2
        ∂(volume : Measure E) +
      (((Classical.choose
            (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
              (d := d) B k hΩ'_compact))^2
          / (4 * (ε / (Fintype.card (Fin d) : ℝ))))
          * (Fintype.card (Fin d) : ℝ)^2) * ∫ x in Ω',
          ∑ i : Fin d, ((g i) x) ^ 2
        ∂(volume : Measure E) := by
  classical
  let M : ℝ := Classical.choose
    (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact (d := d) B k hΩ'_compact)
  have hM := Classical.choose_spec
    (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact (d := d) B k hΩ'_compact)
  let n : ℝ := (Fintype.card (Fin d) : ℝ)
  have hn_pos : 0 < n := by
    dsimp only [n]
    exact_mod_cast Fintype.card_pos (α := Fin d)
  have hn_nn : 0 ≤ n := hn_pos.le
  have hn_one : 1 ≤ n := by
    dsimp only [n]
    have hn_nat : 0 < Fintype.card (Fin d) := Fintype.card_pos
    exact_mod_cast hn_nat
  have ha_pos : 0 < ε / n := div_pos hε hn_pos
  let b : ℝ := M^2 / (4 * (ε / n))
  have hb : 0 ≤ b := div_nonneg (sq_nonneg M)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ha_pos.le)
  intro h hh hh_le
  let F (i j : Fin d) (x : E) : ℝ :=
    diffQuot k h (fun y : E => B.a y i j) x * (η x)^2 *
      g i x * diffQuot k h (g j) x
  let P (j : Fin d) (x : E) : ℝ := (η x)^2 * (diffQuot k h (g j) x)^2
  let Q (i : Fin d) (x : E) : ℝ :=
    (η x)^2 * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) * (g i x)^2
  have hF (i j : Fin d) : Integrable (F i j) volume :=
    integrable_cross_2_summand_nonsmooth (d := d) B hg_l2 hη hη_support i j k hh
  have hP (j : Fin d) : Integrable (P j) volume :=
    CrossTermBoundsNonSmooth.integrable_eta_sq_mul_sq_diffQuot (d := d) hg_l2 hη hη_support j k h
  have hQ (i : Fin d) : Integrable (Q i) volume := by
    simpa only [Q, one_mul] using
      integrable_const_eta_sq_indicator_g_sq (d := d) hg_l2 hη hη_support i 1
  have hpoint (i j : Fin d) (x : E) :
      |F i j x| ≤ (ε / n) * P j x + b * Q i x := by
    simpa only [F, P, Q, b, mul_assoc] using
      cross_2_pointwise_bound_nonsmooth (d := d) B g hη_range i j k hM.1 hM.2
        (hh_support_in_Ω' hh_le) ha_pos x
  have hraw := cross2_abs_sum_integral_bound (volume : Measure E) F P Q
    (ε / n) b hF hP hQ hpoint
  have hPsum : (∫ x, ∑ j : Fin d, P j x ∂(volume : Measure E)) =
      ∫ x, (η x)^2 * ∑ j : Fin d, (diffQuot k h (g j) x)^2
        ∂(volume : Measure E) := by
    congr 1
    funext x
    exact (Finset.mul_sum _ _ _).symm
  have hg_sq (i : Fin d) : Integrable (fun x : E => (g i x)^2) volume := by
    have heq : (fun x : E => (g i x)^2) = (g i) * (g i) := by
      funext x
      exact sq (g i x)
    rw [heq]
    exact MemLp.integrable_mul (p := 2) (q := 2) (hg_l2 i) (hg_l2 i)
  have hg_sum : Integrable (fun x : E => ∑ i : Fin d, (g i x)^2) volume :=
    integrable_finsetSum _ (fun i _ => hg_sq i)
  have hQbound : (∫ x, ∑ i : Fin d, Q i x ∂(volume : Measure E)) ≤
      ∫ x in Ω', ∑ i : Fin d, (g i x)^2 ∂(volume : Measure E) := by
    rw [← integral_indicator hΩ'.measurableSet]
    refine integral_mono (integrable_finsetSum _ (fun i _ => hQ i))
      (hg_sum.integrableOn.integrable_indicator hΩ'.measurableSet) ?_
    intro x
    by_cases hx : x ∈ tsupport η
    · have hxΩ : x ∈ Ω' :=
        hh_support_in_Ω' hh_le (self_subset_cthickening _ hx)
      rw [Set.indicator_of_mem hxΩ]
      have hηx := hη_range (show η x ∈ Set.range η from ⟨x, rfl⟩)
      have hηsq : (η x)^2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ hηx.1 hηx.2 2
      calc
        ∑ i : Fin d, Q i x = (η x)^2 * ∑ i : Fin d, (g i x)^2 := by
          simp only [Q, Set.indicator_of_mem hx, mul_one, Finset.mul_sum]
        _ ≤ 1 * ∑ i : Fin d, (g i x)^2 :=
          mul_le_mul_of_nonneg_right hηsq (Finset.sum_nonneg (fun i _ => sq_nonneg _))
        _ = _ := one_mul _
    · simp only [Q, Set.indicator_of_notMem hx, mul_zero, zero_mul,
        Finset.sum_const_zero]
      by_cases hxΩ : x ∈ Ω'
      · rw [Set.indicator_of_mem hxΩ]
        exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
      · rw [Set.indicator_of_notMem hxΩ]
  have hJ : 0 ≤ ∫ x in Ω', ∑ i : Fin d, (g i x)^2 ∂(volume : Measure E) :=
    integral_nonneg (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hn_sq : n ≤ n^2 := by
    calc
      n = n * 1 := (mul_one n).symm
      _ ≤ n * n := mul_le_mul_of_nonneg_left hn_one hn_nn
      _ = n^2 := (sq n).symm
  have htail : n * (b * ∫ x, ∑ i : Fin d, Q i x ∂(volume : Measure E)) ≤
      (b * n^2) * ∫ x in Ω', ∑ i : Fin d, (g i x)^2 ∂(volume : Measure E) := by
    calc
      _ ≤ n * (b * ∫ x in Ω', ∑ i : Fin d, (g i x)^2
          ∂(volume : Measure E)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQbound hb) hn_nn
      _ ≤ n^2 * (b * ∫ x in Ω', ∑ i : Fin d, (g i x)^2
          ∂(volume : Measure E)) :=
        mul_le_mul_of_nonneg_right hn_sq (mul_nonneg hb hJ)
      _ = _ := by rw [← mul_assoc, mul_comm (n^2) b]
  have hna : n * (ε / n) = ε := mul_div_cancel₀ ε (ne_of_gt hn_pos)
  change |∑ i : Fin d, ∑ j : Fin d, ∫ x, F i j x ∂(volume : Measure E)| ≤
    n * ((ε / n) * ∫ x, ∑ j : Fin d, P j x ∂(volume : Measure E)) +
    n * (b * ∫ x, ∑ i : Fin d, Q i x ∂(volume : Measure E)) at hraw
  rw [← mul_assoc, hna, hPsum] at hraw
  rw [abs_neg]
  exact hraw.trans (add_le_add le_rfl htail)

theorem coefficient_difference_quotient_mixed_term_bound_nonsmooth
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {Ω' : Set E} (hΩ' : IsOpen Ω')
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) (ε : ℝ) (hε : 0 < ε) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
    |- ∑ i : Fin d, ∑ j : Fin d, ∫ x,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => B.a y i j)) x *
          (η x)^2 *
          ((g i) x) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
        ∂(volume : Measure E)| ≤
      ε * ∫ x, (η x)^2 *
          ∑ j : Fin d,
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x ^ 2
        ∂(volume : Measure E) +
      C * ∫ x in Ω',
          ∑ i : Fin d, ((g i) x) ^ 2
        ∂(volume : Measure E) := by
  classical
  refine ⟨((Classical.choose
        (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
          (d := d) B k hΩ'_compact))^2
      / (4 * (ε / (Fintype.card (Fin d) : ℝ))))
      * (Fintype.card (Fin d) : ℝ)^2, ?_, ?_⟩
  · have hd_pos : (0 : ℝ) < (Fintype.card (Fin d) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hε'_pos : 0 < ε / (Fintype.card (Fin d) : ℝ) := div_pos hε hd_pos
    refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg (sq_nonneg _) ?_
    refine inv_nonneg.mpr (by linarith [hε'_pos])
  · intro h hh hh_le
    exact coefficient_difference_quotient_mixed_term_bound_nonsmooth_quantitative (d := d) B hg_l2
      hη hη_support hη_range hΩ' hΩ'_compact
      hh_support_in_Ω' k ε hε hh hh_le

end DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality

end
end

section

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.CrossTermBoundsNonSmooth
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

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
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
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
          DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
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
    DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
      k h η u with hv_test_def
  have h_v_test_support : tsupport v_test ⊆ Ω' :=
    nirenbergTestFunction_tsupport_subset_of_thickening (d := d) hh_support_in_Ω' k hh_le
  have h_v_test_memLp : MemLp v_test 2 (volume : Measure E) :=
    memLp_two_nirenbergTestFunction (d := d) hu_l2 hη hη_support k h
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
    DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality.abs_integral_mul_le_of_memLp_two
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
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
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
          DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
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

end DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality

end
end

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.CrossTermBoundsNonSmooth
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

noncomputable def nirenbergMasterYoungConstant
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    (N : ℝ) {Ω' : Set E} (hΩ'_compact : IsCompact (closure Ω'))
    (k : Fin d) : ℝ :=
  max
    (((1 / ((B.lam / 8) / (Fintype.card (Fin d) : ℝ)))
          * (Classical.choose
              (SmoothEllipticBilinearForm.bounded_a_on_compact
                (d := d) B hΩ'_compact))^2
          * N^2 * (Fintype.card (Fin d) : ℝ)^2)
      + (((Classical.choose
              (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
                (d := d) B k hΩ'_compact))^2
            / (4 * ((B.lam / 8) / (Fintype.card (Fin d) : ℝ))))
          * (Fintype.card (Fin d) : ℝ)^2)
      + (2 * (Classical.choose
              (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
                (d := d) B k hΩ'_compact))
          * N * (Fintype.card (Fin d) : ℝ)^2)
      + max (4 * (B.lam / 8) * N^2)
          ((Classical.choose
              (SmoothEllipticBilinearForm.bounded_c_on_compact
                (d := d) B hΩ'_compact))^2 / (2 * (B.lam / 8)))
      + max (4 * (B.lam / 8) * N^2) (1 / (2 * (B.lam / 8))))
    (max
      (max (4 * (B.lam / 8) * N^2)
        ((Classical.choose
            (SmoothEllipticBilinearForm.bounded_c_on_compact
              (d := d) B hΩ'_compact))^2 / (2 * (B.lam / 8))))
      (max (4 * (B.lam / 8) * N^2) (1 / (2 * (B.lam / 8)))))

theorem nirenbergMasterYoungConstant_nonneg
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {N : ℝ} (hN : 0 ≤ N) {Ω' : Set E}
    (hΩ'_compact : IsCompact (closure Ω')) (k : Fin d) :
    0 ≤ nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k := by
  classical
  have hε₀ : (0 : ℝ) < B.lam / 8 := div_pos B.ellipticity_pos (by norm_num)
  have hd_pos : (0 : ℝ) < (Fintype.card (Fin d) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hε'_pos : 0 < (B.lam / 8) / (Fintype.card (Fin d) : ℝ) := div_pos hε₀ hd_pos
  rw [nirenbergMasterYoungConstant]
  refine le_max_of_le_left ?_
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
  · refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)
    exact (one_div_pos.mpr hε'_pos).le
  · refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg (sq_nonneg _) ?_
    refine inv_nonneg.mpr (by linarith [hε'_pos])
  · refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg ?_ hN
    refine mul_nonneg (by linarith) ?_
    exact (Classical.choose_spec
      (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
        (d := d) B k hΩ'_compact)).1
  · refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε₀.le
  · refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε₀.le

theorem nirenberg_master_inequality_after_young_nonsmooth_quantitative
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
          ∂(volume : Measure E))
    (h_master_nonsmooth : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
              k h η u x ∂(volume : Measure E)|) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        (B.lam / 2) * ∫ x, (η x)^2 *
            ∑ i : Fin d,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
          ∂(volume : Measure E) +
        nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k
          * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  classical
  have hε_effective_pos₀ : (0 : ℝ) < B.lam / 8 := div_pos B.ellipticity_pos (by norm_num)
  have hC1 := cross_1_bound_nonsmooth_quantitative (d := d) B hu_l2 hg_l2
    hη hη_support hη_range h_fderiv_eta hΩ'_compact
    hh_support_in_Ω' k h_FK_diffQuot_u_bound (B.lam / 8) hε_effective_pos₀
  have hC2 := coefficient_difference_quotient_mixed_term_bound_nonsmooth_quantitative (d := d) B hg_l2
    hη hη_support hη_range hΩ' hΩ'_compact
    hh_support_in_Ω' k (B.lam / 8) hε_effective_pos₀
  have hC3 := diffQuot_coeff_cutoff_gradient_bound_nonsmooth_quantitative (d := d) B hu_l2 hg_l2
    hη hη_support hη_range hN h_fderiv_eta hΩ'_compact
    hh_support_in_Ω' k h_FK_diffQuot_u_bound
  have hCc := c_term_bound_nonsmooth_quantitative (d := d) B hu_l2 hg_l2
    hη hη_support hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω' k
    (B.lam / 8) hε_effective_pos₀ h_v_test_sq_bound
    h_FK_diffQuot_u_bound
  have h_v_test_sq_bound_sum : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2
          ∂(volume : Measure E) := by
    intro h hh hh_le
    have h_single := h_v_test_sq_bound hh hh_le
    have h_pointwise : ∀ x : E,
        (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2 ≤
          (η x)^2 * ∑ i : Fin d,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2 := by
      intro x
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h_kmem : k ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ k
      have h_term_le_sum :
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2 ≤
            ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2 :=
        Finset.single_le_sum
          (f := fun i => (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2)
          (fun i _ => sq_nonneg _) h_kmem
      exact h_term_le_sum
    have h_integrable_single : Integrable (fun x : E =>
        (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2)
        (volume : Measure E) := by
      simpa only [one_mul] using
        (integrable_const_eta_sq_diffQuot_g_sq (d := d) hg_l2 hη hη_support
          k k h 1)
    have h_integrable_sum : Integrable (fun x : E =>
        (η x)^2 * ∑ i : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2)
        (volume : Measure E) := by
      have h_per_i : ∀ i : Fin d, Integrable (fun x : E =>
          (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2)
          (volume : Measure E) := by
        intro i
        simpa only [one_mul] using
          (integrable_const_eta_sq_diffQuot_g_sq (d := d) hg_l2 hη hη_support
            i k h 1)
      simpa only [Finset.mul_sum] using
        (integrable_finsetSum (Finset.univ : Finset (Fin d))
          (fun i _ => h_per_i i))
    have h_int_le :
        ∫ x, (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
            ∂(volume : Measure E) ≤
          ∫ x, (η x)^2 * ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2
            ∂(volume : Measure E) :=
      integral_mono h_integrable_single h_integrable_sum h_pointwise
    have h_two_int_le :
        2 * ∫ x, (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
            ∂(volume : Measure E) ≤
          2 * ∫ x, (η x)^2 * ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2
            ∂(volume : Measure E) :=
      mul_le_mul_of_nonneg_left h_int_le (by norm_num)
    exact h_single.trans (add_le_add (le_refl (8 * N^2 *
      ∫ x in tsupport η,
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
          ∂(volume : Measure E))) h_two_int_le)
  have hCf := forcing_term_bound_nonsmooth_quantitative (d := d) hf_l2_local hu_l2
    hη hη_support hΩ'_closure hΩ'_compact hh_support_in_Ω' k
    h_FK_diffQuot_u_bound h_v_test_sq_bound_sum
    (B.lam / 8) hε_effective_pos₀
  set ε_effective : ℝ := B.lam / 8 with hε_effective_def
  set Λ : ℝ := Classical.choose
    (SmoothEllipticBilinearForm.bounded_a_on_compact (d := d) B hΩ'_compact)
    with hΛ_eq
  set M : ℝ := Classical.choose
    (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact (d := d) B k hΩ'_compact)
    with hM_eq
  set Mc : ℝ := Classical.choose
    (SmoothEllipticBilinearForm.bounded_c_on_compact (d := d) B hΩ'_compact)
    with hMc_eq
  set d_real : ℝ := (Fintype.card (Fin d) : ℝ) with hd_real
  set C1 : ℝ := (1 / (ε_effective / d_real)) * Λ^2 * N^2 * d_real^2 with hC1_def
  set C2 : ℝ := (M^2 / (4 * (ε_effective / d_real))) * d_real^2 with hC2_def
  set C3 : ℝ := 2 * M * N * d_real^2 with hC3_def
  set Cc : ℝ := max (4 * ε_effective * N^2) (Mc^2 / (2 * ε_effective)) with hCc_def
  set Cf : ℝ := max (4 * ε_effective * N^2) (1 / (2 * ε_effective)) with hCf_def
  set C : ℝ := max (C1 + C2 + C3 + Cc + Cf) (max Cc Cf) with hC_def
  intro h hh hh_le
  set I : ℝ := ∫ x, (η x)^2 *
      ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
    ∂(volume : Measure E) with hI_def
  set G : ℝ := ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
    ∂(volume : Measure E) with hG_def
  set U : ℝ := ∫ x in Ω', (u x)^2 ∂(volume : Measure E) with hU_def
  set F : ℝ := ∫ x in Ω', (f x)^2 ∂(volume : Measure E) with hF_def
  have hG_nn : 0 ≤ G := integral_nonneg
    (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hU_nn : 0 ≤ U := integral_nonneg (fun x => sq_nonneg _)
  have hF_nn : 0 ≤ F := integral_nonneg (fun x => sq_nonneg _)
  have h_master := h_master_nonsmooth hh hh_le
  have hC1_h := hC1 hh hh_le
  have hC2_h := hC2 hh hh_le
  have hC3_h := hC3 hh hh_le
  have hCc_h := hCc hh hh_le
  have hCf_h := hCf hh hh_le
  have h_4ε_eq : 4 * ε_effective = B.lam / 2 := by
    rw [hε_effective_def]; ring
  have h_combine : B.lam * I ≤
      4 * ε_effective * I + (C1 + C2 + C3 + Cc + Cf) * G + Cc * U + Cf * F := by
    rw [abs_neg] at hC1_h hC2_h hC3_h
    calc
      B.lam * I ≤
          (ε_effective * I + C1 * G) + (ε_effective * I + C2 * G) + C3 * G +
            (ε_effective * I + Cf * (G + F)) + (ε_effective * I + Cc * (G + U)) :=
        h_master.trans
          (add_le_add (add_le_add (add_le_add (add_le_add hC1_h hC2_h) hC3_h)
            hCf_h) hCc_h)
      _ = 4 * ε_effective * I + (C1 + C2 + C3 + Cc + Cf) * G + Cc * U + Cf * F := by
        ring
  rw [show (4 * ε_effective * I) = (B.lam / 2) * I from by rw [h_4ε_eq]] at h_combine
  have hC_grad_le : C1 + C2 + C3 + Cc + Cf ≤ C := le_max_left _ _
  have hC_Cc_le : Cc ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_Cf_le : Cf ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_step1 : (C1 + C2 + C3 + Cc + Cf) * G ≤ C * G :=
    mul_le_mul_of_nonneg_right hC_grad_le hG_nn
  have h_step2 : Cc * U ≤ C * U :=
    mul_le_mul_of_nonneg_right hC_Cc_le hU_nn
  have h_step3 : Cf * F ≤ C * F :=
    mul_le_mul_of_nonneg_right hC_Cf_le hF_nn
  have h_C_dist : C * (G + U + F) = C * G + C * U + C * F := by ring
  have h_const_eq : nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k = C :=
    rfl
  rw [h_const_eq]
  calc
    B.lam * I ≤ (B.lam / 2) * I + (C1 + C2 + C3 + Cc + Cf) * G + Cc * U + Cf * F :=
      h_combine
    _ ≤ (B.lam / 2) * I + C * G + C * U + C * F :=
      add_le_add (add_le_add (add_le_add (le_refl _) h_step1) h_step2) h_step3
    _ = (B.lam / 2) * I + C * (G + U + F) := by rw [h_C_dist]; ring

theorem nirenberg_master_inequality_absorbed_nonsmooth_quantitative
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
          ∂(volume : Measure E))
    (h_master_nonsmooth : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
              k h η u x ∂(volume : Measure E)|) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      (B.lam / 2) * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k
          * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  classical
  have hC := nirenberg_master_inequality_after_young_nonsmooth_quantitative
    (d := d) B hu_l2 hf_l2_local hg_l2 hη hη_support hη_range hN
    h_fderiv_eta hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω' k
    h_FK_diffQuot_u_bound h_v_test_sq_bound
    h_master_nonsmooth
  intro h hh hh_le
  have h_main := hC hh hh_le
  set I : ℝ := ∫ x, (η x)^2 *
      ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
    ∂(volume : Measure E) with hI_def
  have h_lam_split : B.lam * I - (B.lam / 2) * I = (B.lam / 2) * I := by ring
  linarith [h_main]

theorem nirenberg_diffQuot_g_localL2_bound_quantitative
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' Ω'' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (hη_one_on_Ω'' : ∀ x ∈ Ω'', η x = 1)
    (hΩ''_meas : MeasurableSet Ω'')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
          ∂(volume : Measure E))
    (h_master_nonsmooth : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
              k h η u x ∂(volume : Measure E)|) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      (B.lam / 2) * ∫ x in Ω'',
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k
          * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  classical
  have hC := nirenberg_master_inequality_absorbed_nonsmooth_quantitative
    (d := d) B hu_l2 hf_l2_local hg_l2 hη hη_support hη_range hN
    h_fderiv_eta hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω' k
    h_FK_diffQuot_u_bound h_v_test_sq_bound
    h_master_nonsmooth
  intro h hh hh_le
  have h_main := hC hh hh_le
  set sumSq : E → ℝ := fun x : E => ∑ i : Fin d,
    DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
    with hsumSq_def
  have h_sumSq_nn : ∀ x : E, 0 ≤ sumSq x := by
    intro x; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h_pointwise : ∀ x : E,
      Ω''.indicator sumSq x ≤ (η x)^2 * sumSq x := by
    intro x
    by_cases hx : x ∈ Ω''
    · rw [Set.indicator_of_mem hx]
      rw [hη_one_on_Ω'' x hx, one_pow, one_mul]
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (sq_nonneg _) (h_sumSq_nn x)
  have h_eta_sq_sumSq_int : Integrable (fun x : E => (η x)^2 * sumSq x)
      (volume : Measure E) := by
    have h_per_i : ∀ i : Fin d, Integrable (fun x : E =>
        (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2)
        (volume : Measure E) := by
      intro i
      have hint := integrable_const_eta_sq_diffQuot_g_sq (d := d) hg_l2 hη hη_support
        i k h 1
      have h_eq : (fun x : E => (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) =
          (fun x : E => 1 * (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) := by
        funext x; ring
      rw [h_eq]
      exact hint
    have h_sum_int := integrable_finsetSum (Finset.univ : Finset (Fin d))
      (fun i _ => h_per_i i)
    have h_eq : (fun x : E => (η x)^2 * sumSq x) =
        (fun x : E => ∑ i : Fin d,
          (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) := by
      funext x
      simp only [hsumSq_def, Finset.mul_sum]
    rw [h_eq]
    exact h_sum_int
  have h_indicator_int : Integrable (fun x : E => Ω''.indicator sumSq x)
      (volume : Measure E) := by
    refine h_eta_sq_sumSq_int.mono' ?_ ?_
    · refine AEStronglyMeasurable.indicator ?_ hΩ''_meas
      have h_per_i_aesm : ∀ i : Fin d, AEStronglyMeasurable
          (fun x : E => (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2)
          (volume : Measure E) := by
        intro i
        exact (aestronglyMeasurable_diffQuot (d := d) k h
          (hg_l2 i).aestronglyMeasurable).pow 2
      have h_sum_aesm : AEStronglyMeasurable
          (fun x : E => ∑ i : Fin d,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2)
          (volume : Measure E) := by
        have h_aux := Finset.aestronglyMeasurable_sum
          (Finset.univ : Finset (Fin d)) (fun i _ => h_per_i_aesm i)
        have h_eq : (∑ i ∈ (Finset.univ : Finset (Fin d)),
              fun x : E => (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) =
            (fun x : E => ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) := by
          funext x
          rw [Finset.sum_apply]
        rw [h_eq] at h_aux
        exact h_aux
      exact h_sum_aesm
    · refine Filter.Eventually.of_forall ?_
      intro x
      rw [Real.norm_eq_abs]
      have h_indicator_nn : 0 ≤ Ω''.indicator sumSq x :=
        Set.indicator_nonneg (fun y _ => h_sumSq_nn y) x
      rw [abs_of_nonneg h_indicator_nn]
      exact h_pointwise x
  have h_int_le : ∫ x, Ω''.indicator sumSq x ∂(volume : Measure E) ≤
      ∫ x, (η x)^2 * sumSq x ∂(volume : Measure E) :=
    integral_mono h_indicator_int h_eta_sq_sumSq_int h_pointwise
  have h_indicator_eq : ∫ x, Ω''.indicator sumSq x ∂(volume : Measure E) =
      ∫ x in Ω'', sumSq x ∂(volume : Measure E) :=
    MeasureTheory.integral_indicator hΩ''_meas
  rw [h_indicator_eq] at h_int_le
  have h_lam_half_nn : 0 ≤ B.lam / 2 := by linarith [B.ellipticity_pos]
  have h_step1 : (B.lam / 2) * ∫ x in Ω'', sumSq x ∂(volume : Measure E) ≤
      (B.lam / 2) * ∫ x, (η x)^2 * sumSq x ∂(volume : Measure E) :=
    mul_le_mul_of_nonneg_left h_int_le h_lam_half_nn
  exact h_step1.trans h_main

theorem nirenberg_master_inequality_after_young_nonsmooth
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
          ∂(volume : Measure E))
    (h_master_nonsmooth : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
              k h η u x ∂(volume : Measure E)|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        (B.lam / 2) * ∫ x, (η x)^2 *
            ∑ i : Fin d,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
          ∂(volume : Measure E) +
        C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  refine ⟨nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k,
    nirenbergMasterYoungConstant_nonneg (d := d) B hN hΩ'_compact k, ?_⟩
  intro h hh hh_le
  exact nirenberg_master_inequality_after_young_nonsmooth_quantitative
    (d := d) B hu_l2 hf_l2_local hg_l2 hη hη_support hη_range hN
    h_fderiv_eta hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω' k
    h_FK_diffQuot_u_bound h_v_test_sq_bound h_master_nonsmooth hh hh_le

theorem nirenberg_master_inequality_absorbed_nonsmooth
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
          ∂(volume : Measure E))
    (h_master_nonsmooth : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
              k h η u x ∂(volume : Measure E)|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      (B.lam / 2) * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  refine ⟨nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k,
    nirenbergMasterYoungConstant_nonneg (d := d) B hN hΩ'_compact k, ?_⟩
  intro h hh hh_le
  exact nirenberg_master_inequality_absorbed_nonsmooth_quantitative
    (d := d) B hu_l2 hf_l2_local hg_l2 hη hη_support hη_range hN
    h_fderiv_eta hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω' k
    h_FK_diffQuot_u_bound h_v_test_sq_bound h_master_nonsmooth hh hh_le

theorem nirenberg_diffQuot_g_localL2_bound
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' Ω'' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (hη_one_on_Ω'' : ∀ x ∈ Ω'', η x = 1)
    (hΩ''_meas : MeasurableSet Ω'')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
          ∂(volume : Measure E))
    (h_master_nonsmooth : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.nirenbergTestFunction
              k h η u x ∂(volume : Measure E)|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      (B.lam / 2) * ∫ x in Ω'',
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  refine ⟨nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k,
    nirenbergMasterYoungConstant_nonneg (d := d) B hN hΩ'_compact k, ?_⟩
  intro h hh hh_le
  exact nirenberg_diffQuot_g_localL2_bound_quantitative
    (d := d) B hu_l2 hf_l2_local hg_l2 hη hη_support hη_range hN
    h_fderiv_eta hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω'
    hη_one_on_Ω'' hΩ''_meas k
    h_FK_diffQuot_u_bound h_v_test_sq_bound h_master_nonsmooth hh hh_le

end DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality
