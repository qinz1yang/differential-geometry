module

public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.SubstitutionIdentity.Substitution
public import DifferentialGeometry.Analysis.Elliptic.Coercivity

public section

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.SubstitutionIdentity
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem principal_integrand_pointwise_decomposition
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (i j k : Fin d) {h : ℝ} (hh : h ≠ 0) (x : E) :
    DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => B.a y i j *
          ((fderiv ℝ u y) (EuclideanSpace.single i 1))) x *
      ((fderiv ℝ
          (fun y : E => η y ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y) x)
        (EuclideanSpace.single j 1)) =
      DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : E => B.a y i j) x * (η x)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x +
      2 * DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : E => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x +
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => B.a y i j) x * (η x)^2 *
        ((fderiv ℝ u x) (EuclideanSpace.single i 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x +
      2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((fderiv ℝ u x) (EuclideanSpace.single i 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x := by
  have h_first : DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => B.a y i j *
          ((fderiv ℝ u y) (EuclideanSpace.single i 1))) x =
      DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : E => B.a y i j) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x +
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => B.a y i j) x *
        ((fderiv ℝ u x) (EuclideanSpace.single i 1)) :=
    diffQuot_coeff_apply (d := d) k h
      (fun y : E => B.a y i j)
      (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x
  have h_second :
      ((fderiv ℝ
          (fun y : E => η y ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y) x)
        (EuclideanSpace.single j 1)) =
      2 * η x * ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x +
      η x ^ 2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x :=
    fderiv_eta_sq_times_diffQuot_apply (d := d) hη hu k j hh x
  rw [h_first, h_second]
  ring

omit [NeZero d] in
private lemma continuous_diffQuot_of_contDiff
    {v : E → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) (k : Fin d) (h : ℝ) :
    Continuous (DifferentialGeometry.Analysis.Sobolev.diffQuot k h v) := by
  by_cases hh : h = 0
  · subst hh
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_zero_h]
    exact continuous_const
  · exact (contDiff_diffQuot_of_contDiff (d := d) hv k hh).continuous

omit [NeZero d] in
private lemma continuous_translate_of_continuous
    {v : E → ℝ} (hv : Continuous v) (k : Fin d) (h : ℝ) :
    Continuous (DifferentialGeometry.Analysis.Sobolev.translate k h v) := by
  unfold DifferentialGeometry.Analysis.Sobolev.translate
  have h_translate_map :
      Continuous (fun y : E => y + h • EuclideanSpace.single k 1) :=
    continuous_id.add continuous_const
  exact hv.comp h_translate_map

omit [NeZero d] in
theorem nirenberg_principal_decomposition
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    ∑ i : Fin d, ∑ j : Fin d, ∫ x,
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => B.a y i j *
              ((fderiv ℝ u y) (EuclideanSpace.single i 1))) x *
          ((fderiv ℝ
              (fun y : E => η y ^ 2 *
                DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y) x)
            (EuclideanSpace.single j 1))
        ∂(volume : Measure E) =
      (∑ i : Fin d, ∑ j : Fin d, ∫ x,
          DifferentialGeometry.Analysis.Sobolev.translate k h
              (fun y : E => B.a y i j) x * (η x)^2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x
          ∂(volume : Measure E)) +
      (∑ i : Fin d, ∑ j : Fin d, ∫ x,
          2 * DifferentialGeometry.Analysis.Sobolev.translate k h
              (fun y : E => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
          ∂(volume : Measure E)) +
      (∑ i : Fin d, ∑ j : Fin d, ∫ x,
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : E => B.a y i j) x * (η x)^2 *
            ((fderiv ℝ u x) (EuclideanSpace.single i 1)) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x
          ∂(volume : Measure E)) +
      (∑ i : Fin d, ∑ j : Fin d, ∫ x,
          2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : E => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((fderiv ℝ u x) (EuclideanSpace.single i 1)) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
          ∂(volume : Measure E)) := by
  classical
  have hu_C1 : ContDiff ℝ 1 u := hu.of_le (by norm_cast)
  have hη_C1 : ContDiff ℝ 1 η := hη.of_le (by norm_cast)
  have h_eta_sq_support : HasCompactSupport (fun y : E => η y ^ 2) := by
    have heq : (fun y : E => η y ^ 2) = (fun y : E => η y * η y) := by
      funext y; ring
    rw [heq]
    exact hη_support.mul_right
  have h_pair : ∀ i j : Fin d, ∀ x : E,
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => B.a y i j *
              ((fderiv ℝ u y) (EuclideanSpace.single i 1))) x *
          ((fderiv ℝ
              (fun y : E => η y ^ 2 *
                DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y) x)
            (EuclideanSpace.single j 1)) =
        DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : E => B.a y i j) x * (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x +
        2 * DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : E => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x +
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => B.a y i j) x * (η x)^2 *
          ((fderiv ℝ u x) (EuclideanSpace.single i 1)) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x +
        2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((fderiv ℝ u x) (EuclideanSpace.single i 1)) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x := by
    intro i j x
    exact principal_integrand_pointwise_decomposition (d := d) B hu hη i j k hh x
  let T1 : Fin d → Fin d → E → ℝ := fun i j x =>
    DifferentialGeometry.Analysis.Sobolev.translate k h
        (fun y : E => B.a y i j) x * (η x)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x *
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x
  let T2 : Fin d → Fin d → E → ℝ := fun i j x =>
    2 * DifferentialGeometry.Analysis.Sobolev.translate k h
        (fun y : E => B.a y i j) x * (η x) *
      ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x *
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
  let T3 : Fin d → Fin d → E → ℝ := fun i j x =>
    DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => B.a y i j) x * (η x)^2 *
      ((fderiv ℝ u x) (EuclideanSpace.single i 1)) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x
  let T4 : Fin d → Fin d → E → ℝ := fun i j x =>
    2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => B.a y i j) x * (η x) *
      ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
      ((fderiv ℝ u x) (EuclideanSpace.single i 1)) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
  let LHSint : Fin d → Fin d → E → ℝ := fun i j x =>
    DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => B.a y i j *
          ((fderiv ℝ u y) (EuclideanSpace.single i 1))) x *
      ((fderiv ℝ
          (fun y : E => η y ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y) x)
        (EuclideanSpace.single j 1))
  have h_LHS_eq : ∀ i j : Fin d, ∀ x : E,
      LHSint i j x = T1 i j x + T2 i j x + T3 i j x + T4 i j x := h_pair
  have h_a_cont : ∀ i j : Fin d, Continuous (fun y : E => B.a y i j) :=
    fun i j => B.continuous_a i j
  have h_translate_a_cont : ∀ i j : Fin d,
      Continuous (DifferentialGeometry.Analysis.Sobolev.translate k h
        (fun y : E => B.a y i j)) :=
    fun i j => continuous_translate_of_continuous (d := d)
      (h_a_cont i j) k h
  have h_partial_u_cont : ∀ i : Fin d,
      Continuous (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
    fun i => (hu_C1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h_partial_η_cont : ∀ j : Fin d,
      Continuous (fun y : E => (fderiv ℝ η y) (EuclideanSpace.single j 1)) :=
    fun j => (hη_C1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h_diffQuot_partial_u_cont : ∀ i : Fin d,
      Continuous (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1))) := by
    intro i
    have h_smooth :
        ContDiff ℝ (⊤ : ℕ∞)
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) := by
      have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
        hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      have h_apply_smooth :
          ContDiff ℝ (⊤ : ℕ∞)
            (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) :=
        (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single i (1 : ℝ))).contDiff
      exact h_apply_smooth.comp h_fderiv_smooth
    exact continuous_diffQuot_of_contDiff (d := d) h_smooth k h
  have h_diffQuot_a_cont : ∀ i j : Fin d,
      Continuous (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => B.a y i j)) :=
    fun i j => continuous_diffQuot_of_contDiff (d := d) (B.smooth_a i j) k h
  have h_diffQuot_u_cont :
      Continuous (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u) :=
    continuous_diffQuot_of_contDiff (d := d) hu k h
  have hT1_cont : ∀ i j : Fin d, Continuous (T1 i j) := by
    intro i j
    refine ((((h_translate_a_cont i j).mul (hη.continuous.pow 2)).mul
      (h_diffQuot_partial_u_cont i)).mul
      (h_diffQuot_partial_u_cont j))
  have hT2_cont : ∀ i j : Fin d, Continuous (T2 i j) := by
    intro i j
    refine (((((continuous_const : Continuous (fun _ : E => (2 : ℝ))).mul
      (h_translate_a_cont i j)).mul hη.continuous).mul
      (h_partial_η_cont j)).mul (h_diffQuot_partial_u_cont i)).mul
      h_diffQuot_u_cont
  have hT3_cont : ∀ i j : Fin d, Continuous (T3 i j) := by
    intro i j
    refine ((((h_diffQuot_a_cont i j).mul (hη.continuous.pow 2)).mul
      (h_partial_u_cont i)).mul (h_diffQuot_partial_u_cont j))
  have hT4_cont : ∀ i j : Fin d, Continuous (T4 i j) := by
    intro i j
    refine (((((continuous_const : Continuous (fun _ : E => (2 : ℝ))).mul
      (h_diffQuot_a_cont i j)).mul hη.continuous).mul
      (h_partial_η_cont j)).mul (h_partial_u_cont i)).mul h_diffQuot_u_cont
  have hLHS_cont_via_eq : ∀ i j : Fin d, Continuous (LHSint i j) := by
    intro i j
    have heq_fun : LHSint i j = (fun x => T1 i j x + T2 i j x + T3 i j x + T4 i j x) := by
      funext x
      exact h_LHS_eq i j x
    rw [heq_fun]
    exact (((hT1_cont i j).add (hT2_cont i j)).add (hT3_cont i j)).add
      (hT4_cont i j)
  have hT1_support : ∀ i j : Fin d, HasCompactSupport (T1 i j) := by
    intro i j
    have h_factor_support : HasCompactSupport (fun x : E => (η x)^2) := h_eta_sq_support
    change HasCompactSupport (fun x : E =>
      DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : E => B.a y i j) x * (η x)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x)
    have h_step1 : HasCompactSupport (fun x : E =>
        DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : E => B.a y i j) x * (η x)^2) :=
      h_eta_sq_support.mul_left
    have h_step2 : HasCompactSupport (fun x : E =>
        DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : E => B.a y i j) x * (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x) :=
      h_step1.mul_right
    exact h_step2.mul_right
  have hT2_support : ∀ i j : Fin d, HasCompactSupport (T2 i j) := by
    intro i j
    change HasCompactSupport (fun x : E =>
      2 * DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : E => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)
    have h_step1 : HasCompactSupport (fun x : E =>
        2 * DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : E => B.a y i j) x * (η x)) := hη_support.mul_left
    have h_step2 : HasCompactSupport (fun x : E =>
        2 * DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : E => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1))) := h_step1.mul_right
    have h_step3 : HasCompactSupport (fun x : E =>
        2 * DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : E => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x) :=
      h_step2.mul_right
    exact h_step3.mul_right
  have hT3_support : ∀ i j : Fin d, HasCompactSupport (T3 i j) := by
    intro i j
    change HasCompactSupport (fun x : E =>
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => B.a y i j) x * (η x)^2 *
        ((fderiv ℝ u x) (EuclideanSpace.single i 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x)
    have h_step1 : HasCompactSupport (fun x : E =>
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => B.a y i j) x * (η x)^2) :=
      h_eta_sq_support.mul_left
    have h_step2 : HasCompactSupport (fun x : E =>
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => B.a y i j) x * (η x)^2 *
          ((fderiv ℝ u x) (EuclideanSpace.single i 1))) :=
      h_step1.mul_right
    exact h_step2.mul_right
  have hT4_support : ∀ i j : Fin d, HasCompactSupport (T4 i j) := by
    intro i j
    change HasCompactSupport (fun x : E =>
      2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((fderiv ℝ u x) (EuclideanSpace.single i 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)
    have h_step1 : HasCompactSupport (fun x : E =>
        2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => B.a y i j) x * (η x)) := hη_support.mul_left
    have h_step2 : HasCompactSupport (fun x : E =>
        2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1))) := h_step1.mul_right
    have h_step3 : HasCompactSupport (fun x : E =>
        2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((fderiv ℝ u x) (EuclideanSpace.single i 1))) :=
      h_step2.mul_right
    exact h_step3.mul_right
  have hLHS_support : ∀ i j : Fin d, HasCompactSupport (LHSint i j) := by
    intro i j
    have heq_fun : LHSint i j = (fun x => T1 i j x + T2 i j x + T3 i j x + T4 i j x) := by
      funext x
      exact h_LHS_eq i j x
    rw [heq_fun]
    exact (((hT1_support i j).add (hT2_support i j)).add (hT3_support i j)).add
      (hT4_support i j)
  have hT1_int : ∀ i j : Fin d, Integrable (T1 i j) volume := fun i j =>
    (hT1_cont i j).integrable_of_hasCompactSupport (hT1_support i j)
  have hT2_int : ∀ i j : Fin d, Integrable (T2 i j) volume := fun i j =>
    (hT2_cont i j).integrable_of_hasCompactSupport (hT2_support i j)
  have hT3_int : ∀ i j : Fin d, Integrable (T3 i j) volume := fun i j =>
    (hT3_cont i j).integrable_of_hasCompactSupport (hT3_support i j)
  have hT4_int : ∀ i j : Fin d, Integrable (T4 i j) volume := fun i j =>
    (hT4_cont i j).integrable_of_hasCompactSupport (hT4_support i j)
  have h_pair_int : ∀ i j : Fin d,
      ∫ x, LHSint i j x ∂(volume : Measure E) =
        ∫ x, T1 i j x ∂(volume : Measure E) +
        ∫ x, T2 i j x ∂(volume : Measure E) +
        ∫ x, T3 i j x ∂(volume : Measure E) +
        ∫ x, T4 i j x ∂(volume : Measure E) := by
    intro i j
    have heq_fun : LHSint i j = (fun x => T1 i j x + T2 i j x + T3 i j x + T4 i j x) := by
      funext x
      exact h_LHS_eq i j x
    rw [heq_fun]
    have h_step1 :
        ∫ x, T1 i j x + T2 i j x + T3 i j x + T4 i j x ∂(volume : Measure E) =
          (∫ x, T1 i j x + T2 i j x + T3 i j x ∂(volume : Measure E)) +
          ∫ x, T4 i j x ∂(volume : Measure E) :=
      integral_add ((hT1_int i j).add (hT2_int i j) |>.add (hT3_int i j))
        (hT4_int i j)
    have h_step2 :
        ∫ x, T1 i j x + T2 i j x + T3 i j x ∂(volume : Measure E) =
          (∫ x, T1 i j x + T2 i j x ∂(volume : Measure E)) +
          ∫ x, T3 i j x ∂(volume : Measure E) :=
      integral_add ((hT1_int i j).add (hT2_int i j)) (hT3_int i j)
    have h_step3 :
        ∫ x, T1 i j x + T2 i j x ∂(volume : Measure E) =
          (∫ x, T1 i j x ∂(volume : Measure E)) +
          ∫ x, T2 i j x ∂(volume : Measure E) :=
      integral_add (hT1_int i j) (hT2_int i j)
    rw [h_step1, h_step2, h_step3]
  rw [show (∑ i : Fin d, ∑ j : Fin d, ∫ x, LHSint i j x ∂(volume : Measure E)) =
      ∑ i : Fin d, ∑ j : Fin d, (∫ x, T1 i j x ∂(volume : Measure E) +
        ∫ x, T2 i j x ∂(volume : Measure E) +
        ∫ x, T3 i j x ∂(volume : Measure E) +
        ∫ x, T4 i j x ∂(volume : Measure E)) from ?_]
  · have h_split : ∀ i : Fin d,
        (∑ j : Fin d, (∫ x, T1 i j x ∂(volume : Measure E) +
            ∫ x, T2 i j x ∂(volume : Measure E) +
            ∫ x, T3 i j x ∂(volume : Measure E) +
            ∫ x, T4 i j x ∂(volume : Measure E))) =
          (∑ j : Fin d, ∫ x, T1 i j x ∂(volume : Measure E)) +
          (∑ j : Fin d, ∫ x, T2 i j x ∂(volume : Measure E)) +
          (∑ j : Fin d, ∫ x, T3 i j x ∂(volume : Measure E)) +
          (∑ j : Fin d, ∫ x, T4 i j x ∂(volume : Measure E)) := by
      intro i
      rw [show (fun j : Fin d => ∫ x, T1 i j x ∂(volume : Measure E) +
              ∫ x, T2 i j x ∂(volume : Measure E) +
              ∫ x, T3 i j x ∂(volume : Measure E) +
              ∫ x, T4 i j x ∂(volume : Measure E)) =
          (fun j : Fin d => (∫ x, T1 i j x ∂(volume : Measure E) +
              ∫ x, T2 i j x ∂(volume : Measure E) +
              ∫ x, T3 i j x ∂(volume : Measure E)) +
              ∫ x, T4 i j x ∂(volume : Measure E)) from rfl]
      rw [Finset.sum_add_distrib]
      rw [show (fun j : Fin d => ∫ x, T1 i j x ∂(volume : Measure E) +
              ∫ x, T2 i j x ∂(volume : Measure E) +
              ∫ x, T3 i j x ∂(volume : Measure E)) =
          (fun j : Fin d => (∫ x, T1 i j x ∂(volume : Measure E) +
              ∫ x, T2 i j x ∂(volume : Measure E)) +
              ∫ x, T3 i j x ∂(volume : Measure E)) from rfl]
      rw [Finset.sum_add_distrib]
      rw [Finset.sum_add_distrib]
    rw [show (fun i : Fin d => ∑ j : Fin d, (∫ x, T1 i j x ∂(volume : Measure E) +
            ∫ x, T2 i j x ∂(volume : Measure E) +
            ∫ x, T3 i j x ∂(volume : Measure E) +
            ∫ x, T4 i j x ∂(volume : Measure E))) =
        (fun i : Fin d => ((∑ j : Fin d, ∫ x, T1 i j x ∂(volume : Measure E)) +
            (∑ j : Fin d, ∫ x, T2 i j x ∂(volume : Measure E)) +
            (∑ j : Fin d, ∫ x, T3 i j x ∂(volume : Measure E)) +
            (∑ j : Fin d, ∫ x, T4 i j x ∂(volume : Measure E)))) from
        funext (fun i => h_split i)]
    rw [show (fun i : Fin d => (∑ j : Fin d, ∫ x, T1 i j x ∂(volume : Measure E)) +
            (∑ j : Fin d, ∫ x, T2 i j x ∂(volume : Measure E)) +
            (∑ j : Fin d, ∫ x, T3 i j x ∂(volume : Measure E)) +
            (∑ j : Fin d, ∫ x, T4 i j x ∂(volume : Measure E))) =
        (fun i : Fin d => ((∑ j : Fin d, ∫ x, T1 i j x ∂(volume : Measure E)) +
            (∑ j : Fin d, ∫ x, T2 i j x ∂(volume : Measure E)) +
            (∑ j : Fin d, ∫ x, T3 i j x ∂(volume : Measure E))) +
            (∑ j : Fin d, ∫ x, T4 i j x ∂(volume : Measure E))) from rfl]
    rw [Finset.sum_add_distrib]
    rw [show (fun i : Fin d => (∑ j : Fin d, ∫ x, T1 i j x ∂(volume : Measure E)) +
            (∑ j : Fin d, ∫ x, T2 i j x ∂(volume : Measure E)) +
            (∑ j : Fin d, ∫ x, T3 i j x ∂(volume : Measure E))) =
        (fun i : Fin d => ((∑ j : Fin d, ∫ x, T1 i j x ∂(volume : Measure E)) +
            (∑ j : Fin d, ∫ x, T2 i j x ∂(volume : Measure E))) +
            (∑ j : Fin d, ∫ x, T3 i j x ∂(volume : Measure E))) from rfl]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    exact h_pair_int i j

omit [NeZero d] in
theorem principal_term_ge_lambda_norm_sq
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (k : Fin d) {h : ℝ}
    (hh_support : Metric.cthickening |h| (tsupport η) ⊆ Ω) :
    B.lam * ∫ x, (η x)^2 * (∑ i : Fin d,
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x ^ 2)
      ∂(volume : Measure E) ≤
    ∑ i : Fin d, ∑ j : Fin d, ∫ x,
        DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : E => B.a y i j) x * (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x
        ∂(volume : Measure E) := by
  classical
  let g : Fin d → E → ℝ := fun i x =>
    DifferentialGeometry.Analysis.Sobolev.diffQuot k h
      (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x
  have h_smooth : ∀ i : Fin d,
      ContDiff ℝ (⊤ : ℕ∞)
        (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) := by
    intro i
    have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
      hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have h_apply_smooth :
        ContDiff ℝ (⊤ : ℕ∞)
          (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ))).contDiff
    exact h_apply_smooth.comp h_fderiv_smooth
  have hg_cont : ∀ i : Fin d, Continuous (g i) := by
    intro i
    exact continuous_diffQuot_of_contDiff (h_smooth i) k h
  have hA_cont : ∀ i j : Fin d,
      Continuous (fun x : E =>
        DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : E => B.a y i j) x) := by
    intro i j
    exact continuous_translate_of_continuous (B.continuous_a i j) k h
  have h_eta_sq_support : HasCompactSupport (fun y : E => η y ^ 2) := by
    have heq : (fun y : E => η y ^ 2) = (fun y : E => η y * η y) := by
      funext y; ring
    rw [heq]
    exact hη_support.mul_right
  have hint : ∀ i j, Integrable (fun x =>
      DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : E => B.a y i j) x *
        η x ^ 2 * g i x * g j x) volume := by
    intro i j
    have hcont : Continuous (fun x : E =>
        DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : E => B.a y i j) x *
          η x ^ 2 * g i x * g j x) :=
      (((hA_cont i j).mul (hη.continuous.pow 2)).mul (hg_cont i)).mul (hg_cont j)
    have hsupp : HasCompactSupport (fun x : E =>
        DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : E => B.a y i j) x *
          η x ^ 2 * g i x * g j x) :=
      h_eta_sq_support.mul_left.mul_right.mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp
  refine DifferentialGeometry.Analysis.Elliptic.integral_sq_mul_le_integral_matrix_quadratic_of_coercive
    (Ω := tsupport η) (η := η)
    (A := fun x i j =>
      DifferentialGeometry.Analysis.Sobolev.translate k h
        (fun y : E => B.a y i j) x)
    (g := g) (hlam := B.ellipticity_pos) (hA := ?_)
    (hη_supp := fun x hx => hx) (hint := ?_)
  · intro x hx ξ
    have hx_translate : x + h • EuclideanSpace.single k 1 ∈ Ω := by
      apply hh_support
      apply closedBall_subset_cthickening hx |h|
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
      simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, le_refl]
    exact B.coercive (x + h • EuclideanSpace.single k 1) hx_translate ξ
  · exact hint

omit [NeZero d] in
theorem nirenberg_master_inequality
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ}
    (h_weak : B.IsSmoothWeakSolution u f)
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    (hh_support : Metric.cthickening |h| (tsupport η) ⊆ Ω) :
    B.lam * ∫ x, (η x)^2 * (∑ i : Fin d,
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x ^ 2)
      ∂(volume : Measure E) ≤
      |∑ i : Fin d, ∑ j : Fin d, ∫ x,
          2 * DifferentialGeometry.Analysis.Sobolev.translate k h
              (fun y : E => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
          ∂(volume : Measure E)| +
      |∑ i : Fin d, ∑ j : Fin d, ∫ x,
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : E => B.a y i j) x * (η x)^2 *
            ((fderiv ℝ u x) (EuclideanSpace.single i 1)) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x
          ∂(volume : Measure E)| +
      |∑ i : Fin d, ∑ j : Fin d, ∫ x,
          2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : E => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((fderiv ℝ u x) (EuclideanSpace.single i 1)) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
          ∂(volume : Measure E)| +
      |∫ x in Ω, f x * nirenbergTestFunction k h η u x| +
      |∫ x in Ω, B.c x * u x * nirenbergTestFunction k h η u x| := by
  classical
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := h_weak.1
  have h_sub :=
    nirenberg_substitution_identity (d := d) B h_weak hη hη_support k hh hh_support
  set S : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x,
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => B.a y i j *
            ((fderiv ℝ u y) (EuclideanSpace.single i 1))) x *
        ((fderiv ℝ
            (fun y : E => η y ^ 2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y) x)
          (EuclideanSpace.single j 1))
      ∂(volume : Measure E) with hS_def
  set Q : ℝ := ∫ x in Ω, B.c x * u x * nirenbergTestFunction k h η u x
    with hQ_def
  set R : ℝ := ∫ x in Ω, f x * nirenbergTestFunction k h η u x
    with hR_def
  have h_sub_S : -S + Q = R := h_sub
  set P : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x,
      DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : E => B.a y i j) x * (η x)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x
    ∂(volume : Measure E) with hP_def
  set C1 : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x,
      2 * DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : E => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
    ∂(volume : Measure E) with hC1_def
  set C2 : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x,
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => B.a y i j) x * (η x)^2 *
        ((fderiv ℝ u x) (EuclideanSpace.single i 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single j 1)) x
    ∂(volume : Measure E) with hC2_def
  set C3 : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x,
      2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((fderiv ℝ u x) (EuclideanSpace.single i 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
    ∂(volume : Measure E) with hC3_def
  have h_decomp : S = P + C1 + C2 + C3 :=
    nirenberg_principal_decomposition (d := d) B hu hη hη_support k hh
  set L : ℝ := B.lam * ∫ x, (η x)^2 * (∑ i : Fin d,
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x ^ 2)
    ∂(volume : Measure E) with hL_def
  have h_coerc : L ≤ P :=
    principal_term_ge_lambda_norm_sq (d := d) B hu hη hη_support k hh_support
  have h_S_eq : S = Q - R := by
    have := h_sub_S
    linarith
  have h_P_eq : P = S - C1 - C2 - C3 := by
    have := h_decomp
    linarith
  have h_chain : L ≤ -C1 - C2 - C3 - R + Q := by
    have hP : P = -C1 - C2 - C3 - R + Q := by
      rw [h_P_eq, h_S_eq]; ring
    rw [hP] at h_coerc
    exact h_coerc
  have h_abs : -C1 - C2 - C3 - R + Q ≤
      |C1| + |C2| + |C3| + |R| + |Q| := by
    have h1 : -C1 ≤ |C1| := by
      have h := neg_abs_le C1
      linarith [abs_nonneg C1]
    have h2 : -C2 ≤ |C2| := by
      have h := neg_abs_le C2
      linarith [abs_nonneg C2]
    have h3 : -C3 ≤ |C3| := by
      have h := neg_abs_le C3
      linarith [abs_nonneg C3]
    have h4 : -R ≤ |R| := by
      have h := neg_abs_le R
      linarith [abs_nonneg R]
    have h5 : Q ≤ |Q| := le_abs_self Q
    linarith
  exact h_chain.trans h_abs

end DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality
