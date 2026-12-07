module

public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.MasterInequality.MasterInequalityNonSmooth

public section

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBounds
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
  RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergSubstitutionNonSmooth

variable {d : ℕ} [NeZero d]

local notation "EuclN" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma ellipticity_sum
    {Ω : Set EuclN} (B : SmoothEllipticBilinearForm d Ω)
    (y : EuclN) (hy : y ∈ Ω) (V : Fin d → ℝ) :
    B.lam * ∑ i : Fin d, (V i)^2 ≤
      ∑ i : Fin d, ∑ j : Fin d, B.a y i j * V i * V j := by
  classical
  set ξ : EuclN := WithLp.toLp 2 V with hξ_def
  have hξ_ofLp : ξ.ofLp = V := by
    change (WithLp.toLp 2 V : EuclN).ofLp = V
    rfl
  have hξ_norm_sq : ‖ξ‖ ^ 2 = ∑ i : Fin d, (V i)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl ?_
    intro i _
    change ‖(WithLp.toLp 2 V : EuclN) i‖ ^ 2 = _
    rw [show (WithLp.toLp 2 V : EuclN) i = V i from rfl, Real.norm_eq_abs, sq_abs]
  have hcoer : B.lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, DeGiorgi.matMulE (B.a y) ξ⟫_ℝ :=
    B.coercive y hy ξ
  have h_inner :
      ⟪ξ, DeGiorgi.matMulE (B.a y) ξ⟫_ℝ =
        ∑ i : Fin d, ∑ j : Fin d, B.a y i j * V i * V j := by
    have hmat_ofLp : (DeGiorgi.matMulE (B.a y) ξ).ofLp = (B.a y).mulVec V := by
      rw [DeGiorgi.matMulE_ofLp, hξ_ofLp]
    change (DeGiorgi.matMulE (B.a y) ξ).ofLp ⬝ᵥ star ξ.ofLp = _
    rw [hmat_ofLp, hξ_ofLp]
    have hstarV : (star V : Fin d → ℝ) = V := by funext i; simp
    rw [hstarV]
    change ∑ i : Fin d, (B.a y).mulVec V i * V i = _
    refine Finset.sum_congr rfl ?_
    intro i _
    change (∑ j : Fin d, B.a y i j * V j) * V i = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [h_inner] at hcoer
  rw [← hξ_norm_sq]
  exact hcoer

omit [NeZero d] in
theorem principal_term_ge_lambda_norm_sq_nonsmooth
    {Ω : Set EuclN} (B : SmoothEllipticBilinearForm d Ω)
    {g : Fin d → EuclN → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure EuclN))
    {η : EuclN → ℝ} (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_support : HasCompactSupport η)
    {Ω' : Set EuclN}
    (hΩ'_in_Ω : closure Ω' ⊆ Ω)
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) {h : ℝ} (hh_le : |h| ≤ R₀) :
    B.lam *
      ∫ x, (η x)^2 *
        ∑ i : Fin d, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2
        ∂(volume : Measure EuclN)
    ≤ ∫ x, ∑ i : Fin d, ∑ j : Fin d,
        (DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j)) x *
        (η x)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
      ∂(volume : Measure EuclN) := by
  have hmain :=
    DifferentialGeometry.Analysis.Elliptic.integral_translate_mul_diffQuot_self_ge
      (Ω := closure Ω') isClosed_closure.measurableSet
      (fun i => (hg_l2 i).mono_measure Measure.restrict_le_self)
      (fun i j => (B.continuous_a i j).continuousOn)
      (fun y hy ξ => ellipticity_sum B y (hΩ'_in_Ω hy) ξ)
      hη_smooth.continuous hη_support k h
      ((hh_support_in_Ω' hh_le).trans subset_closure)
  have hη2_support : HasCompactSupport (fun x : EuclN => η x ^ 2) := by
    have heq : (fun x : EuclN => η x ^ 2) = fun x => η x * η x := by
      funext x; ring
    rw [heq]
    exact hη_support.mul_right
  have hcoef : ∀ i j : Fin d, MemLp (fun x : EuclN =>
      DifferentialGeometry.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j) x * η x ^ 2) ∞ volume := by
    intro i j
    have htrans : Continuous (fun x : EuclN =>
        DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j) x) := by
      unfold DifferentialGeometry.Analysis.Sobolev.translate
      exact (B.continuous_a i j).comp (continuous_id.add continuous_const)
    have hcont : Continuous (fun x : EuclN =>
        DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j) x * η x ^ 2) :=
      htrans.mul (hη_smooth.continuous.pow 2)
    exact hcont.memLp_of_hasCompactSupport hη2_support.mul_left
  have hdq : ∀ i : Fin d, MemLp
      (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i)) 2 volume :=
    fun i => memLp_diffQuot_two k h (hg_l2 i)
  have hint : ∀ i j : Fin d, Integrable (fun x : EuclN =>
      DifferentialGeometry.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j) x * η x ^ 2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x) volume := by
    intro i j
    exact ((hcoef i j).fun_mul (r := 2) (hdq i)).integrable_mul (hdq j)
  calc
    B.lam *
        ∫ x, (η x)^2 *
          ∑ i : Fin d, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2
          ∂(volume : Measure EuclN)
        ≤ ∑ i : Fin d, ∑ j : Fin d, ∫ x,
            DifferentialGeometry.Analysis.Sobolev.translate k h
              (fun y : EuclN => B.a y i j) x * (η x)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
          ∂(volume : Measure EuclN) := hmain
    _ = ∫ x, ∑ i : Fin d, ∑ j : Fin d,
          DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j) x * (η x)^2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
        ∂(volume : Measure EuclN) := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [integral_finsetSum _ (fun j _ => hint i j)]

theorem nirenberg_master_inequality_nonsmooth
    {Ω : Set EuclN} (B : SmoothEllipticBilinearForm d Ω)
    {u f : EuclN → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure EuclN))
    (hf_l2_local : ∀ {Ω' : Set EuclN}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → EuclN → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure EuclN))
    {η : EuclN → ℝ} (hη : ContDiff ℝ ⊤ η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : EuclN, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set EuclN} (hΩ' : IsOpen Ω') (hΩ'_compact : IsCompact (closure Ω'))
    (hΩ'_closure : closure Ω' ⊆ Ω)
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
        ∂(volume : Measure EuclN) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure EuclN))
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure EuclN) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure EuclN) +
        2 * ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
          ∂(volume : Measure EuclN))
    (h_substitution_identity : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω →
      ∫ x, (∑ i : Fin d, ∑ j : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x *
          (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x)
        ∂(volume : Measure EuclN)
      + ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
          (DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x *
          (η x) * ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
        ∂(volume : Measure EuclN)
      + ∑ i : Fin d, ∑ j : Fin d, ∫ x,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : EuclN => B.a y i j)) x *
          (η x)^2 * (g i x) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
        ∂(volume : Measure EuclN)
      + ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : EuclN => B.a y i j)) x *
          (η x) * ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          (g i x) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
        ∂(volume : Measure EuclN)
      + ∫ x, B.c x * u x *
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u) x
        ∂(volume : Measure EuclN)
      = ∫ x, f x *
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u) x
        ∂(volume : Measure EuclN)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 * ∑ i : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2
          ∂(volume : Measure EuclN)
      ≤ B.lam / 2 * ∫ x, (η x)^2 * ∑ i : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2
          ∂(volume : Measure EuclN)
      + C * (∫ x in Ω', ∑ i : Fin d, (g i x)^2 ∂(volume : Measure EuclN)
            + ∫ x in Ω', (u x)^2 ∂(volume : Measure EuclN)
            + ∫ x in Ω', (f x)^2 ∂(volume : Measure EuclN)) := by
  classical
  have hη_top : ContDiff ℝ (⊤ : ℕ∞) η := hη.of_le (by exact_mod_cast le_top)
  have h_master_nonsmooth : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d,
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure EuclN) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure EuclN)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : EuclN => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure EuclN)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure EuclN)| +
        |∫ x in Ω, f x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x ∂(volume : Measure EuclN)| := by
    intro h hh hh_le
    have h_thick : Metric.cthickening |h| (tsupport η) ⊆ Ω :=
      (hh_support_in_Ω' hh_le).trans (subset_closure.trans hΩ'_closure)
    have h_sub := h_substitution_identity hh hh_le h_thick
    have h_principal := principal_term_ge_lambda_norm_sq_nonsmooth (d := d)
      B hg_l2 hη_top hη_support hΩ'_closure hh_support_in_Ω' k hh_le
    set I : ℝ := ∫ x, (η x)^2 *
        ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure EuclN) with hI_def
    set P : ℝ := ∫ x, (∑ i : Fin d, ∑ j : Fin d,
        (DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j)) x *
        (η x)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x)
      ∂(volume : Measure EuclN) with hP_def
    set C1 : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
        (DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j)) x *
        (η x) * ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
      ∂(volume : Measure EuclN) with hC1_def
    set C2 : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x,
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : EuclN => B.a y i j)) x *
        (η x)^2 * (g i x) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
      ∂(volume : Measure EuclN) with hC2_def
    set C3 : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : EuclN => B.a y i j)) x *
        (η x) * ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        (g i x) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
      ∂(volume : Measure EuclN) with hC3_def
    set Q : ℝ := ∫ x, B.c x * u x *
        (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          k h η u) x
      ∂(volume : Measure EuclN) with hQ_def
    set R : ℝ := ∫ x, f x *
        (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          k h η u) x
      ∂(volume : Measure EuclN) with hR_def
    have h_sub_eq : P + C1 + C2 + C3 + Q = R := h_sub
    have h_principal_le : B.lam * I ≤ P := h_principal
    have hP_alt : P = R - C1 - C2 - C3 - Q := by linarith
    rw [hP_alt] at h_principal_le
    have h_v_support : tsupport
        (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          k h η u) ⊆ Ω :=
      ((tsupport_nirenbergTestFunction_subset
        (d := d) η u k h)).trans h_thick
    have h_Q_to_Ω :
        ∫ x, B.c x * u x *
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u) x ∂(volume : Measure EuclN) =
          ∫ x in Ω, B.c x * u x *
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u) x ∂(volume : Measure EuclN) := by
      have h_zero_compl : ∀ x ∉ Ω,
          B.c x * u x *
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u) x = 0 := by
        intro x hx
        have hx_not :
            x ∉ tsupport
              (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
                k h η u) := fun hin => hx (h_v_support hin)
        have h_zero :
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u) x = 0 := image_eq_zero_of_notMem_tsupport hx_not
        rw [h_zero]; ring
      have h_eq_int :
          ∫ x in Ω, B.c x * u x *
              (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
                k h η u) x ∂(volume : Measure EuclN) =
            ∫ x, B.c x * u x *
              (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
                k h η u) x ∂(volume : Measure EuclN) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (μ := (volume : Measure EuclN)) (s := Ω)
          (f := fun x => B.c x * u x *
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u) x) h_zero_compl
      exact h_eq_int.symm
    have h_R_to_Ω :
        ∫ x, f x *
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u) x ∂(volume : Measure EuclN) =
          ∫ x in Ω, f x *
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u) x ∂(volume : Measure EuclN) := by
      have h_zero_compl : ∀ x ∉ Ω,
          f x *
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u) x = 0 := by
        intro x hx
        have hx_not :
            x ∉ tsupport
              (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
                k h η u) := fun hin => hx (h_v_support hin)
        have h_zero :
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u) x = 0 := image_eq_zero_of_notMem_tsupport hx_not
        rw [h_zero]; ring
      have h_eq_int :
          ∫ x in Ω, f x *
              (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
                k h η u) x ∂(volume : Measure EuclN) =
            ∫ x, f x *
              (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
                k h η u) x ∂(volume : Measure EuclN) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (μ := (volume : Measure EuclN)) (s := Ω)
          (f := fun x => f x *
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u) x) h_zero_compl
      exact h_eq_int.symm
    have h_triangle : R - C1 - C2 - C3 - Q ≤ |R| + |C1| + |C2| + |C3| + |Q| := by
      have h1 : R ≤ |R| := le_abs_self R
      have h2 : -C1 ≤ |C1| := by
        have h := neg_abs_le C1
        linarith [abs_nonneg C1]
      have h3 : -C2 ≤ |C2| := by
        have h := neg_abs_le C2
        linarith [abs_nonneg C2]
      have h4 : -C3 ≤ |C3| := by
        have h := neg_abs_le C3
        linarith [abs_nonneg C3]
      have h5 : -Q ≤ |Q| := by
        have h := neg_abs_le Q
        linarith [abs_nonneg Q]
      linarith
    have h_Q_abs_eq : |Q| = |∫ x in Ω, B.c x * u x *
        (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          k h η u) x ∂(volume : Measure EuclN)| := by
      rw [hQ_def, h_Q_to_Ω]
    have h_R_abs_eq : |R| = |∫ x in Ω, f x *
        (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          k h η u) x| := by
      rw [hR_def, h_R_to_Ω]
    have h_combine : B.lam * I ≤ |C1| + |C2| + |C3| + |R| + |Q| := by
      have h_step := h_principal_le.trans h_triangle
      linarith
    rw [hI_def] at h_combine
    have h_combine_final : B.lam * ∫ x, (η x)^2 *
        ∑ i : Fin d,
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure EuclN) ≤
        |C1| + |C2| + |C3| +
        |∫ x in Ω, f x *
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x| +
        |∫ x in Ω, B.c x * u x *
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x ∂(volume : Measure EuclN)| := by
      rw [← h_R_abs_eq, ← h_Q_abs_eq]
      exact h_combine
    exact h_combine_final
  exact nirenberg_master_inequality_after_young_nonsmooth (d := d) B hu_l2
    hf_l2_local hg_l2 hη_top hη_support hη_range hN h_fderiv_eta
    hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω' k
    h_FK_diffQuot_u_bound h_v_test_sq_bound
    h_master_nonsmooth

end DifferentialGeometry.Analysis.Sobolev.NirenbergSubstitutionNonSmooth
