module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import DifferentialGeometry.Analysis.Complex.CauchyTransform.BoundedData
public import DifferentialGeometry.Analysis.Complex.CauchyTransform.BoundedFixedPoint
public import DifferentialGeometry.Analysis.Complex.CauchyTransform.WeakEquation

public section

section

set_option autoImplicit false

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem integrable_and_weak_equation_diskCauchyIntegral
    {a : ℂ} {R : ℝ} (f : closedBall a R → F)
    (hf : AEStronglyMeasurable f (volume.comap ((↑) : closedBall a R → ℂ)))
    {B : ℝ}
    (hbound : ∀ᵐ w : closedBall a R ∂(volume.comap ((↑) : closedBall a R → ℂ)), ‖f w‖ ≤ B)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball a R) :
    Integrable (fun z : ℂ =>
      (((fderiv ℝ φ z (1 : ℂ) : ℂ) + Complex.I * (fderiv ℝ φ z Complex.I : ℂ)) / 2) •
        diskCauchyIntegral f z) ∧
    (∫ z : ℂ,
      (((fderiv ℝ φ z (1 : ℂ) : ℂ) + Complex.I * (fderiv ℝ φ z Complex.I : ℂ)) / 2) •
        diskCauchyIntegral f z) =
      -(∫ w : closedBall a R, (φ (w : ℂ) : ℂ) • f w
        ∂(volume.comap ((↑) : closedBall a R → ℂ))) := by
  let μ : Measure (closedBall a R) := volume.comap ((↑) : closedBall a R → ℂ)
  have : IsFiniteMeasureOnCompacts μ :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet)
  let D (z : ℂ) : ℂ :=
    ((fderiv ℝ φ z (1 : ℂ) : ℂ) + Complex.I * (fderiv ℝ φ z Complex.I : ℂ)) / 2
  let J (w : closedBall a R) (z : ℂ) : F :=
    (D z * ((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹) • f w
  have hscalar : Integrable (fun q : closedBall a R × ℂ =>
      D q.2 * ((Real.pi : ℂ) * (q.2 - (q.1 : ℂ)))⁻¹) (μ.prod volume) :=
    integrable_joint_cauchyKernel_mul_realTestDbar hφ hc hs
  have hj : Integrable (Function.uncurry J) (μ.prod volume) := by
    apply (hscalar.norm.mul_const B).mono'
      (hscalar.aestronglyMeasurable.smul hf.comp_fst)
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ)
      (ν := (volume : Measure ℂ))).ae hbound] with q hq
    simp only [Pi.smul_apply', norm_smul]
    exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
  have hinner (z : ℂ) : (∫ w : closedBall a R, J w z ∂μ) =
      D z • diskCauchyIntegral f z := by
    calc
      _ = ∫ w : closedBall a R,
          D z • ((Real.pi : ℂ)⁻¹ • ((z - (w : ℂ))⁻¹ • f w)) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun w => by
          simp only [J, mul_inv_rev, smul_smul]
          congr 1
          ring
      _ = _ := by rw [integral_smul, integral_smul]; rfl
  have houter (w : closedBall a R) : (∫ z : ℂ, J w z) = -(φ (w : ℂ) : ℂ) • f w := by
    have h := (integrable_and_integral_cauchyKernel_mul_realTestDbar hφ hc (w : ℂ)).2
    calc
      _ = (∫ z : ℂ, ((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹ * D z) • f w := by
        simp only [J, mul_comm (D _), integral_smul_const]
      _ = _ := by rw [show (∫ z : ℂ, ((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹ * D z) =
        -(φ (w : ℂ) : ℂ) from h]
  refine ⟨hj.integral_prod_right.congr (Eventually.of_forall hinner), ?_⟩
  change (∫ z : ℂ, D z • diskCauchyIntegral f z) = _
  calc
    _ = ∫ z : ℂ, ∫ w : closedBall a R, J w z ∂μ :=
      integral_congr_ae (Eventually.of_forall fun z => (hinner z).symm)
    _ = ∫ w : closedBall a R, (∫ z : ℂ, J w z) ∂μ := (integral_integral_swap hj).symm
    _ = ∫ w : closedBall a R, -(φ (w : ℂ) : ℂ) • f w ∂μ :=
      integral_congr_ae (Eventually.of_forall houter)
    _ = _ := by simp only [neg_smul, integral_neg, μ]

end DifferentialGeometry.Analysis

end

end

set_option autoImplicit false
noncomputable section

open Set Filter Metric MeasureTheory DifferentialGeometry.Analysis
open scoped Topology ContDiff

namespace DiskRegularity

private theorem integrable_and_integral_realTestDbar_eq_zero
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (fun z : ℂ =>
      ((fderiv ℝ φ z (1 : ℂ) : ℂ) + Complex.I * (fderiv ℝ φ z Complex.I : ℂ)) / 2) ∧
    (∫ z : ℂ,
      ((fderiv ℝ φ z (1 : ℂ) : ℂ) + Complex.I * (fderiv ℝ φ z Complex.I : ℂ)) / 2) = 0 := by
  have hi (v : ℂ) : Integrable (fun z : ℂ => fderiv ℝ φ z v) :=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hz (v : ℂ) : (∫ z : ℂ, fderiv ℝ φ z v) = 0 := by
    have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ : ℂ => (1 : ℝ)) (g := φ) (v := v)
      (by simp)
      (by simpa using hi v)
      (by simpa using hφ.continuous.integrable_of_hasCompactSupport hc)
      (fun _ _ => differentiableAt_const _)
      (fun z _ => (hφ.differentiable one_ne_zero) z)
    simpa using hh
  have hi1 : Integrable (fun z : ℂ => (fderiv ℝ φ z (1 : ℂ) : ℂ)) := (hi 1).ofReal
  have hiI : Integrable (fun z : ℂ => (fderiv ℝ φ z Complex.I : ℂ)) := (hi Complex.I).ofReal
  refine ⟨(hi1.add (hiI.const_mul Complex.I)).div_const 2, ?_⟩
  rw [integral_div, integral_add hi1 (hiI.const_mul Complex.I), integral_const_mul]
  simp only [integral_complex_ofReal, hz, Complex.ofReal_zero, mul_zero, add_zero, zero_div]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem bounded_measurable_unit_gauge_with_weak_equation
    (a : ℂ) (R : ℝ) (hR : 0 < R)
    (A : closedBall a R → V →L[ℂ] V)
    (hA : AEStronglyMeasurable A (volume.comap ((↑) : closedBall a R → ℂ)))
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ᵐ w : closedBall a R ∂(volume.comap ((↑) : closedBall a R → ℂ)),
      ‖A w‖ ≤ B)
    (hk : 4 * R * B < 1 / 2) :
    ∃ P : C(closedBall a R, V →L[ℂ] V),
      P = 1 + DifferentialGeometry.Analysis.Complex.CauchyTransform.boundedCoefficientCauchyTransform hR A hA hB hbound P ∧
      ‖P - 1‖ ≤ (4 * R * B) / (1 - 4 * R * B) ∧
      (∀ z : closedBall a R, IsUnit (P z)) ∧
      (let P₀ : ℂ → V →L[ℂ] V := fun z =>
        1 + diskCauchyIntegral (fun w => A w * P w) z
       (∀ z : closedBall a R, P₀ z = P z) ∧
       (∀ z ∈ closedBall a R, IsUnit (P₀ z)) ∧
       ∀ (φ : ℂ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
         tsupport φ ⊆ ball a R →
         Integrable (fun z : ℂ =>
           (((fderiv ℝ φ z (1 : ℂ) : ℂ) + Complex.I * (fderiv ℝ φ z Complex.I : ℂ)) / 2) •
             P₀ z) ∧
         (∫ z : ℂ,
           (((fderiv ℝ φ z (1 : ℂ) : ℂ) + Complex.I * (fderiv ℝ φ z Complex.I : ℂ)) / 2) •
             P₀ z) =
           -(∫ w : closedBall a R, (φ (w : ℂ) : ℂ) • (A w * P w)
             ∂(volume.comap ((↑) : closedBall a R → ℂ)))) := by
  obtain ⟨P, hP, hnear, hunit, hintegral⟩ :=
    DifferentialGeometry.Analysis.Complex.CauchyTransform.exists_unit_bounded_integral_fixedPoint a R hR A hA B hB hbound hk
  refine ⟨P, hP, hnear, hunit, ?_⟩
  dsimp only
  refine ⟨fun z => (hintegral z).symm, ?_, ?_⟩
  · intro z hz
    exact (congrArg (fun T : V →L[ℂ] V => IsUnit T)
      (hintegral ⟨z, hz⟩)).mp (hunit ⟨z, hz⟩)
  · intro φ hφ hc hs
    have hprod : ∀ᵐ w : closedBall a R ∂(volume.comap ((↑) : closedBall a R → ℂ)),
        ‖A w * P w‖ ≤ B * ‖P‖ := by
      filter_upwards [hbound] with w hw
      exact (norm_mul_le _ _).trans
        (mul_le_mul hw (P.norm_coe_le_norm w) (norm_nonneg _) hB)
    obtain ⟨hCi, hC⟩ := integrable_and_weak_equation_diskCauchyIntegral
      (fun w => A w * P w)
      (hA.mul P.continuous.stronglyMeasurable.aestronglyMeasurable) hprod hφ hc hs
    obtain ⟨hDi, hDzero⟩ := integrable_and_integral_realTestDbar_eq_zero hφ hc
    let D (z : ℂ) : ℂ :=
      ((fderiv ℝ φ z (1 : ℂ) : ℂ) + Complex.I * (fderiv ℝ φ z Complex.I : ℂ)) / 2
    have hconst : Integrable (fun z : ℂ => D z • (1 : V →L[ℂ] V)) := hDi.smul_const 1
    constructor
    · apply (hconst.add hCi).congr
      exact Eventually.of_forall fun z =>
        (smul_add (D z) 1 (diskCauchyIntegral (fun w => A w * P w) z)).symm
    · change (∫ z : ℂ, D z • (1 + diskCauchyIntegral (fun w => A w * P w) z)) = _
      simp_rw [smul_add]
      rw [integral_add hconst hCi, integral_smul_const, hDzero, zero_smul, zero_add]
      exact hC

end DiskRegularity
