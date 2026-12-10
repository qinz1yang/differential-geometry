module

public import DifferentialGeometry.Analysis.Integration.Periodic
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def curveArcSpeed (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (x : ℝ) : ℝ :=
  Real.sqrt (g.inner (γ x) (mfderiv 𝓘(ℝ, ℝ) I γ x (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ x (1 : ℝ)))

def curveArcUnitTangent (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (x : ℝ) :
    TangentSpace I (γ x) :=
  (curveArcSpeed g γ x)⁻¹ • mfderiv 𝓘(ℝ, ℝ) I γ x (1 : ℝ)

def curveArcCurvatureVector (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (x : ℝ) :
    TangentSpace I (γ x) :=
  (curveArcSpeed g γ x)⁻¹ • covDerivAlong g γ (curveArcUnitTangent g γ) x

def curveArcCurvatureSq (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (x : ℝ) : ℝ :=
  g.inner (γ x) (curveArcCurvatureVector g γ x) (curveArcCurvatureVector g γ x)

def curveArcCurvature (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (x : ℝ) : ℝ :=
  Real.sqrt (curveArcCurvatureSq g γ x)

def arcLength (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (p q : ℝ) : ℝ :=
  ∫ x in p..q, curveArcSpeed g γ x

def arcTotalCurvature (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (p q : ℝ) : ℝ :=
  ∫ x in p..q, curveArcCurvature g γ x * curveArcSpeed g γ x

def arcEnergy (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (p q : ℝ) : ℝ :=
  ∫ x in p..q, curveArcCurvatureSq g γ x * curveArcSpeed g γ x

def energy (g : SmoothRiemannianMetric I M) (γ : ℝ → M) : ℝ :=
  ∫ x in (0 : ℝ)..1, curveArcCurvatureSq g γ x * curveArcSpeed g γ x

omit [FiniteDimensional ℝ E] in
theorem curveArcSpeed_nonneg (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (x : ℝ) :
    0 ≤ curveArcSpeed g γ x :=
  Real.sqrt_nonneg _

theorem curveArcCurvatureSq_nonneg (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (x : ℝ) :
    0 ≤ curveArcCurvatureSq g γ x := by
  simpa only [curveArcCurvatureSq] using
    DifferentialGeometry.metric_inner_self_nonneg (I := I) (M := M) g (γ x) (curveArcCurvatureVector g γ x)

theorem curveArcCurvature_sq (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (x : ℝ) :
    curveArcCurvature g γ x ^ 2 = curveArcCurvatureSq g γ x :=
  Real.sq_sqrt (curveArcCurvatureSq_nonneg g γ x)

theorem intervalIntegral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume p q)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume p q)
    (hfg : IntervalIntegrable (fun x => f x * g x) volume p q) :
    (∫ x in p..q, f x * g x) ≤ Real.sqrt ((∫ x in p..q, f x ^ 2) * (∫ x in p..q, g x ^ 2)) := by
  let μ : Measure ℝ := volume.restrict (Ioc p q)
  let F : ℝ → ℝ := fun x => Real.sqrt (f x ^ 2)
  let G : ℝ → ℝ := fun x => Real.sqrt (g x ^ 2)
  have hf2' : Integrable (fun x => f x ^ 2) μ := hf2.1
  have hg2' : Integrable (fun x => g x ^ 2) μ := hg2.1
  have hfg' : Integrable (fun x => f x * g x) μ := hfg.1
  have hF_meas : AEStronglyMeasurable F μ :=
    hf2'.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable
  have hG_meas : AEStronglyMeasurable G μ :=
    hg2'.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable
  have hF_sq : Integrable (fun x => F x ^ 2) μ :=
    hf2'.congr (Filter.Eventually.of_forall fun x => by
      simp only [F, Real.sq_sqrt (sq_nonneg (f x))])
  have hG_sq : Integrable (fun x => G x ^ 2) μ :=
    hg2'.congr (Filter.Eventually.of_forall fun x => by
      simp only [G, Real.sq_sqrt (sq_nonneg (g x))])
  have hF_mem : MemLp F 2 μ := (memLp_two_iff_integrable_sq hF_meas).2 hF_sq
  have hG_mem : MemLp G 2 μ := (memLp_two_iff_integrable_sq hG_meas).2 hG_sq
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (f x ^ 2))
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (g x ^ 2))
    (by simpa using hF_mem) (by simpa using hG_mem)
  have hF2eq : (∫ x, F x ^ (2 : ℝ) ∂μ) = ∫ x, f x ^ 2 ∂μ := by
    congr 1
    funext x
    rw [Real.rpow_two]
    simp only [F, Real.sq_sqrt (sq_nonneg (f x))]
  have hG2eq : (∫ x, G x ^ (2 : ℝ) ∂μ) = ∫ x, g x ^ 2 ∂μ := by
    congr 1
    funext x
    rw [Real.rpow_two]
    simp only [G, Real.sq_sqrt (sq_nonneg (g x))]
  rw [hF2eq, hG2eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hholder
  have hA : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (f x)
  have hFG_int : Integrable (fun x => F x * G x) μ := by
    refine hfg'.norm.congr (Filter.Eventually.of_forall fun x => ?_)
    change ‖f x * g x‖ = F x * G x
    rw [Real.norm_eq_abs, abs_mul, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
  have hmono : ∫ x, f x * g x ∂μ ≤ ∫ x, F x * G x ∂μ := by
    refine integral_mono hfg' hFG_int fun x => ?_
    change f x * g x ≤ Real.sqrt (f x ^ 2) * Real.sqrt (g x ^ 2)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, ← abs_mul]
    exact le_abs_self _
  calc
    (∫ x in p..q, f x * g x) = ∫ x, f x * g x ∂μ :=
      intervalIntegral.integral_of_le hpq
    _ ≤ ∫ x, F x * G x ∂μ := hmono
    _ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := hholder
    _ = Real.sqrt ((∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ)) :=
      (Real.sqrt_mul hA _).symm
    _ = Real.sqrt ((∫ x in p..q, f x ^ 2) * (∫ x in p..q, g x ^ 2)) := by
      rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq]

theorem intervalIntegral_sqrt_mul_le_sqrt_mul {speed curvSq : ℝ → ℝ}
    (hspd : Continuous speed) (hcur : Continuous curvSq)
    (hspd_nn : ∀ x, 0 ≤ speed x) (hcur_nn : ∀ x, 0 ≤ curvSq x)
    {p q : ℝ} (hpq : p ≤ q) :
    (∫ x in p..q, Real.sqrt (curvSq x) * speed x) ≤
      Real.sqrt ((∫ x in p..q, curvSq x * speed x) * (∫ x in p..q, speed x)) := by
  let U : ℝ → ℝ := fun x => Real.sqrt (speed x)
  let V : ℝ → ℝ := fun x => Real.sqrt (curvSq x) * Real.sqrt (speed x)
  have hUc : Continuous U := hspd.sqrt
  have hVc : Continuous V := hcur.sqrt.mul hspd.sqrt
  have hcs := intervalIntegral_mul_le_sqrt_mul_sqrt (f := U) (g := V) hpq
    ((hUc.pow 2).intervalIntegrable p q) ((hVc.pow 2).intervalIntegrable p q)
    ((hUc.mul hVc).intervalIntegrable p q)
  have hUV : (fun x => U x * V x) = fun x => Real.sqrt (curvSq x) * speed x := by
    funext x
    change Real.sqrt (speed x) * (Real.sqrt (curvSq x) * Real.sqrt (speed x)) =
      Real.sqrt (curvSq x) * speed x
    rw [← mul_assoc, mul_comm (Real.sqrt (speed x)) (Real.sqrt (curvSq x)), mul_assoc,
      Real.mul_self_sqrt (hspd_nn x)]
  have hU2 : (fun x => U x ^ 2) = fun x => speed x := by
    funext x
    exact Real.sq_sqrt (hspd_nn x)
  have hV2 : (fun x => V x ^ 2) = fun x => curvSq x * speed x := by
    funext x
    change (Real.sqrt (curvSq x) * Real.sqrt (speed x)) ^ 2 = curvSq x * speed x
    rw [mul_pow, Real.sq_sqrt (hcur_nn x), Real.sq_sqrt (hspd_nn x)]
  rw [hUV, hU2, hV2] at hcs
  simpa only [mul_comm] using hcs

theorem arcTotalCurvature_le_sqrt_arcLength_mul_arcEnergy
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hspd : Continuous (curveArcSpeed g γ))
    (hcur : Continuous (fun x => curveArcCurvatureSq g γ x))
    {p q : ℝ} (hpq : p ≤ q) :
    arcTotalCurvature g γ p q ≤ Real.sqrt (arcLength g γ p q * arcEnergy g γ p q) := by
  have h := intervalIntegral_sqrt_mul_le_sqrt_mul hspd hcur
    (curveArcSpeed_nonneg g γ) (curveArcCurvatureSq_nonneg g γ) hpq
  simpa only [arcTotalCurvature, arcLength, arcEnergy, curveArcCurvature, mul_comm] using h

theorem intervalIntegral_le_integral_zero_one_of_periodic {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hint : IntervalIntegrable f volume 0 1)
    (hnn : ∀ x, 0 ≤ f x) {p q : ℝ} (hqp : q ≤ p + 1) :
    (∫ x in p..q, f x) ≤ ∫ x in 0..1, f x := by
  have h := hper.intervalIntegral_le_period (a := 0)
    (by simpa only [zero_add] using hint) hnn hqp
  simpa only [zero_add] using h

theorem arcEnergy_le_energy_of_periodic
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hspd : Continuous (curveArcSpeed g γ))
    (hcur : Continuous (fun x => curveArcCurvatureSq g γ x))
    (hper : Function.Periodic
      (fun x => curveArcCurvatureSq g γ x * curveArcSpeed g γ x) 1)
    {p q : ℝ} (hqp : q ≤ p + 1) :
    arcEnergy g γ p q ≤ energy g γ := by
  have h := intervalIntegral_le_integral_zero_one_of_periodic hper
    ((hcur.mul hspd).intervalIntegrable 0 1)
    (fun x => mul_nonneg (curveArcCurvatureSq_nonneg g γ x) (curveArcSpeed_nonneg g γ x)) hqp
  simpa only [arcEnergy, energy] using h

end DifferentialGeometry.Geometry
