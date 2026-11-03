module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Integration

private lemma neg_toSpanSingleton_real (x : ℝ) :
    -(ContinuousLinearMap.toSpanSingleton ℝ x) =
      ContinuousLinearMap.toSpanSingleton ℝ (-x) := by
  ext
  simp

theorem lintegral_quadratic_substitution
    {f : ℝ → ℝ≥0∞} {T a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
    (∫⁻ t in Set.Ioo (T - c ^ 2) (T - a ^ 2), f t) =
      ∫⁻ r in Set.Ioo a c, ENNReal.ofReal (2 * r) * f (T - r ^ 2) := by
  let F := fun r : ℝ => T - r ^ 2
  have himage : F '' Set.Ioo a c = Set.Ioo (T - c ^ 2) (T - a ^ 2) := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      dsimp only [F]
      have hr0 : 0 ≤ r := ha.trans hr.1.le
      constructor <;> nlinarith [hr.1, hr.2, sq_nonneg (r - a), sq_nonneg (c - r)]
    · intro ht
      have hrad : 0 ≤ T - t := by nlinarith [sq_nonneg a, ht.2]
      have hs := Real.sq_sqrt hrad
      have hs0 := Real.sqrt_nonneg (T - t)
      refine ⟨Real.sqrt (T - t), ⟨?_, ?_⟩, ?_⟩
      · nlinarith [ht.2]
      · nlinarith [ht.1, ha.trans hac]
      · dsimp only [F]
        linarith
  have hF (r : ℝ) : HasFDerivAt F ((-2 * r) • ContinuousLinearMap.id ℝ ℝ) r := by
    have h : HasDerivAt F (-(2 * r)) r := by
      have hbase : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      have hsub := hbase.const_sub T
      simpa only [HasDerivAt, HasDerivAtFilter, neg_toSpanSingleton_real, F] using hsub
    convert h.hasFDerivAt using 1
    all_goals first | rfl | (ext; simp [smul_eq_mul])
  have hinj : InjOn F (Set.Ioo a c) := by
    intro r hr u hu heq
    dsimp only [F] at heq
    have hr0 : 0 ≤ r := ha.trans hr.1.le
    have hu0 : 0 ≤ u := ha.trans hu.1.le
    nlinarith
  have hh := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := volume) measurableSet_Ioo (fun r _ => (hF r).hasFDerivWithinAt) hinj f
  rw [himage] at hh
  refine hh.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr0 : 0 ≤ r := ha.trans hr.1.le
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_id, LinearMap.det_smul, Module.finrank_self,
    pow_one, LinearMap.det_id, mul_one, F]
  rw [abs_of_nonpos (by nlinarith : -2 * r ≤ 0)]
  congr 2
  ring

end DifferentialGeometry.Analysis.Integration

namespace ENNReal

open MeasureTheory Set
open scoped ENNReal Topology

theorem mul_lintegral_le_quadratic_lintegral
    {U : ℝ → ℝ≥0∞} {T a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
    ENNReal.ofReal a * (∫⁻ t in Set.Ioc (T - c ^ 2) (T - a ^ 2), U t) ≤
      ∫⁻ r in Set.Ioo a c, ENNReal.ofReal (2 * r ^ 2) * U (T - r ^ 2) := by
  have hsubst := DifferentialGeometry.Analysis.Integration.lintegral_quadratic_substitution
    (f := U) (T := T) (a := a) (c := c) ha hac
  have hI : (∫⁻ t in Set.Ioc (T - c ^ 2) (T - a ^ 2), U t) =
      ∫⁻ r in Set.Ioo a c, ENNReal.ofReal (2 * r) * U (T - r ^ 2) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hsubst
  calc
    ENNReal.ofReal a * (∫⁻ t in Set.Ioc (T - c ^ 2) (T - a ^ 2), U t) =
        ENNReal.ofReal a *
          (∫⁻ r in Set.Ioo a c, ENNReal.ofReal (2 * r) * U (T - r ^ 2)) := by
      rw [hI]
    _ = ∫⁻ r in Set.Ioo a c,
        ENNReal.ofReal a * (ENNReal.ofReal (2 * r) * U (T - r ^ 2)) := by
      rw [← lintegral_const_mul' (ENNReal.ofReal a)
        (fun r => ENNReal.ofReal (2 * r) * U (T - r ^ 2)) ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ r in Set.Ioo a c, ENNReal.ofReal (2 * r ^ 2) * U (T - r ^ 2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      calc
        ENNReal.ofReal a * (ENNReal.ofReal (2 * r) * U (T - r ^ 2)) =
            ENNReal.ofReal (a * (2 * r)) * U (T - r ^ 2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul ha]
        _ ≤ ENNReal.ofReal (2 * r ^ 2) * U (T - r ^ 2) := by
          have hr0 : 0 ≤ r := ha.trans hr.1.le
          have hcoef : ENNReal.ofReal (a * (2 * r)) ≤ ENNReal.ofReal (2 * r ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            have hm := mul_le_mul_of_nonneg_left hr.1.le
              (by positivity : (0 : ℝ) ≤ 2 * r)
            nlinarith [hm]
          exact mul_le_mul_left hcoef (U (T - r ^ 2))

end ENNReal
