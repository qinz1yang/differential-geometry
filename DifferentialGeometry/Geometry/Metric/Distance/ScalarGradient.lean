module

public import DifferentialGeometry.Geometry.Comparison.ScalarGradient

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem ofReal_lt_riemannianEDistOf_of_inv_sqrt_gap
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {C m A : ℝ}
    (hC : 0 ≤ C) (hm : 0 < m) (hA : 0 ≤ A)
    {x w : M} (hx : m * (1 + C * A) ^ 2 < f x)
    (hgap : ∀ r : ℝ, 0 ≤ r →
      w ∈ riemannianBallOf g x r →
      (Real.sqrt m)⁻¹ - (Real.sqrt (f x))⁻¹ ≤ C / 2 * r) :
    ENNReal.ofReal (A / Real.sqrt (f x)) < riemannianEDistOf g x w := by
  have hCA : 0 ≤ C * A := mul_nonneg hC hA
  have hsq1 : 1 ≤ (1 + C * A) ^ 2 := by nlinarith [sq_nonneg (C * A)]
  have hRpos : 0 < f x := lt_of_lt_of_le (mul_pos hm (by positivity : (0 : ℝ) < (1 + C * A) ^ 2)) hx.le
  let d : ℝ := A / Real.sqrt (f x)
  have hd : 0 ≤ d := div_nonneg hA (Real.sqrt_nonneg _)
  by_contra hnot
  have hdist : riemannianEDistOf g x w ≤ ENNReal.ofReal d := le_of_not_gt hnot
  have hgapd : (Real.sqrt m)⁻¹ - (Real.sqrt (f x))⁻¹ ≤ C / 2 * d := by
    refine le_of_forall_pos_le_add ?_
    intro eps heps
    have hC1 : 0 < C / 2 + 1 := by positivity
    have hradd : 0 ≤ d + eps / (C / 2 + 1) := by positivity
    have hsteppos : 0 < eps / (C / 2 + 1) := div_pos heps hC1
    have hball : w ∈ riemannianBallOf g x (d + eps / (C / 2 + 1)) := by
      exact hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    have h := hgap (d + eps / (C / 2 + 1)) hradd hball
    have hfrac : (C / 2) / (C / 2 + 1) ≤ 1 := by
      rw [div_le_one hC1]
      linarith
    have hstep : C / 2 * (d + eps / (C / 2 + 1)) =
        C / 2 * d + (C / 2) / (C / 2 + 1) * eps := by
      field_simp [hC1.ne']
    rw [hstep] at h
    have := mul_le_mul_of_nonneg_left hfrac heps.le
    nlinarith
  have hsR : 0 < Real.sqrt (f x) := Real.sqrt_pos.mpr hRpos
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hsqrt : Real.sqrt (f x) / Real.sqrt m ≤ 1 + C / 2 * A := by
    have h := mul_le_mul_of_nonneg_right hgapd hsR.le
    have hleft : ((Real.sqrt m)⁻¹ - (Real.sqrt (f x))⁻¹) *
        Real.sqrt (f x) = Real.sqrt (f x) / Real.sqrt m - 1 := by
      field_simp [hsR.ne', hsm.ne']
    have hright : (C / 2 * (A / Real.sqrt (f x))) *
        Real.sqrt (f x) = C / 2 * A := by
      field_simp [hsR.ne']
    rw [hleft, hright] at h
    linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt (f x) / Real.sqrt m)
    hsqrt 2
  have hleftsq : (Real.sqrt (f x) / Real.sqrt m) ^ 2 = f x / m := by
    rw [div_pow, Real.sq_sqrt hRpos.le, Real.sq_sqrt hm.le]
  have hratio_le : f x / m ≤ (1 + C / 2 * A) ^ 2 := by
    rwa [hleftsq] at hsq
  have hratio_gt : (1 + C * A) ^ 2 < f x / m := by
    rw [lt_div_iff₀ hm]
    simpa only [mul_comm] using hx
  have hsquare_le : (1 + C / 2 * A) ^ 2 ≤ (1 + C * A) ^ 2 := by
    nlinarith [mul_nonneg hCA hA, hCA, hA, hC]
  nlinarith

omit [FiniteDimensional ℝ E] in
theorem ofReal_lt_riemannianEDistOf_of_scalar_gradient_bound
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {C : ℝ≥0} {q m A : ℝ}
    (hq : 0 < q) (hqm : q < m) (hA : 0 ≤ A)
    (hgrad : ∀ x : M, q < f x → ∀ v : TangentSpace I x,
      |mvfderiv I f x v| ≤
        C * f x * Real.sqrt (f x) * Real.sqrt (g.inner x v v))
    {x w : M} (hx : m * (1 + C * A) ^ 2 < f x) (hw : f w ≤ m) :
    ENNReal.ofReal (A / Real.sqrt (f x)) < riemannianEDistOf g x w := by
  have hm : 0 < m := hq.trans hqm
  have hCA : 0 ≤ (C : ℝ) * A := mul_nonneg C.coe_nonneg hA
  have hsq1 : 1 ≤ (1 + (C : ℝ) * A) ^ 2 := by nlinarith [sq_nonneg ((C : ℝ) * A)]
  have hmR : m ≤ f x := by
    have := mul_le_mul_of_nonneg_left hsq1 hm.le
    linarith
  refine ofReal_lt_riemannianEDistOf_of_inv_sqrt_gap g C.coe_nonneg hm hA hx ?_
  intro r hr hball
  have hclosed : w ∈ riemannianClosedBallOf g x r := by
    change riemannianEDistOf g x w ≤ ENNReal.ofReal r
    exact le_of_lt hball
  exact Comparison.abs_inv_sqrt_sub_inv_sqrt_le_of_gradient_bound
    (I := I) g hf (C := (C : ℝ)) (hC := C.coe_nonneg) hqm hgrad hmR hw hr hclosed

end DifferentialGeometry.Geometry.Metric
