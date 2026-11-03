module

public import DifferentialGeometry.Geometry.Metric.Comparison.ScalarGradient
public import DifferentialGeometry.Geometry.Metric.Distance.Ball

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Comparison

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem abs_inv_sqrt_sub_inv_sqrt_le_of_gradient_bound
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {C q m r : ℝ}
    (hC : 0 ≤ C) (hqm : q < m)
    (hgrad : ∀ z, q < f z → ∀ v : TangentSpace I z,
      |mvfderiv I f z v| ≤
        C * f z * Real.sqrt (f z) * Real.sqrt (g.inner z v v))
    {x y : M} (hx : m ≤ f x) (hy : f y ≤ m) (hr : 0 ≤ r)
    (hxy : y ∈ DifferentialGeometry.riemannianClosedBallOf g x r) :
    (Real.sqrt m)⁻¹ - (Real.sqrt (f x))⁻¹ ≤ C / 2 * r := by
  rcases le_or_gt m 0 with hm0 | hm0
  · rw [Real.sqrt_eq_zero'.mpr hm0, inv_zero, zero_sub]
    exact (neg_nonpos.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans (by positivity)
  by_contra hcon
  have hlt : C / 2 * r < (Real.sqrt m)⁻¹ - (Real.sqrt (f x))⁻¹ :=
    lt_of_not_ge hcon
  have hfxpos : 0 < f x := hm0.trans_le hx
  have hm_lt_fx : m < f x := by
    refine lt_of_le_of_ne hx ?_
    intro heq
    apply hcon
    rw [heq, sub_self]
    exact mul_nonneg (by positivity) hr
  let eps : ℝ := ((Real.sqrt m)⁻¹ - (Real.sqrt (f x))⁻¹ - C / 2 * r) /
    (C / 2 + 1)
  have heps : 0 < eps := by
    apply div_pos
    · linarith
    · positivity
  have hrad : C / 2 * (r + eps) ≤
      (Real.sqrt m)⁻¹ - (Real.sqrt (f x))⁻¹ := by
    have hC1 : 0 < C / 2 + 1 := by positivity
    have hfac : (C / 2) / (C / 2 + 1) ≤ 1 := by
      rw [div_le_one hC1]
      linarith
    have hmul : C / 2 * eps =
        (C / 2) / (C / 2 + 1) *
          ((Real.sqrt m)⁻¹ - (Real.sqrt (f x))⁻¹ - C / 2 * r) := by
      simp only [eps]
      field_simp [hC1.ne']
    have hnonneg : 0 ≤ (Real.sqrt m)⁻¹ - (Real.sqrt (f x))⁻¹ - C / 2 * r := by
      linarith
    have hgap : C / 2 * eps ≤
        (Real.sqrt m)⁻¹ - (Real.sqrt (f x))⁻¹ - C / 2 * r := by
      rw [hmul]
      calc
        (C / 2) / (C / 2 + 1) *
            ((Real.sqrt m)⁻¹ - (Real.sqrt (f x))⁻¹ - C / 2 * r) ≤
            1 * ((Real.sqrt m)⁻¹ - (Real.sqrt (f x))⁻¹ - C / 2 * r) :=
          mul_le_mul_of_nonneg_right hfac hnonneg
        _ = _ := one_mul _
    linarith
  have hball := Geometry.Metric.riemannianEDistOf_ball_subset_superlevel_of_gradient_bound
    (I := I) g (hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) (x := x) (C := C) (L := m) (r := r + eps)
    hC hm0 hm_lt_fx (fun z hz v => hgrad z (hqm.trans hz) v) hrad
  have hyopen : y ∈ {z : M | DifferentialGeometry.riemannianEDistOf g x z < ENNReal.ofReal (r + eps)} := by
    exact hxy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hcontra := hball hyopen
  exact absurd hcontra (not_lt.mpr hy)

end DifferentialGeometry.Geometry.Comparison
