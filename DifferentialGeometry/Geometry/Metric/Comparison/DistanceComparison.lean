module

public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem riemannianEDistOf_le_edist_of_inner_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (h : ∀ (x : E) (v : E), g.inner x v v ≤ ‖v‖ ^ 2)
    (x y : E) : riemannianEDistOf g x y ≤ edist x y := by
  let : RiemannianBundle (fun x : E => TangentSpace (𝓘(ℝ, E)) x) := ⟨g.toRiemannianMetric⟩
  have metric_enorm (x : E) (v : TangentSpace (𝓘(ℝ, E)) x) :
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  change riemannianEDist (𝓘(ℝ, E)) x y ≤ edist x y
  let γ := ContinuousAffineMap.lineMap (R := ℝ) x y
  have hγ := riemannianEDist_le_pathELength (I := 𝓘(ℝ, E)) (x := x) (y := y) (γ := γ) (a := 0) (b := 1)
    (contMDiffOn_iff_contDiffOn.mpr γ.contDiff.contDiffOn)
    (by simp [γ, ContinuousAffineMap.coe_lineMap_eq])
    (by simp [γ, ContinuousAffineMap.coe_lineMap_eq]) zero_le_one
  refine hγ.trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← lintegral_fderiv_lineMap_eq_edist]
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  rw [metric_enorm]
  simp only [mfderivWithin_eq_fderivWithin]
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt (h (γ t) (fderivWithin ℝ γ (Icc 0 1) t 1))).trans_eq
    (Real.sqrt_sq (norm_nonneg _)))

private def regularizedRadius (ε : ℝ) (x : E) : ℝ := Real.sqrt (‖x‖ ^ 2 + ε ^ 2)

private theorem regularizedRadius_smooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (regularizedRadius (E := E) ε) := by
  change ContDiff ℝ ∞ (fun x : E => Real.sqrt (‖x‖ ^ 2 + ε ^ 2))
  apply ((contDiff_norm_sq ℝ).add contDiff_const).sqrt
  intro x
  exact ne_of_gt (by nlinarith [sq_nonneg ‖x‖])

private theorem regularizedRadius_hasFDerivAt {ε : ℝ} (hε : 0 < ε) (x : E) :
    HasFDerivAt (regularizedRadius ε)
      ((regularizedRadius ε x)⁻¹ • innerSL ℝ x) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (ε ^ 2)).sqrt
    (ne_of_gt (show 0 < ‖x‖ ^ 2 + ε ^ 2 by nlinarith [sq_nonneg ‖x‖]))
  convert h using 1 <;> try rfl
  ext v
  simp [regularizedRadius, smul_eq_mul]
  ring

private theorem radial_inner_sq_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hrad : ∀ x : E, g.inner x x x = ‖x‖ ^ 2)
    (hcross : ∀ (x v : E), g.inner x x v = ⟪x, v⟫_ℝ)
    (hcs : ∀ (x v : E), g.inner x x v ^ 2 ≤ g.inner x x x * g.inner x v v)
    (x v : E) : ⟪x, v⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * g.inner x v v := by
  have h := hcs x v
  rw [hcross x v, hrad x] at h
  exact h

private theorem regularizedRadius_deriv_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hrad : ∀ x : E, g.inner x x x = ‖x‖ ^ 2)
    (hcross : ∀ (x v : E), g.inner x x v = ⟪x, v⟫_ℝ)
    (hcs : ∀ (x v : E), g.inner x x v ^ 2 ≤ g.inner x x x * g.inner x v v)
    {ε : ℝ} (hε : 0 < ε) (x v : E) :
    ‖fderiv ℝ (regularizedRadius ε) x v‖ ≤ Real.sqrt (g.inner x v v) := by
  rw [(regularizedRadius_hasFDerivAt hε x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
  have hden : 0 < regularizedRadius ε x := by
    apply Real.sqrt_pos.mpr
    nlinarith [sq_nonneg ‖x‖]
  have hden2 : regularizedRadius ε x ^ 2 = ‖x‖ ^ 2 + ε ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg ‖x‖])
  have hself : 0 ≤ g.inner x v v := metric_inner_self_nonneg g x v
  have hsq : ((regularizedRadius ε x)⁻¹ * ⟪x, v⟫_ℝ) ^ 2 ≤ g.inner x v v := by
    rw [mul_comm, ← div_eq_mul_inv, div_pow, div_le_iff₀ (sq_pos_of_pos hden)]
    calc ⟪x, v⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * g.inner x v v := radial_inner_sq_le g hrad hcross hcs x v
      _ ≤ g.inner x v v * regularizedRadius ε x ^ 2 := by
        rw [hden2]
        nlinarith [mul_nonneg (sq_nonneg ε) hself]
  calc |(regularizedRadius ε x)⁻¹ * ⟪x, v⟫_ℝ| =
      Real.sqrt (((regularizedRadius ε x)⁻¹ * ⟪x, v⟫_ℝ)^2) := Real.sqrt_sq_eq_abs _ |>.symm
    _ ≤ Real.sqrt (g.inner x v v) := Real.sqrt_le_sqrt hsq

theorem abs_norm_sub_le_riemannianEDistOf_of_radial_inner
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hrad : ∀ x : E, g.inner x x x = ‖x‖ ^ 2)
    (hcross : ∀ (x v : E), g.inner x x v = ⟪x, v⟫_ℝ)
    (hcs : ∀ (x v : E), g.inner x x v ^ 2 ≤ g.inner x x x * g.inner x v v)
    (x y : E) : ENNReal.ofReal |‖y‖ - ‖x‖| ≤ riemannianEDistOf g x y := by
  let : RiemannianBundle (fun x : E => TangentSpace (𝓘(ℝ, E)) x) := ⟨g.toRiemannianMetric⟩
  have metric_enorm (x : E) (v : TangentSpace (𝓘(ℝ, E)) x) :
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have regularizedRadius_sub_le_length {ε : ℝ} (hε : 0 < ε)
      {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) :
      ENNReal.ofReal |regularizedRadius ε (γ 1) - regularizedRadius ε (γ 0)| ≤
        pathELength (𝓘(ℝ, E)) γ 0 1 := by
    have hc : ContDiff ℝ 1 (regularizedRadius ε ∘ γ) :=
      ((regularizedRadius_smooth hε).of_le (by simp)).comp hγ
    have h := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hc.contDiffOn zero_le_one
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    refine (show ENNReal.ofReal |regularizedRadius ε (γ 1) - regularizedRadius ε (γ 0)| ≤
        ∫⁻ t in Icc (0 : ℝ) 1, ‖deriv (regularizedRadius ε ∘ γ) t‖ₑ from by
          simpa only [Function.comp_apply, ← ofReal_norm, Real.norm_eq_abs] using h).trans ?_
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    rw [metric_enorm, mfderiv_eq_fderiv, ← ofReal_norm]
    change ENNReal.ofReal ‖deriv (regularizedRadius ε ∘ γ) t‖ ≤
      ENNReal.ofReal (Real.sqrt (g.inner (γ t) (deriv γ t) (deriv γ t)))
    rw [fderiv_comp_deriv t (regularizedRadius_smooth hε |>.differentiable (by simp) |>.differentiableAt)
      (hγ.differentiable one_ne_zero |>.differentiableAt)]
    exact ENNReal.ofReal_le_ofReal
      (regularizedRadius_deriv_le g hrad hcross hcs hε (γ t) (deriv γ t))
  have norm_sub_norm_le_length {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) :
      ENNReal.ofReal |‖γ 1‖ - ‖γ 0‖| ≤ pathELength (𝓘(ℝ, E)) γ 0 1 := by
    have hc : Continuous (fun ε : ℝ =>
        ENNReal.ofReal |regularizedRadius ε (γ 1) - regularizedRadius ε (γ 0)|) := by
      apply ENNReal.continuous_ofReal.comp
      unfold regularizedRadius
      fun_prop
    have ht : Filter.Tendsto (fun ε : ℝ =>
        ENNReal.ofReal |regularizedRadius ε (γ 1) - regularizedRadius ε (γ 0)|)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal |‖γ 1‖ - ‖γ 0‖|)) := by
      convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1
      simp only [regularizedRadius, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (norm_nonneg _)]
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact regularizedRadius_sub_le_length hε hγ
  change _ ≤ riemannianEDist (𝓘(ℝ, E)) x y
  by_contra! h
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, _, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt (I := 𝓘(ℝ, E)) h zero_lt_one
  have hbound := norm_sub_norm_le_length (contMDiff_iff_contDiff.mp hγ)
  rw [hγ0, hγ1] at hbound
  exact hbound.not_gt hlen

end DifferentialGeometry.Geometry.Metric
