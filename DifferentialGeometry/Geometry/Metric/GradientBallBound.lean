module

public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
public import DifferentialGeometry.Analysis.Calculus.NoCrossing
public import DifferentialGeometry.Analysis.Calculus.IntegralMeanValue

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open Bundle DifferentialGeometry MeasureTheory
open DifferentialGeometry.Analysis.Calculus
open scoped Manifold ContDiff ENNReal Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem fromTangentSpace_apply {x : ℝ} (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x v = (show ℝ from v) := rfl

private theorem hasDerivAt_inv_sqrt {f : ℝ → ℝ} {fp tau : ℝ}
    (hf : HasDerivAt f fp tau) (hpos : 0 < f tau) :
    HasDerivAt (fun sigma : ℝ => (Real.sqrt (f sigma))⁻¹)
      (-(1 / (2 * Real.sqrt (f tau)) * fp) / Real.sqrt (f tau) ^ 2) tau := by
  have h1 : HasDerivAt (fun sigma : ℝ => Real.sqrt (f sigma))
      (1 / (2 * Real.sqrt (f tau)) * fp) tau :=
    (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp tau hf
  exact h1.inv (ne_of_gt (Real.sqrt_pos.2 hpos))

private theorem abs_deriv_inv_sqrt_le {R fp K : ℝ}
    (hpos : 0 < R) (hb : |fp| ≤ 2 * K * (R * Real.sqrt R)) :
    |-(1 / (2 * Real.sqrt R) * fp) / Real.sqrt R ^ 2| ≤ K := by
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.2 hpos
  have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hpos.le
  rw [abs_div, abs_neg, abs_mul, hsq, abs_of_pos hpos, div_le_iff₀ hpos,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt R)),
    div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt R)]
  have heq : 2 * K * (R * Real.sqrt R) = K * R * (2 * Real.sqrt R) := by
    ring
  linarith [hb, heq]

private theorem one_div_ten_lt_inv_sqrt_two_sub_inv_sqrt_three :
    (1 : ℝ) / 10 < (Real.sqrt 2)⁻¹ - (Real.sqrt 3)⁻¹ := by
  have h2p : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h2 : Real.sqrt 2 ≤ 1.415 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have h3 : (1.732 : ℝ) ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  have hA : (1 : ℝ) / 1.415 ≤ 1 / Real.sqrt 2 := one_div_le_one_div_of_le h2p h2
  have hB : (1 : ℝ) / Real.sqrt 3 ≤ 1 / 1.732 := one_div_le_one_div_of_le (by norm_num) h3
  have hnum : (1 : ℝ) / 10 < 1 / 1.415 - 1 / 1.732 := by norm_num
  rw [inv_eq_one_div, inv_eq_one_div]
  linarith

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem exists_path_lintegral_speed_lt_of_mem_closedBall
    (g : SmoothRiemannianMetric I M) {z y : M} {r eta : ℝ}
    (hr : 0 ≤ r) (heta : 0 < eta)
    (hy : y ∈ riemannianClosedBallOf (I := I) g z r) :
    ∃ gamma : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 gamma ∧ gamma 0 = z ∧ gamma 1 = y ∧
      (∫⁻ tau in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
        (g.inner (gamma tau) (mfderiv 𝓘(ℝ, ℝ) I gamma tau (realTangentOne tau))
          (mfderiv 𝓘(ℝ, ℝ) I gamma tau (realTangentOne tau))))) <
        ENNReal.ofReal (r + eta) := by
  have hball : riemannianEDistOf (I := I) g z y ≤ ENNReal.ofReal r := hy
  have hlt : riemannianEDistOf (I := I) g z y < ENNReal.ofReal (r + eta) :=
    lt_of_le_of_lt hball ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).2 (by linarith))
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hlt' : Manifold.riemannianEDist I z y < ENNReal.ofReal (r + eta) := hlt
  obtain ⟨gamma, h0, h1, hsm, hlen, -, -⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hlt' zero_lt_one
  refine ⟨gamma, hsm, h0, h1, ?_⟩
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc] at hlen
  refine lt_of_le_of_lt (le_of_eq ?_) hlen
  refine lintegral_congr fun tau => ?_
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  congr 2

theorem le_three_mul_of_gradient_bound_on_ball
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {C Q : ℝ} (hC : 0 ≤ C) (hQ : 0 < Q)
    (hgrad : ∀ w, 2 * Q ≤ f w → ∀ v : TangentSpace I w,
      |NormedSpace.fromTangentSpace (f w) (mfderiv I 𝓘(ℝ, ℝ) f w v)| ≤
        2 * C * (f w * Real.sqrt (f w)) * Real.sqrt (g.inner w v v))
    {z : M} (hz : f z ≤ Q) :
    ∀ y ∈ riemannianClosedBallOf g z (1 / (20 * (C + 1)) / Real.sqrt Q),
      f y ≤ 3 * Q := by
  have hdenpos : (0 : ℝ) < 20 * (C + 1) := by positivity
  have hcpos : 0 < 1 / (20 * (C + 1)) := by positivity
  have hcsmall : C * (1 / (20 * (C + 1))) < 1 / 20 := by
    rw [mul_one_div, div_lt_div_iff₀ hdenpos (by norm_num)]
    linarith
  have hradpos : 0 < 1 / (20 * (C + 1)) / Real.sqrt Q :=
    div_pos hcpos (Real.sqrt_pos.2 hQ)
  have hsqP : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  intro y hy
  obtain ⟨gam, hgam, hgam0, hgam1, hspeed⟩ :=
    exists_path_lintegral_speed_lt_of_mem_closedBall (I := I) g
      hradpos.le hradpos hy
  have hspeed2 := hspeed.le
  rw [show 1 / (20 * (C + 1)) / Real.sqrt Q +
        1 / (20 * (C + 1)) / Real.sqrt Q =
      2 * (1 / (20 * (C + 1)) / Real.sqrt Q) from by ring] at hspeed2
  have hbudnn : (0 : ℝ) ≤ 2 * (1 / (20 * (C + 1)) / Real.sqrt Q) := by
    positivity
  have hcont : ContinuousOn (fun sig : ℝ => f (gam sig)) (Set.Icc 0 1) :=
    (hf.continuous.comp hgam.continuous).continuousOn
  have hkey : ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun sig : ℝ => f (gam sig)) t ≤ 3 * Q := by
    refine DifferentialGeometry.Analysis.le_of_no_crossing (B := 2 * Q)
      (by linarith) hcont ?_
    intro uu vv h0u huv hv1 hge hstart hend
    have hsub : Set.Icc uu vv ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc h0u hv1
    have hpos : ∀ w ∈ Set.Icc uu vv, 0 < f (gam w) := by
      intro w hw
      exact lt_of_lt_of_le (by linarith) (hge w hw)
    have hderiv : ∀ w ∈ Set.Icc uu vv,
        HasDerivAt (fun sig : ℝ => (Real.sqrt (f (gam sig)))⁻¹)
          (-(1 / (2 * Real.sqrt (f (gam w))) *
              NormedSpace.fromTangentSpace (f (gam w))
                (mfderiv I 𝓘(ℝ, ℝ) f (gam w)
                  (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w)))) /
              Real.sqrt (f (gam w)) ^ 2) w := by
      intro w hw
      exact hasDerivAt_inv_sqrt
        (hasDerivAt_comp_mfderiv_along I f gam w
          (hf.mdifferentiableAt (by simp)) (hgam.mdifferentiableAt (by simp)))
        (hpos w hw)
    have hbdd : ∀ w ∈ Set.Icc uu vv,
        |-(1 / (2 * Real.sqrt (f (gam w))) *
            NormedSpace.fromTangentSpace (f (gam w))
              (mfderiv I 𝓘(ℝ, ℝ) f (gam w)
                (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w)))) /
            Real.sqrt (f (gam w)) ^ 2| ≤
          C * Real.sqrt (g.inner (gam w)
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))) := by
      intro w hw
      refine abs_deriv_inv_sqrt_le (hpos w hw) ?_
      have hgd := hgrad (gam w) (hge w hw)
        (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
      have hring : 2 * (C * Real.sqrt (g.inner (gam w)
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w)))) *
          (f (gam w) * Real.sqrt (f (gam w))) =
        2 * C * (f (gam w) * Real.sqrt (f (gam w))) *
          Real.sqrt (g.inner (gam w)
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))) := by
        ring
      rw [hring]
      exact hgd
    have hbud : |(Real.sqrt (f (gam vv)))⁻¹ - (Real.sqrt (f (gam uu)))⁻¹| ≤
        C * (2 * (1 / (20 * (C + 1)) / Real.sqrt Q)) :=
      DifferentialGeometry.Analysis.abs_sub_le_of_abs_deriv_le_mul_of_lintegral_le
        (f := fun sig : ℝ => (Real.sqrt (f (gam sig)))⁻¹)
        (a := uu) (b := vv)
        (v := fun w : ℝ => Real.sqrt (g.inner (gam w)
          (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
          (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))))
        huv hsub hC hbudnn hderiv hbdd hspeed2
    have huupos : 0 < f (gam uu) := hpos uu (Set.left_mem_Icc.2 huv)
    have hstart' : f (gam uu) ≤ max (2 * Q) (f (gam 0)) := hstart
    rw [hgam0] at hstart'
    have hend' : 3 * Q ≤ f (gam vv) := hend
    have hstart2 : f (gam uu) ≤ 2 * Q := by
      exact hstart'.trans (max_le le_rfl (hz.trans (by linarith)))
    have hA : (Real.sqrt (2 * Q))⁻¹ ≤ (Real.sqrt (f (gam uu)))⁻¹ := by
      have h2 := one_div_le_one_div_of_le (Real.sqrt_pos.2 huupos)
        (Real.sqrt_le_sqrt hstart2)
      rwa [one_div, one_div] at h2
    have hB : (Real.sqrt (f (gam vv)))⁻¹ ≤ (Real.sqrt (3 * Q))⁻¹ := by
      have h2 := one_div_le_one_div_of_le
        (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 3 * Q))
        (Real.sqrt_le_sqrt hend')
      rwa [one_div, one_div] at h2
    have hgapEq : (Real.sqrt (2 * Q))⁻¹ - (Real.sqrt (3 * Q))⁻¹ =
        ((Real.sqrt 2)⁻¹ - (Real.sqrt 3)⁻¹) * (Real.sqrt Q)⁻¹ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), mul_inv, mul_inv]
      ring
    have hbudEq : C * (2 * (1 / (20 * (C + 1)) / Real.sqrt Q)) =
        2 * (C * (1 / (20 * (C + 1)))) * (Real.sqrt Q)⁻¹ := by
      rw [div_eq_mul_inv]
      ring
    have hnum : 2 * (C * (1 / (20 * (C + 1)))) <
        (Real.sqrt 2)⁻¹ - (Real.sqrt 3)⁻¹ := by
      linarith [one_div_ten_lt_inv_sqrt_two_sub_inv_sqrt_three]
    have hfin : C * (2 * (1 / (20 * (C + 1)) / Real.sqrt Q)) <
        (Real.sqrt (2 * Q))⁻¹ - (Real.sqrt (3 * Q))⁻¹ := by
      rw [hgapEq, hbudEq]
      exact mul_lt_mul_of_pos_right hnum (inv_pos.2 hsqP)
    have hdrop : (Real.sqrt (2 * Q))⁻¹ - (Real.sqrt (3 * Q))⁻¹ ≤
        C * (2 * (1 / (20 * (C + 1)) / Real.sqrt Q)) := by
      refine le_trans ?_ hbud
      linarith [hA, hB, neg_le_abs ((Real.sqrt (f (gam vv)))⁻¹ -
        (Real.sqrt (f (gam uu)))⁻¹)]
    linarith
  have h1 : f (gam 1) ≤ 3 * Q := hkey 1 ⟨by norm_num, le_rfl⟩
  rwa [hgam1] at h1

theorem threshold_bounds_of_gradient_bound_on_ball
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {C Q q : ℝ} (hC : 0 ≤ C) (hQ : 0 < Q) (hq : q < Q / 2)
    (hgrad : ∀ z, q < f z → ∀ v : TangentSpace I z,
      |NormedSpace.fromTangentSpace (f z) (mfderiv I 𝓘(ℝ, ℝ) f z v)| ≤
        C * f z * Real.sqrt (f z) * Real.sqrt (g.inner z v v))
    {x : M} (hx : f x = Q) :
    ∀ y ∈ riemannianClosedBallOf g x (1 / (20 * ((C / 2) + 1)) / Real.sqrt Q),
      Q / 4 ≤ f y ∧ f y ≤ 3 * Q := by
  have hg : ∀ (P : ℝ), Q / 4 ≤ P → ∀ z, 2 * P ≤ f z → ∀ v : TangentSpace I z,
      |NormedSpace.fromTangentSpace (f z) (mfderiv I 𝓘(ℝ, ℝ) f z v)| ≤
        2 * (C / 2) * (f z * Real.sqrt (f z)) * Real.sqrt (g.inner z v v) := by
    intro P hP z hz v
    have hqz : q < f z := by linarith
    convert hgrad z hqz v using 1
    ring
  have hupper : ∀ y ∈ riemannianClosedBallOf g x
      (1 / (20 * ((C / 2) + 1)) / Real.sqrt Q), f y ≤ 3 * Q :=
    le_three_mul_of_gradient_bound_on_ball g hf (by positivity : 0 ≤ C / 2) hQ
      (hg Q (by linarith)) hx.le
  intro y hy
  refine ⟨?_, hupper y hy⟩
  by_contra hlower
  have hlow : f y ≤ Q / 4 := (lt_of_not_ge hlower).le
  have hrad : 1 / (20 * ((C / 2) + 1)) / Real.sqrt Q ≤
      1 / (20 * ((C / 2) + 1)) / Real.sqrt (Q / 4) :=
    div_le_div_of_nonneg_left
      (by positivity : (0 : ℝ) ≤ 1 / (20 * ((C / 2) + 1)))
      (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by linarith))
  have hyx : x ∈ riemannianClosedBallOf g y
      (1 / (20 * ((C / 2) + 1)) / Real.sqrt (Q / 4)) := by
    change riemannianEDistOf (I := I) g y x ≤ _
    rw [riemannianEDistOf_comm]
    exact hy.trans (ENNReal.ofReal_le_ofReal hrad)
  have hreverse : f x ≤ 3 * (Q / 4) :=
    le_three_mul_of_gradient_bound_on_ball g hf (by positivity : 0 ≤ C / 2)
      (by positivity : 0 < Q / 4) (hg (Q / 4) le_rfl) hlow x hyx
  rw [hx] at hreverse
  linarith

end DifferentialGeometry.Geometry.Metric
