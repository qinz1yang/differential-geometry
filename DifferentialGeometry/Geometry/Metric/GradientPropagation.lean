module

public import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import DifferentialGeometry.Analysis.Calculus.IntegralMeanValue
public import DifferentialGeometry.Analysis.Calculus.NoCrossing

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Filter MeasureTheory
open DifferentialGeometry.Analysis.Calculus
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [T2Space M]
  [SigmaCompactSpace M] in
private theorem exists_path_lintegral_speed_lt_of_mem_closedBall
    (g : SmoothRiemannianMetric I M) {z y : M} {r eta : ℝ}
    (hr : 0 ≤ r) (heta : 0 < eta)
    (hy : y ∈ riemannianClosedBallOf (I := I) g z r) :
    ∃ gamma : ℝ → M, ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 gamma ∧ gamma 0 = z ∧ gamma 1 = y ∧
      (∫⁻ tau in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
        (g.inner (gamma tau) (mfderiv (modelWithCornersSelf ℝ ℝ) I gamma tau (realTangentOne tau))
          (mfderiv (modelWithCornersSelf ℝ ℝ) I gamma tau (realTangentOne tau))))) <
        ENNReal.ofReal (r + eta) ∧
      ∀ tau ∈ Set.Icc (0 : ℝ) 1,
        riemannianEDistOf (I := I) g z (gamma tau) < ENNReal.ofReal (r + eta) := by
  have hball : riemannianEDistOf (I := I) g z y ≤ ENNReal.ofReal r := hy
  have hlt : riemannianEDistOf (I := I) g z y < ENNReal.ofReal (r + eta) :=
    lt_of_le_of_lt hball ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).2 (by linarith))
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hlt' : Manifold.riemannianEDist I z y < ENNReal.ofReal (r + eta) := hlt
  obtain ⟨gamma, h0, h1, hsm, hlen, -, -⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hlt' zero_lt_one
  refine ⟨gamma, hsm, h0, h1, ?_, ?_⟩
  · have hlen' := hlen
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc] at hlen'
    refine lt_of_le_of_lt (le_of_eq ?_) hlen'
    refine lintegral_congr fun tau => ?_
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 2
  · intro tau htau
    have hd : Manifold.riemannianEDist I z (gamma tau) ≤ Manifold.pathELength I gamma 0 tau :=
      Manifold.riemannianEDist_le_pathELength hsm.contMDiffOn h0 rfl htau.1
    have hm : Manifold.pathELength I gamma 0 tau ≤ Manifold.pathELength I gamma 0 1 :=
      Manifold.pathELength_mono le_rfl htau.2
    have hfin : Manifold.riemannianEDist I z (gamma tau) < ENNReal.ofReal (r + eta) :=
      (hd.trans hm).trans_lt hlen
    exact hfin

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

theorem one_div_ten_lt_inv_sqrt_two_sub_inv_sqrt_three :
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

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [SigmaCompactSpace M] in
private theorem hasDerivAt_comp {f : M → ℝ} {gamma : ℝ → M} {tau : ℝ}
    (hf : MDifferentiableAt I (modelWithCornersSelf ℝ ℝ) f (gamma tau))
    (hgamma : MDifferentiableAt (modelWithCornersSelf ℝ ℝ) I gamma tau) :
    HasDerivAt (fun sigma : ℝ => f (gamma sigma))
      ((NormedSpace.fromTangentSpace (f (gamma tau)))
        (mfderiv I (modelWithCornersSelf ℝ ℝ) f (gamma tau)
          (mfderiv (modelWithCornersSelf ℝ ℝ) I gamma tau (realTangentOne tau)))) tau := by
  exact hasDerivAt_comp_mfderiv_along I f gamma tau hf hgamma

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [T2Space M]
  [SigmaCompactSpace M] in
theorem le_on_ball_of_gradient_bound_on_open
    {g : SmoothRiemannianMetric I M} {f : M → ℝ} (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ f)
    {C Q r : ℝ} {z y : M} (hC : 0 ≤ C) (hQ : 0 < Q) (hr : 0 < r)
    (hsmall : C * (2 * r) * Real.sqrt Q < (Real.sqrt 2)⁻¹ - (Real.sqrt 3)⁻¹) (U : Set M)
    (hU : riemannianBallOf (I := I) g z (2 * r) ⊆ U)
    (hgrad : ∀ w ∈ U, 2 * Q ≤ f w → ∀ v : TangentSpace I w,
      |(NormedSpace.fromTangentSpace (f w))
        (mfderiv I (modelWithCornersSelf ℝ ℝ) f w v)| ≤
        2 * C * (f w * Real.sqrt (f w)) * Real.sqrt (g.inner w v v))
    (hz : f z ≤ Q)
    (hy : y ∈ riemannianClosedBallOf (I := I) g z r) :
    f y ≤ 3 * Q := by
  have hradpos : 0 < r := hr
  have hsqP : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  obtain ⟨gam, hgam, hgam0, hgam1, hspeed, hgamdist⟩ :=
    exists_path_lintegral_speed_lt_of_mem_closedBall (I := I) g (r := r)
      (eta := r) hr.le hr hy
  have hgamU : ∀ w ∈ Set.Icc (0 : ℝ) 1, gam w ∈ U := by
    intro w hw
    apply hU
    change riemannianEDistOf (I := I) g z (gam w) < ENNReal.ofReal (2 * r)
    rw [two_mul]
    exact hgamdist w hw
  have hspeed2 := hspeed.le
  rw [show r + r = 2 * r from by ring] at hspeed2
  have hbudnn : (0 : ℝ) ≤ 2 * r := by positivity
  have hkey : ∀ t ∈ Set.Icc (0 : ℝ) 1, f (gam t) ≤ 3 * Q := by
    have hcont : ContinuousOn (fun sig : ℝ => f (gam sig)) (Set.Icc 0 1) :=
      (hf.continuous.comp hgam.continuous).continuousOn
    refine Analysis.le_of_no_crossing (B := 2 * Q) (by linarith) hcont ?_
    intro uu vv h0u huv hv1 hge hstart hend
    have hsub : Set.Icc uu vv ⊆ Set.Icc (0 : ℝ) 1 := Icc_subset_Icc h0u hv1
    have hpos : ∀ w ∈ Set.Icc uu vv, 0 < f (gam w) := by
      intro w hw
      exact lt_of_lt_of_le (by linarith) (hge w hw)
    have hderiv : ∀ w ∈ Set.Icc uu vv,
        HasDerivAt (fun sig : ℝ => (Real.sqrt (f (gam sig)))⁻¹)
          (-(1 / (2 * Real.sqrt (f (gam w))) *
              (NormedSpace.fromTangentSpace (f (gam w)))
                (mfderiv I (modelWithCornersSelf ℝ ℝ) f (gam w)
                  (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w)))) /
              Real.sqrt (f (gam w)) ^ 2) w := by
      intro w hw
      exact hasDerivAt_inv_sqrt
        (hasDerivAt_comp (hf.mdifferentiableAt (by simp)) (hgam.mdifferentiableAt (by simp)))
        (hpos w hw)
    have hbdd : ∀ w ∈ Set.Icc uu vv,
        |-(1 / (2 * Real.sqrt (f (gam w))) *
            (NormedSpace.fromTangentSpace (f (gam w)))
              (mfderiv I (modelWithCornersSelf ℝ ℝ) f (gam w)
                (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w)))) /
            Real.sqrt (f (gam w)) ^ 2| ≤
          C * Real.sqrt (g.inner (gam w)
            (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))
            (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))) := by
      intro w hw
      refine abs_deriv_inv_sqrt_le (hpos w hw) ?_
      have hgd := hgrad (gam w) (hgamU w (hsub hw)) (hge w hw)
        (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))
      have hring : 2 * (C * Real.sqrt (g.inner (gam w)
            (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))
            (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w)))) *
          (f (gam w) * Real.sqrt (f (gam w))) =
        2 * C * (f (gam w) * Real.sqrt (f (gam w))) *
          Real.sqrt (g.inner (gam w)
            (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))
            (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))) := by
        ring
      rw [hring]
      exact hgd
    have hbud : |(Real.sqrt (f (gam vv)))⁻¹ -
        (Real.sqrt (f (gam uu)))⁻¹| ≤ C * (2 * r) :=
      Analysis.abs_sub_le_of_abs_deriv_le_mul_of_lintegral_le
        (f := fun sig : ℝ => (Real.sqrt (f (gam sig)))⁻¹)
        (a := uu) (b := vv)
        (v := fun w : ℝ => Real.sqrt (g.inner (gam w)
          (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))
          (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))))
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
    have hfin : C * (2 * r) < (Real.sqrt (2 * Q))⁻¹ - (Real.sqrt (3 * Q))⁻¹ := by
      rw [hgapEq, ← div_eq_mul_inv]
      exact (lt_div_iff₀ hsqP).mpr hsmall
    have hdrop : (Real.sqrt (2 * Q))⁻¹ - (Real.sqrt (3 * Q))⁻¹ ≤ C * (2 * r) := by
      refine le_trans ?_ hbud
      linarith [hA, hB, neg_le_abs ((Real.sqrt (f (gam vv)))⁻¹ -
        (Real.sqrt (f (gam uu)))⁻¹)]
    linarith
  have h1 := hkey 1 ⟨by norm_num, le_rfl⟩
  rwa [hgam1] at h1

end DifferentialGeometry.Geometry.Metric
