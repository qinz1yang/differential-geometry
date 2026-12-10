module

public import DifferentialGeometry.Geometry.Comparison.Soul.SbrGradient
public import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
public import DifferentialGeometry.Analysis.Calculus.UpperRightSlope
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LocalToGlobal
public import DifferentialGeometry.Geometry.Comparison.Soul.SbrDirectional
public import DifferentialGeometry.Geometry.Comparison.Soul.SoulAngles
public import DifferentialGeometry.Geometry.Comparison.Toponogov.PrescribedDistanceSupport

public section

section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Comparison.Soul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem unit_intrinsic_dist_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    {a b : ℝ} (hab : a ≤ b) :
    dist (intrinsicGeodesic g hEnorm p u a)
      (intrinsicGeodesic g hEnorm p u b) ≤ b - a := by
  have h := Exponential.intrinsicGeodesic_riemannianEDist_le g hEnorm p u hab
  rw [hu, Real.sqrt_one, one_mul] at h
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [DistanceSmoothing.riemannianEDist_toReal_eq_dist_of_isRiemannian (I := I),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using ht

private theorem affine_segment_distance_support
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (a b : ℝ) (hab : b ≠ a)
    (hmin : dist (intrinsicGeodesic g hEnorm p u a)
      (intrinsicGeodesic g hEnorm p u b) = |b - a|) :
    let sigma := intrinsicGeodesic g hEnorm p u
    ∃ rho : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ rho (sigma b) ∧
      rho (sigma b) = |b - a| ∧
      (∀ᶠ y in 𝓝 (sigma b), dist (sigma a) y ≤ rho y) ∧
      gradientFun g rho (sigma b) = |b - a|⁻¹ •
        ((b - a) • curveVelocity (I := I) sigma b) := by
  dsimp only
  let sigma := intrinsicGeodesic g hEnorm p u
  let z := sigma a
  let W : TangentSpace I z := (b - a) • curveVelocity (I := I) sigma a
  let eta := intrinsicGeodesic g hEnorm z W
  have hsigma : ContMDiff 𝓘(ℝ, ℝ) I ∞ sigma :=
    intrinsicGeodesic_contMDiff g hEnorm p u
  have heta : eta = fun t => sigma ((b - a) * t + a) := by
    funext t
    calc
      eta t = intrinsicGeodesic g hEnorm z
          (curveVelocity (I := I) sigma a) ((b - a) * t) :=
        intrinsicGeo_smul_apply g hEnorm z (curveVelocity (I := I) sigma a) (b - a) t
      _ = _ := (congrFun (Exponential.intrinsicGeodesic_continuation g hEnorm p u a)
        ((b - a) * t)).symm
  have htime : (b - a) * 1 + a = b := by ring
  have heta1 : eta 1 = sigma b := by
    simp only [heta, htime]
  have hspeed : g.inner z (curveVelocity (I := I) sigma a)
      (curveVelocity (I := I) sigma a) = 1 :=
    (Exponential.intrinsicGeodesic_speedSq_eq g hEnorm p u a).trans hu
  have hW : g.inner z W W = (b - a) ^ 2 := by
    dsimp only [W]
    rw [SmoothRiemannianMetric.metric_inner_smul_self, hspeed, mul_one]
  have hWpos : 0 < g.inner z W W := by
    rw [hW]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
  have hWmin : Real.sqrt (g.inner z W W) =
      (riemannianEDist I z (eta 1)).toReal := by
    rw [hW, Real.sqrt_sq_eq_abs, heta1, DistanceSmoothing.riemannianEDist_toReal_eq_dist_of_isRiemannian]
    exact hmin.symm
  have hvel : (curveVelocity (I := I) eta 1 : E) =
      (b - a) • (curveVelocity (I := I) sigma b : E) := by
    have h := curveVelocity_comp_affine (I := I) sigma (b - a) a 1
      (hsigma.contMDiffAt.mdifferentiableAt (by simp))
    rw [htime] at h
    rw [heta]
    exact h
  have hsupp := smooth_distance_upper_support_of_minimizing_exp g hEnorm z W hWpos hWmin
  change ∃ rho : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ rho (eta 1) ∧
    rho (eta 1) = Real.sqrt (g.inner z W W) ∧
    (∀ᶠ y in 𝓝 (eta 1), (riemannianEDist I z y).toReal ≤ rho y) ∧
    gradientFun g rho (eta 1) = (Real.sqrt (g.inner z W W))⁻¹ •
      curveVelocity (I := I) eta 1 at hsupp
  rw [heta1, hW, Real.sqrt_sq_eq_abs] at hsupp
  obtain ⟨rho, hrho, hvalue, hupper, hgrad⟩ := hsupp
  refine ⟨rho, hrho, hvalue, ?_, ?_⟩
  · simpa only [DistanceSmoothing.riemannianEDist_toReal_eq_dist_of_isRiemannian (I := I)] using hupper
  · change (gradientFun g rho (sigma b) : E) = _ at hgrad ⊢
    rw [hvel] at hgrad
    exact hgrad

theorem exists_two_endpoint_distance_upper_supports
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) (u : TangentSpace I p) (ell : ℝ)
    (hell : 0 < ell) (hu : g.inner p u u = 1)
    (hmin : dist p (intrinsicGeodesic g hEnorm p u ell) = ell) :
    let sigma := intrinsicGeodesic g hEnorm p u
    ∃ rho tau : M → ℝ,
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ rho p ∧
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ tau (sigma ell) ∧
      rho p + tau (sigma ell) = ell ∧
      (∀ᶠ z : M × M in 𝓝 (p, sigma ell), dist z.1 z.2 ≤ rho z.1 + tau z.2) ∧
      gradientFun g rho p = -u ∧
      gradientFun g tau (sigma ell) = curveVelocity (I := I) sigma ell := by
  dsimp only
  let sigma := intrinsicGeodesic g hEnorm p u
  let m : ℝ := ell / 2
  let z := sigma m
  have hm : 0 < m := half_pos hell
  have hmell : m < ell := half_lt_self hell
  have htwo : m + m = ell := by dsimp only [m]; ring
  have hsigma0 : sigma 0 = p := intrinsicGeodesic_zero g hEnorm p u
  have hleft : dist p z ≤ m := by
    have h := unit_intrinsic_dist_le g hEnorm p u hu hm.le
    simpa only [sigma, z, intrinsicGeodesic_zero, sub_zero] using h
  have hright : dist z (sigma ell) ≤ m := by
    have h := unit_intrinsic_dist_le g hEnorm p u hu hmell.le
    change dist z (sigma ell) ≤ ell - m at h
    linarith
  have htri : ell ≤ dist p z + dist z (sigma ell) := by
    calc
      ell = dist p (sigma ell) := hmin.symm
      _ ≤ dist p z + dist z (sigma ell) := dist_triangle p z (sigma ell)
  have hleftEq : dist z p = m := by rw [dist_comm]; linarith
  have hrightEq : dist z (sigma ell) = m := by linarith
  have hleftMin : dist (sigma m) (sigma 0) = |0 - m| := by
    rw [hsigma0, abs_of_neg (by linarith : 0 - m < 0)]
    change dist z p = -(0 - m)
    rw [hleftEq]
    ring
  have hrightMin : dist (sigma m) (sigma ell) = |ell - m| := by
    rw [abs_of_pos (sub_pos.mpr hmell)]
    change dist z (sigma ell) = ell - m
    linarith [hrightEq]
  obtain ⟨rho, hrho, hrhoval, hrhoupper, hrhograd⟩ :=
    affine_segment_distance_support g hEnorm p u hu m 0 hm.ne hleftMin
  obtain ⟨tau, htau, htauval, htauupper, htaugrad⟩ :=
    affine_segment_distance_support g hEnorm p u hu m ell hmell.ne' hrightMin
  have habsLeft : |0 - m| = m := by rw [zero_sub, abs_neg, abs_of_pos hm]
  have habsRight : |ell - m| = m := by
    rw [abs_of_pos (sub_pos.mpr hmell)]
    linarith
  simp only [intrinsicGeodesic_zero, habsLeft] at hrho hrhoval hrhoupper hrhograd
  rw [habsRight] at htauval htaugrad
  have hvel0 : (curveVelocity (I := I) sigma 0 : E) = (u : E) :=
    intrinsicGeodesic_mfderiv_zero g hEnorm p u
  dsimp only [sigma] at hvel0
  refine ⟨rho, tau, hrho, htau, by rw [hrhoval, htauval]; exact htwo, ?_, ?_, ?_⟩
  · filter_upwards [continuous_fst.continuousAt.eventually hrhoupper,
      continuous_snd.continuousAt.eventually htauupper] with w hw₁ hw₂
    have hx : dist w.1 z ≤ rho w.1 := by simpa only [dist_comm] using hw₁
    exact (dist_triangle w.1 z w.2).trans (add_le_add hx hw₂)
  · change (gradientFun g rho (intrinsicGeodesic g hEnorm p u 0) : E) = _ at hrhograd
    rw [intrinsicGeodesic_zero, hvel0, smul_smul] at hrhograd
    have hcoeff : m⁻¹ * (0 - m) = -1 := by field_simp [hm.ne']; ring
    simpa only [hcoeff, neg_one_smul] using hrhograd
  · change (gradientFun g tau (sigma ell) : E) = _ at htaugrad ⊢
    rw [smul_smul] at htaugrad
    have hcoeff : m⁻¹ * (ell - m) = 1 := by
      have heq : ell - m = m := by linarith
      rw [heq, inv_mul_cancel₀ hm.ne']
    simpa only [hcoeff, one_smul] using htaugrad

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem hasDerivWithinAt_comp_right
    (g : SmoothRiemannianMetric I M)
    {rho : M → ℝ} {xi : ℝ → M} {t : ℝ}
    (X : ℝ →L[ℝ] TangentSpace I (xi t))
    (hrho : MDifferentiableAt I 𝓘(ℝ, ℝ) rho (xi t))
    (hX : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I xi (Ici t) t X) :
    HasDerivWithinAt (fun s => rho (xi s))
      (g.inner (xi t) (gradientFun g rho (xi t)) (X 1)) (Ici t) t := by
  have hd := DifferentialGeometry.Analysis.Calculus.hasDerivWithinAt_comp_mfderivWithin
    I rho xi (Ici t) t hrho hX.mdifferentiableWithinAt
  have hXeq := hX.mfderivWithin (uniqueDiffWithinAt_Ici t).uniqueMDiffWithinAt
  apply hd.congr_deriv
  change mvfderiv (I := I) rho (xi t)
    (mfderivWithin 𝓘(ℝ, ℝ) I xi (Ici t) t (1 : ℝ)) =
      g.inner (xi t) (gradientFun g rho (xi t)) (X 1)
  rw [hXeq]
  exact (inner_gradientFun g rho (xi t) (X 1)).symm

theorem upper_right_first_variation_of_minimizing_geodesic
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) (u : TangentSpace I p) (ell : ℝ)
    (hell : 0 < ell) (hu : g.inner p u u = 1)
    (hmin : dist p (intrinsicGeodesic g hEnorm p u ell) = ell)
    (xi zeta : ℝ → M) (t : ℝ)
    (hxi : xi t = p) (hzeta : zeta t = intrinsicGeodesic g hEnorm p u ell)
    (X : ℝ →L[ℝ] TangentSpace I p)
    (Y : ℝ →L[ℝ] TangentSpace I (intrinsicGeodesic g hEnorm p u ell))
    (hX : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I xi (Ici t) t X)
    (hY : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I zeta (Ici t) t Y) :
    ∀ r : ℝ,
      -g.inner p (X 1) u +
        g.inner (intrinsicGeodesic g hEnorm p u ell) (Y 1)
          (curveVelocity (I := I) (intrinsicGeodesic g hEnorm p u) ell) < r →
      ∀ᶠ s in 𝓝[>] t, slope (fun s => dist (xi s) (zeta s)) t s < r := by
  obtain ⟨rho, tau, hrho, htau, hcontact, hupper, hgradRho, hgradTau⟩ :=
    exists_two_endpoint_distance_upper_supports g hEnorm p u ell hell hu hmin
  let sigma := intrinsicGeodesic g hEnorm p u
  let d : ℝ := -g.inner p (X 1) u +
    g.inner (sigma ell) (Y 1) (curveVelocity (I := I) sigma ell)
  have hRho : HasDerivWithinAt (fun s => rho (xi s))
      (-g.inner p (X 1) u) (Ici t) t := by
    have hd := hasDerivWithinAt_comp_right g (xi := xi) (t := t) (rho := rho) X
      (by rw [hxi]; exact hrho.mdifferentiableAt (by simp)) hX
    apply hd.congr_deriv
    rw [hxi, hgradRho, map_neg, neg_apply, g.symm p u (X 1)]
  have hTau : HasDerivWithinAt (fun s => tau (zeta s))
      (g.inner (sigma ell) (Y 1) (curveVelocity (I := I) sigma ell)) (Ici t) t := by
    have hd := hasDerivWithinAt_comp_right g (xi := zeta) (t := t) (rho := tau) Y
      (by rw [hzeta]; exact htau.mdifferentiableAt (by simp)) hY
    apply hd.congr_deriv
    rw [hzeta, hgradTau]
    exact g.symm (sigma ell) _ _
  let phi : ℝ → ℝ := fun s => rho (xi s) + tau (zeta s)
  have hphi : HasDerivWithinAt phi d (Ici t) t := hRho.add hTau
  have hvalue : phi t = dist (xi t) (zeta t) := by
    dsimp only [phi]
    rw [hxi, hzeta, hcontact, hmin]
  have hpair : ContinuousWithinAt (fun s => (xi s, zeta s)) (Ici t) t :=
    hX.continuousWithinAt.prodMk hY.continuousWithinAt
  have hupperWithin : ∀ᶠ s in 𝓝[Ici t] t,
      dist (xi s) (zeta s) ≤ phi s := by
    have hupper' : ∀ᶠ w : M × M in 𝓝 (xi t, zeta t),
        dist w.1 w.2 ≤ rho w.1 + tau w.2 := by
      simpa only [hxi, hzeta] using hupper
    exact hpair.eventually hupper'
  intro r hr
  exact Analysis.Calculus.eventually_right_slope_lt_of_upper_support hphi hvalue
    ((nhdsWithin_mono t Ioi_subset_Ici_self) hupperWithin) hr

end DifferentialGeometry.Geometry.Comparison.Soul
end
end

section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Connection.ParallelTransport

namespace DifferentialGeometry.Geometry.Comparison.Soul

private theorem antitoneOn_max_of_upper_right_slope_nonpos_on_pos
    {f : ℝ → ℝ} {a b eps : ℝ}
    (hf : ContinuousOn f (Icc a b)) (heps : 0 < eps)
    (hbound : ∀ t ∈ Ico a b, 0 < f t → ∀ r : ℝ, 0 < r →
      ∀ᶠ s in 𝓝[>] t, slope f t s < r) :
    AntitoneOn (fun t => max (f t) eps) (Icc a b) := by
  apply Analysis.Calculus.antitoneOn_of_upper_right_slope_nonpos
    (fun t ht => (hf t ht).max tendsto_const_nhds)
  intro t ht r hr
  by_cases hlarge : eps ≤ f t
  · have hpositive : 0 < f t := heps.trans_le hlarge
    filter_upwards [hbound t ht hpositive r hr, self_mem_nhdsWithin] with s hs hst
    have hts : 0 < s - t := sub_pos.mpr hst
    rw [slope_def_field] at hs
    have hnum : f s - f t < r * (s - t) := (div_lt_iff₀ hts).mp hs
    have hprod : 0 < r * (s - t) := mul_pos hr hts
    have hmax : max (f s) eps < r * (s - t) + f t :=
      max_lt_iff.mpr ⟨by linarith, by linarith⟩
    rw [slope_def_field, max_eq_left hlarge]
    apply (div_lt_iff₀ hts).mpr
    linarith
  · have hsmall : f t < eps := lt_of_not_ge hlarge
    have hnear : ∀ᶠ s in 𝓝[Icc a b] t, f s < eps :=
      (hf t (Ico_subset_Icc_self ht)).eventually (Iio_mem_nhds hsmall)
    have hright : ∀ᶠ s in 𝓝[>] t, f s < eps :=
      nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ht) hnear
    filter_upwards [hright] with s hs
    rw [slope_def_field]
    simpa only [max_eq_right hs.le, max_eq_right hsmall.le, sub_self, zero_div] using hr

theorem antitoneOn_of_upper_right_slope_nonpos_on_pos
    {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hnonneg : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hbound : ∀ t ∈ Ico a b, 0 < f t → ∀ r : ℝ, 0 < r →
      ∀ᶠ s in 𝓝[>] t, slope f t s < r) :
    AntitoneOn f (Icc a b) := by
  intro x hx y hy hxy
  by_contra hnot
  have hlt : f x < f y := lt_of_not_ge hnot
  have hypos : 0 < f y := (hnonneg x hx).trans_lt hlt
  have hanti := antitoneOn_max_of_upper_right_slope_nonpos_on_pos
    hf (half_pos hypos) hbound
  have hh : max (f y) (f y / 2) ≤ max (f x) (f y / 2) := hanti hx hy hxy
  have hmax : max (f x) (f y / 2) < f y :=
    max_lt_iff.mpr ⟨hlt, half_lt_self hypos⟩
  exact (not_lt_of_ge ((le_max_left (f y) (f y / 2)).trans hh)) hmax

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M]
  [IsRiemannianManifold I M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem tangent_cast_model_eq {p q : M} (h : p = q)
    (v : TangentSpace I p) : (h ▸ v : TangentSpace I q) = (v : E) := by
  cases h
  rfl

theorem antitoneOn_dist_of_right_first_variation_nonpos
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (xi zeta : ℝ → M) {a b : ℝ}
    (hxi : ContinuousOn xi (Icc a b)) (hzeta : ContinuousOn zeta (Icc a b))
    (X : (t : ℝ) → ℝ →L[ℝ] TangentSpace I (xi t))
    (Y : (t : ℝ) → ℝ →L[ℝ] TangentSpace I (zeta t))
    (hX : ∀ t ∈ Ico a b, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I xi (Ici t) t (X t))
    (hY : ∀ t ∈ Ico a b, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I zeta (Ici t) t (Y t))
    (hangle : ∀ t ∈ Ico a b, xi t ≠ zeta t →
      ∀ u : TangentSpace I (xi t), g.inner (xi t) u u = 1 →
      ∀ hend : intrinsicGeodesic g hEnorm (xi t) u (dist (xi t) (zeta t)) = zeta t,
        -g.inner (xi t) (X t 1) u + g.inner (zeta t) (Y t 1)
          (hend ▸ curveVelocity (I := I) (intrinsicGeodesic g hEnorm (xi t) u)
            (dist (xi t) (zeta t))) ≤ 0) :
    AntitoneOn (fun t => dist (xi t) (zeta t)) (Icc a b) := by
  apply antitoneOn_of_upper_right_slope_nonpos_on_pos
    (fun t ht => (hxi t ht).dist (hzeta t ht))
    (fun _ _ => dist_nonneg)
  intro t ht hpos r hr
  have hne : xi t ≠ zeta t := dist_pos.mp hpos
  obtain ⟨u, hu, hend⟩ := Exponential.soul_unit_minimizing_initial g hEnorm (xi t) (zeta t) hpos
  have hmin : dist (xi t)
      (intrinsicGeodesic g hEnorm (xi t) u (dist (xi t) (zeta t))) =
        dist (xi t) (zeta t) := by rw [hend]
  have hcoeff := hangle t ht hne u hu hend
  rw [tangent_cast_model_eq] at hcoeff
  have hcoeff' :
      -g.inner (xi t) (X t 1) u +
        g.inner (intrinsicGeodesic g hEnorm (xi t) u (dist (xi t) (zeta t))) (Y t 1)
          (curveVelocity (I := I) (intrinsicGeodesic g hEnorm (xi t) u)
            (dist (xi t) (zeta t))) ≤ 0 := by
    rw [hend]
    exact hcoeff
  exact upper_right_first_variation_of_minimizing_geodesic g hEnorm (xi t) u
    (dist (xi t) (zeta t)) hpos hu hmin xi zeta t rfl hend.symm
    (X t) (Y t) (hX t ht) (hY t ht) r (hcoeff'.trans_lt hr)

end DifferentialGeometry.Geometry.Comparison.Soul
end
end

section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Connection.ParallelTransport

namespace DifferentialGeometry.Geometry.Comparison.Soul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem inner_normalized_support_nonneg_of_le_intrinsic_level
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (F : M → ℝ) (p : M) (G : TangentSpace I p)
    (hsupport : ∀ v : TangentSpace I p,
      intrinsicRightDerivative g hEnorm F p v ≤ g.inner p G v)
    (v : TangentSpace I p)
    (hconc : ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (t : ℝ) (ht : 0 < t)
    (hlevel : F p ≤ F (intrinsicGeodesic g hEnorm p v t)) :
    0 ≤ g.inner p ((g.inner p G G)⁻¹ • G) v := by
  have hsec := slope_le_intrinsicRightDerivative g hEnorm F p v hconc ht
  have hpos : 0 ≤ (F (intrinsicGeodesic g hEnorm p v t) - F p) / t :=
    div_nonneg (sub_nonneg.mpr hlevel) ht.le
  have hinner : 0 ≤ g.inner p G v := hpos.trans (hsec.trans (hsupport v))
  rw [map_smul, _root_.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (DifferentialGeometry.metric_inner_self_nonneg g p G)) hinner

theorem antitoneOn_dist_of_normalized_gradient_right_derivatives
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (F : M → ℝ)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (G : (p : M) → TangentSpace I p)
    (hsupport : ∀ (p : M) (v : TangentSpace I p),
      intrinsicRightDerivative g hEnorm F p v ≤ g.inner p (G p) v)
    (xi zeta : ℝ → M) {a b : ℝ}
    (hxi : ContinuousOn xi (Icc a b)) (hzeta : ContinuousOn zeta (Icc a b))
    (hX : ∀ t ∈ Ico a b, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I xi (Ici t) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((g.inner (xi t) (G (xi t)) (G (xi t)))⁻¹ • G (xi t))))
    (hY : ∀ t ∈ Ico a b, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I zeta (Ici t) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((g.inner (zeta t) (G (zeta t)) (G (zeta t)))⁻¹ • G (zeta t))))
    (hlevel : ∀ t ∈ Ico a b, F (xi t) = F (zeta t)) :
    AntitoneOn (fun t => dist (xi t) (zeta t)) (Icc a b) := by
  apply antitoneOn_dist_of_right_first_variation_nonpos g hEnorm xi zeta hxi hzeta
    (fun t => (1 : ℝ →L[ℝ] ℝ).smulRight
      ((g.inner (xi t) (G (xi t)) (G (xi t)))⁻¹ • G (xi t)))
    (fun t => (1 : ℝ →L[ℝ] ℝ).smulRight
      ((g.inner (zeta t) (G (zeta t)) (G (zeta t)))⁻¹ • G (zeta t))) hX hY
  intro t ht hne u _hu hend
  let ell := dist (xi t) (zeta t)
  let gamma := intrinsicGeodesic g hEnorm (xi t) u
  have hgammaEnd : gamma ell = zeta t := hend
  have hell : 0 < ell := dist_pos.mpr hne
  have hx := inner_normalized_support_nonneg_of_le_intrinsic_level
    g hEnorm F (xi t) (G (xi t)) (hsupport (xi t)) u (hconc (xi t) u)
      ell hell (by rw [hend]; exact (hlevel t ht).le)
  have hback : intrinsicGeodesic g hEnorm (gamma ell)
      (-curveVelocity (I := I) gamma ell) ell = xi t := by
    calc
      _ = intrinsicGeodesic g hEnorm (gamma ell)
          (curveVelocity (I := I) gamma ell) (-ell) := by
        simpa only [neg_one_smul, neg_one_mul] using
          intrinsicGeo_smul_apply g hEnorm (gamma ell)
            (curveVelocity (I := I) gamma ell) (-1) ell
      _ = gamma (-ell + ell) :=
        (congrFun (Exponential.intrinsicGeodesic_continuation g hEnorm (xi t) u ell) (-ell)).symm
      _ = xi t := by simp only [neg_add_cancel, gamma, intrinsicGeodesic_zero]
  have hy0 := inner_normalized_support_nonneg_of_le_intrinsic_level
    g hEnorm F (gamma ell) (G (gamma ell)) (hsupport (gamma ell))
      (-curveVelocity (I := I) gamma ell)
      (hconc (gamma ell) (-curveVelocity (I := I) gamma ell)) ell hell
      (by rw [hback, hgammaEnd]; exact (hlevel t ht).ge)
  rw [map_neg] at hy0
  have hy (q : M) (h : gamma ell = q) :
      g.inner q ((g.inner q (G q) (G q))⁻¹ • G q)
        (h ▸ curveVelocity (I := I) gamma ell) ≤ 0 := by
    cases h
    exact neg_nonneg.mp hy0
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  exact add_nonpos (neg_nonpos.mpr hx) (hy (zeta t) hgammaEnd)

theorem antitoneOn_dist_fixed_of_normalized_gradient_right_derivative
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (F : M → ℝ)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (G : (p : M) → TangentSpace I p)
    (hsupport : ∀ (p : M) (v : TangentSpace I p),
      intrinsicRightDerivative g hEnorm F p v ≤ g.inner p (G p) v)
    (xi : ℝ → M) {a b : ℝ} (hxi : ContinuousOn xi (Icc a b))
    (hX : ∀ t ∈ Ico a b, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I xi (Ici t) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((g.inner (xi t) (G (xi t)) (G (xi t)))⁻¹ • G (xi t))))
    (q : M) (hlevel : ∀ t ∈ Ico a b, F (xi t) ≤ F q) :
    AntitoneOn (fun t => dist (xi t) q) (Icc a b) := by
  apply antitoneOn_dist_of_right_first_variation_nonpos g hEnorm xi (fun _ => q)
    hxi continuousOn_const
    (fun t => (1 : ℝ →L[ℝ] ℝ).smulRight
      ((g.inner (xi t) (G (xi t)) (G (xi t)))⁻¹ • G (xi t)))
    (fun _ => (0 : ℝ →L[ℝ] TangentSpace I q)) hX
    (fun t _ => hasMFDerivWithinAt_const q (Ici t) t)
  intro t ht hne u _hu hend
  have hx := inner_normalized_support_nonneg_of_le_intrinsic_level
    g hEnorm F (xi t) (G (xi t)) (hsupport (xi t)) u (hconc (xi t) u)
      (dist (xi t) q) (dist_pos.mpr hne) (by rw [hend]; exact hlevel t ht)
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul,
    map_zero, zero_apply, add_zero]
  exact neg_nonpos.mpr hx

end DifferentialGeometry.Geometry.Comparison.Soul
end
end

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
  (hconc : ∀ (p : M) (v : TangentSpace I p),
    ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))

theorem antitoneOn_dist_normalized_intrinsicGeneralizedGradient
    (xi zeta : ℝ → M) {a b : ℝ}
    (hxi : ContinuousOn xi (Icc a b)) (hzeta : ContinuousOn zeta (Icc a b))
    (hX : ∀ t ∈ Ico a b,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (xi t)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I xi (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (xi t) G G)⁻¹ • G)))
    (hY : ∀ t ∈ Ico a b,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (zeta t)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I zeta (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (zeta t) G G)⁻¹ • G)))
    (hlevel : ∀ t ∈ Ico a b, F (xi t) = F (zeta t)) :
    AntitoneOn (fun t => dist (xi t) (zeta t)) (Icc a b) := by
  apply antitoneOn_dist_of_normalized_gradient_right_derivatives g hEnorm F hconc
    (intrinsicGeneralizedGradient g hEnorm hF hconc)
    (fun p => (intrinsicGeneralizedGradient_spec g hEnorm hF hconc p).1)
    xi zeta hxi hzeta ?_ ?_ hlevel
  · intro t ht
    exact (hX t ht).congr_mfderiv
      (ContinuousLinearMap.smulRight_one_eq_toSpanSingleton ℝ _).symm
  · intro t ht
    exact (hY t ht).congr_mfderiv
      (ContinuousLinearMap.smulRight_one_eq_toSpanSingleton ℝ _).symm

theorem antitoneOn_dist_fixed_normalized_intrinsicGeneralizedGradient
    (xi : ℝ → M) {a b : ℝ} (hxi : ContinuousOn xi (Icc a b))
    (hX : ∀ t ∈ Ico a b,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (xi t)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I xi (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (xi t) G G)⁻¹ • G)))
    (q : M) (hlevel : ∀ t ∈ Ico a b, F (xi t) ≤ F q) :
    AntitoneOn (fun t => dist (xi t) q) (Icc a b) := by
  apply antitoneOn_dist_fixed_of_normalized_gradient_right_derivative g hEnorm F hconc
    (intrinsicGeneralizedGradient g hEnorm hF hconc)
    (fun p => (intrinsicGeneralizedGradient_spec g hEnorm hF hconc p).1)
    xi hxi ?_ q hlevel
  intro t ht
  exact (hX t ht).congr_mfderiv
    (ContinuousLinearMap.smulRight_one_eq_toSpanSingleton ℝ _).symm

theorem eqOn_normalized_intrinsicGeneralizedGradient_curves
    (xi zeta : ℝ → M) {a b : ℝ}
    (hxi : ContinuousOn xi (Icc a b)) (hzeta : ContinuousOn zeta (Icc a b))
    (hX : ∀ t ∈ Ico a b,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (xi t)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I xi (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (xi t) G G)⁻¹ • G)))
    (hY : ∀ t ∈ Ico a b,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (zeta t)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I zeta (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (zeta t) G G)⁻¹ • G)))
    (hlevel : ∀ t ∈ Ico a b, F (xi t) = F (zeta t))
    (hinitial : xi a = zeta a) : EqOn xi zeta (Icc a b) := by
  have hdist := antitoneOn_dist_normalized_intrinsicGeneralizedGradient g hEnorm hF hconc
    xi zeta hxi hzeta hX hY hlevel
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hd := hdist ha ht ht.1
  change dist (xi t) (zeta t) ≤ dist (xi a) (zeta a) at hd
  rw [hinitial, dist_self] at hd
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

theorem eqOn_normalized_intrinsicGeneralizedGradient_overlap
    (xi zeta : ℝ → M) {a b₁ b₂ : ℝ}
    (hxi : ContinuousOn xi (Icc a b₁)) (hzeta : ContinuousOn zeta (Icc a b₂))
    (hX : ∀ t ∈ Ico a b₁,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (xi t)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I xi (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (xi t) G G)⁻¹ • G)))
    (hY : ∀ t ∈ Ico a b₂,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (zeta t)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I zeta (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (zeta t) G G)⁻¹ • G)))
    (hxiLevel : ∀ t ∈ Ico a b₁, F (xi t) = t)
    (hzetaLevel : ∀ t ∈ Ico a b₂, F (zeta t) = t)
    (hinitial : xi a = zeta a) : EqOn xi zeta (Icc a (min b₁ b₂)) := by
  apply eqOn_normalized_intrinsicGeneralizedGradient_curves g hEnorm hF hconc xi zeta
    (hxi.mono (fun _ ht => ⟨ht.1, ht.2.trans (min_le_left b₁ b₂)⟩))
    (hzeta.mono (fun _ ht => ⟨ht.1, ht.2.trans (min_le_right b₁ b₂)⟩))
    (fun t ht => hX t ⟨ht.1, ht.2.trans_le (min_le_left b₁ b₂)⟩)
    (fun t ht => hY t ⟨ht.1, ht.2.trans_le (min_le_right b₁ b₂)⟩)
    ?_ hinitial
  intro t ht
  exact (hxiLevel t ⟨ht.1, ht.2.trans_le (min_le_left b₁ b₂)⟩).trans
    (hzetaLevel t ⟨ht.1, ht.2.trans_le (min_le_right b₁ b₂)⟩).symm

end DifferentialGeometry.Geometry.Comparison.Soul
