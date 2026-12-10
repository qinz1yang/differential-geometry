module

public import DifferentialGeometry.Geometry.Comparison.Toponogov.CompleteMetricSegment
public import DifferentialGeometry.Geometry.Comparison.Ends.Collar
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornDeepMinimizers
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornIntrinsicRays
public import DifferentialGeometry.Geometry.Comparison.Ends.Shortcut
public import DifferentialGeometry.Geometry.Comparison.Ends.Rays
public import DifferentialGeometry.Geometry.Metric.CompleteMetricExists
public import DifferentialGeometry.Geometry.Metric.Distance.CompactMinimizer
public import DifferentialGeometry.Geometry.Curvature.Metric.SectionalCone
public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
public import DifferentialGeometry.Geometry.Comparison.Toponogov.CompleteShortening
public import DifferentialGeometry.Geometry.Comparison.Toponogov.SquaredDistanceConvexity
public import DifferentialGeometry.Geometry.Comparison.Toponogov.LowerCurvatureCoshSupport
public import DifferentialGeometry.Geometry.Comparison.Toponogov.CalabiTail
public import DifferentialGeometry.Geometry.Comparison.Toponogov.SharpRadialHessian
import all DifferentialGeometry.Geometry.Exponential.Inverse.Radius

public section
section

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set Topology
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Variation.Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem calabiDist_sharp_hess_support_on_minimizing_lens
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M}
    (hsec : ∀ y : M, riemannianEDist I O y + riemannianEDist I y x =
        riemannianEDist I O x →
      metricRm04At (I := I) g y ∈ tensor04SectionalNonnegativeCone (I := I) (M := M))
    (hOx : O ≠ x) (hfin : riemannianEDist I O x ≠ (⊤ : ENNReal))
    (s : Real) (hs : 0 < s) (hs_half : s ≤ 1 / 2) :
    let r := (riemannianEDist I O x).toReal
    ∃ rho : M → Real, ∃ U : Set M,
      IsOpen U ∧ x ∈ U ∧ ContMDiffOn I 𝓘(Real, Real) ∞ rho U ∧
      rho x = r ∧
      (∀ᶠ y in nhds x, (riemannianEDist I O y).toReal ≤ rho y) ∧
      ∀ Y : TangentSpace I x,
        hessFun (I := I) g rho x Y Y ≤
          (g.inner x Y Y -
            (g.inner x (gradientFun (I := I) g rho x) Y) ^ 2) / ((1 - s) * r) := by
  dsimp only
  let r : Real := (riemannianEDist I O x).toReal
  have hdist_ne : riemannianEDist I O x ≠ 0 := by
    intro hzero
    exact hOx (Exponential.riemannianEDist_eq_zero_imp_eq (I := I) O x hzero)
  have hr : 0 < r := ENNReal.toReal_pos hdist_ne hfin
  obtain ⟨v, hexp, hlen⟩ := Exponential.minExp_of_ne_top (I := I) g hEnorm O x hfin
  obtain ⟨tail, _hleft, hell⟩ :=
    exists_calabiTail_fraction (I := I) g hEnorm v hexp hlen hr rfl s hs hs_half
  let rho : M → Real := fun y =>
    tail.initialLength + Exponential.Inverse.branchRadius (I := I) g tail.branch y
  have hrad_x :
      Exponential.Inverse.branchRadius (I := I) g tail.branch x = tail.terminalLength := by
    calc
      Exponential.Inverse.branchRadius (I := I) g tail.branch x =
          Exponential.Inverse.branchRadius (I := I) g tail.branch
            (expMapIntrinsic (I := I) g hEnorm tail.splitPoint tail.endpointVector) :=
        congrArg (Exponential.Inverse.branchRadius (I := I) g tail.branch) tail.exp_eq.symm
      _ = Real.sqrt (g.inner tail.splitPoint tail.endpointVector tail.endpointVector) :=
        Exponential.Inverse.branchRadius_exp (I := I) tail.branch tail.source_mem
      _ = tail.terminalLength := tail.endpointVector_norm
  have hrho_x : rho x = r := by
    dsimp only [rho]
    rw [hrad_x, tail.length_sum]
  have hupper : ∀ᶠ y in nhds x, (riemannianEDist I O y).toReal ≤ rho y := by
    filter_upwards [tail.branch.hom.open_target.mem_nhds tail.target_mem] with y hy
    have hdist : riemannianEDist I O y ≤
        ENNReal.ofReal tail.initialLength + ENNReal.ofReal (Exponential.Inverse.branchRadius (I := I) g tail.branch y) :=
      Manifold.riemannianEDist_triangle.trans
        (add_le_add tail.initial_edist.le (tail.branch.edist_le_radius hy))
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hdist
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal tail.initialLength_nonneg,
      ENNReal.toReal_ofReal (show 0 ≤ Exponential.Inverse.branchRadius (I := I) g tail.branch y
        from Real.sqrt_nonneg _)] at hreal
  have hpx_upper :
      riemannianEDist I tail.splitPoint x ≤ ENNReal.ofReal tail.terminalLength := by
    have h := tail.branch.edist_le_radius tail.target_mem
    rw [hrad_x] at h
    exact h
  have hfull : riemannianEDist I O x = ENNReal.ofReal r := by
    dsimp only [r]
    exact (ENNReal.ofReal_toReal hfin).symm
  have hsplit :
      ENNReal.ofReal r =
        ENNReal.ofReal tail.initialLength + ENNReal.ofReal tail.terminalLength := by
    rw [← ENNReal.ofReal_add tail.initialLength_nonneg tail.terminalLength_pos.le, tail.length_sum]
  have hpx_lower :
      ENNReal.ofReal tail.terminalLength ≤ riemannianEDist I tail.splitPoint x := by
    apply (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    calc
      ENNReal.ofReal tail.initialLength + ENNReal.ofReal tail.terminalLength =
          ENNReal.ofReal r := hsplit.symm
      _ = riemannianEDist I O x := hfull.symm
      _ ≤ riemannianEDist I O tail.splitPoint + riemannianEDist I tail.splitPoint x :=
        riemannianEDist_triangle
      _ = ENNReal.ofReal tail.initialLength + riemannianEDist I tail.splitPoint x := by
        rw [tail.initial_edist]
  have hpx :
      riemannianEDist I tail.splitPoint x = ENNReal.ofReal tail.terminalLength :=
    le_antisymm hpx_upper hpx_lower
  have hu_sq : g.inner tail.splitPoint tail.endpointVector tail.endpointVector = tail.terminalLength ^ 2 := by
    have hsq := Real.sq_sqrt
      (metric_inner_self_nonneg (I := I) g tail.splitPoint tail.endpointVector)
    rw [tail.endpointVector_norm] at hsq
    exact hsq.symm
  let e : TangentSpace I tail.splitPoint := tail.terminalLength⁻¹ • tail.endpointVector
  have he_unit : g.inner tail.splitPoint e e = 1 := by
    dsimp only [e]
    rw [SmoothRiemannianMetric.metric_inner_smul_self (I := I) g tail.splitPoint, hu_sq]
    field_simp [tail.terminalLength_pos.ne']
  have hscale : tail.terminalLength • e = tail.endpointVector := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_smul]
  let gamma : Real → M :=
    intrinsicGeodesic (I := I) g hEnorm tail.splitPoint e
  have hend : gamma tail.terminalLength = x := by
    dsimp only [gamma]
    rw [← intrinsicGeodesic_smul (I := I) g hEnorm tail.splitPoint e tail.terminalLength,
      hscale, ← expMapIntrinsic_def]
    exact tail.exp_eq
  have hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Set.Icc 0 tail.terminalLength) →
      eta 0 = tail.splitPoint → eta tail.terminalLength = gamma tail.terminalLength →
      arcLength (I := I) g gamma 0 tail.terminalLength ≤
        arcLength (I := I) g eta 0 tail.terminalLength := by
    intro eta heta heta0 hetaell
    have heta_end : eta tail.terminalLength = x := hetaell.trans hend
    have heta_nonneg : 0 ≤ arcLength (I := I) g eta 0 tail.terminalLength := by
      unfold arcLength
      exact intervalIntegral.integral_nonneg tail.terminalLength_pos.le
        (fun _ _ => Real.sqrt_nonneg _)
    have hed :
        riemannianEDist I (eta 0) (eta tail.terminalLength) ≤
          ENNReal.ofReal (arcLength (I := I) g eta 0 tail.terminalLength) :=
      Comparison.Variation.Curve.riemannianEDist_le_arcLength
        (I := I) g tail.terminalLength_pos.le heta
        (fun t _ => hEnorm (eta t) _)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    have hell_le : tail.terminalLength ≤ arcLength (I := I) g eta 0 tail.terminalLength := by
      rw [heta0, heta_end, hpx, ENNReal.toReal_ofReal tail.terminalLength_pos.le,
        ENNReal.toReal_ofReal heta_nonneg] at hreal
      exact hreal
    dsimp only [gamma]
    rw [HalfSquaredDistance.arcLength_radial (I := I) g hEnorm tail.splitPoint e,
      he_unit, Real.sqrt_one, sub_zero, mul_one]
    exact hell_le
  have hsrc :
      tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint
          (tail.terminalLength • e) ∈ tail.branch.hom.source := by
    rw [hscale]
    with_unfolding_all exact tail.source_mem
  have hsec_tail : ∀ t ∈ Set.Icc (0 : Real) tail.terminalLength,
      metricRm04At (I := I) g (gamma t) ∈
        tensor04SectionalNonnegativeCone (I := I) (M := M) := by
    intro t ht
    apply hsec (gamma t)
    have hleft : riemannianEDist I tail.splitPoint (gamma t) ≤ ENNReal.ofReal t := by
      simpa only [intrinsicGeodesic_zero, he_unit, Real.sqrt_one, one_mul, sub_zero] using
        Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm tail.splitPoint e
          (s := (0 : ℝ)) (t := t) ht.1
    have hright : riemannianEDist I (gamma t) x ≤ ENNReal.ofReal (tail.terminalLength - t) := by
      calc
        riemannianEDist I (gamma t) x =
            riemannianEDist I (gamma t) (gamma tail.terminalLength) :=
          congrArg (riemannianEDist I (gamma t)) hend.symm
        _ ≤ ENNReal.ofReal (tail.terminalLength - t) := by
          simpa only [he_unit, Real.sqrt_one, one_mul] using
            Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm tail.splitPoint e
              (s := t) (t := tail.terminalLength) ht.2
    refine le_antisymm ?_ Manifold.riemannianEDist_triangle
    have htriangle : riemannianEDist I O (gamma t) ≤
        riemannianEDist I O tail.splitPoint +
          riemannianEDist I tail.splitPoint (gamma t) :=
      Manifold.riemannianEDist_triangle
    calc
      _ ≤ (riemannianEDist I O tail.splitPoint + riemannianEDist I tail.splitPoint (gamma t)) +
          riemannianEDist I (gamma t) x :=
        add_le_add htriangle (le_refl _)
      _ ≤ (ENNReal.ofReal tail.initialLength + ENNReal.ofReal t) +
          ENNReal.ofReal (tail.terminalLength - t) :=
        add_le_add (add_le_add tail.initial_edist.le hleft) hright
      _ = ENNReal.ofReal (tail.initialLength + tail.terminalLength) := by
        rw [← ENNReal.ofReal_add tail.initialLength_nonneg ht.1,
          ← ENNReal.ofReal_add (add_nonneg tail.initialLength_nonneg ht.1) (sub_nonneg.mpr ht.2)]
        congr 1
        ring
      _ = riemannianEDist I O x := by rw [tail.length_sum]; exact hfull.symm
  have hend' :
      intrinsicGeodesic (I := I) g hEnorm tail.splitPoint (tail.terminalLength • e) 1 = x := by
    rw [hscale, ← expMapIntrinsic_def]
    exact tail.exp_eq
  have hcomp :=
    Comparison.Toponogov.branchHess_gradient_le_of_minimizing_of_sectional_curvature_nonnegative
      (I := I) g hEnorm tail.splitPoint e tail.terminalLength tail.branch tail.terminalLength_pos he_unit
        hsrc hmin hsec_tail
  rw [hend'] at hcomp
  obtain ⟨U, hUopen, hxU, hbrU⟩ :=
    Exponential.Inverse.branchRadius_open (I := I) tail.branch tail.source_mem
      (Real.sqrt_pos.mp (tail.endpointVector_norm.symm ▸ tail.terminalLength_pos))
  rw [tail.exp_eq] at hxU
  have hhess := hessFun_add_const (I := I) g tail.initialLength hUopen hbrU hxU
  have hbrDiff := (hbrU x hxU).contMDiffAt (hUopen.mem_nhds hxU) |>.mdifferentiableAt
    (by simp)
  have hgrad : gradientFun (I := I) g rho x =
      gradientFun (I := I) g (Exponential.Inverse.branchRadius (I := I) g tail.branch) x := by
    dsimp only [rho]
    rw [gradientFun_add (I := I) g mdifferentiableAt_const hbrDiff,
      gradientFun_const, zero_add]
  refine ⟨rho, U, hUopen, hxU, contMDiffOn_const.add hbrU,
    hrho_x, hupper, ?_⟩
  intro Y
  change hessFun (I := I) g
    (fun y => tail.initialLength + Exponential.Inverse.branchRadius (I := I) g tail.branch y) x Y Y ≤ _
  rw [hhess, hgrad, ← hell]
  exact hcomp Y

end DifferentialGeometry.Geometry.Comparison
end
end

section

open DifferentialGeometry.Geometry.Comparison

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Variation.Curve
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem convexOn_sq_sub_sq_of_sectional_nonnegative_on_minimizing_lenses
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p q : M) (u : TangentSpace I q) (hu : g.inner q u u = 1)
    {D : Set ℝ} (hD : Convex ℝ D)
    (hsec : ∀ t ∈ interior D, ∀ y : M,
      riemannianEDist I p y +
        riemannianEDist I y (intrinsicGeodesic (I := I) g hEnorm q u t) =
        riemannianEDist I p (intrinsicGeodesic (I := I) g hEnorm q u t) →
      metricRm04At (I := I) g y ∈ tensor04SectionalNonnegativeCone (I := I) (M := M)) :
    ConvexOn ℝ D (fun t => t ^ 2 -
      (riemannianEDist I p (intrinsicGeodesic (I := I) g hEnorm q u t)).toReal ^ 2) := by
  let gamma : ℝ → M := intrinsicGeodesic (I := I) g hEnorm q u
  have hgamma : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm q u
  have hgeo : DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesic (I := I) g gamma :=
    intrinsicGeodesic_isGeodesic (I := I) g hEnorm q u
  have hspeed (t : ℝ) : g.inner (gamma t)
      (ParallelTransport.curveVelocity (I := I) gamma t) (ParallelTransport.curveVelocity (I := I) gamma t) = 1 := by
    exact (Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm q u t).trans hu
  have hdistCont : Continuous (fun t => (riemannianEDist I p (gamma t)).toReal) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (ENNReal.continuousAt_toReal (Exponential.riemannianEDist_ne_top (I := I) p (gamma t))).comp
      (f := fun z : ℝ => riemannianEDist I p (gamma z))
    simpa only [Function.comp_def, riemannianEDist_comm] using
      ((Exponential.continuous_riemannianEDist_to (I := I) p).comp hgamma.continuous).continuousAt
  apply convexOn_of_approx_lower_support
    (f := fun t => t ^ 2 - (riemannianEDist I p (gamma t)).toReal ^ 2) hD
    ((continuous_id.pow 2).sub (hdistCont.pow 2)).continuousOn
  intro x hxD epsilon hepsilon
  by_cases hpx : p = gamma x
  · refine ⟨fun t => 2 * x * t - x ^ 2, by fun_prop, ?_, ?_, ?_⟩
    · change 2 * x * x - x ^ 2 = x ^ 2 - (riemannianEDist I p (gamma x)).toReal ^ 2
      rw [hpx, riemannianEDist_self, ENNReal.toReal_zero]
      ring
    · apply Filter.Eventually.of_forall
      intro t
      have hle := intrinsicGeodesic_riemannianEDist_toReal_le_abs_sub_of_unit (I := I) g hEnorm q u hu x t
      change (riemannianEDist I (gamma x) (gamma t)).toReal ≤ |t - x| at hle
      change 2 * x * t - x ^ 2 ≤ t ^ 2 - (riemannianEDist I p (gamma t)).toReal ^ 2
      rw [hpx]
      have hsq := mul_self_le_mul_self ENNReal.toReal_nonneg hle
      nlinarith [sq_abs (t - x)]
    · have hd : deriv (fun t : ℝ => 2 * x * t - x ^ 2) = fun _ => 2 * x := by
        funext t
        simpa only [mul_one] using!
          (((hasDerivAt_id t).const_mul (2 * x)).sub_const (x ^ 2)).deriv
      rw [hd, deriv_const]
      linarith
  · let delta : ℝ := min epsilon 1
    have hdelta : 0 < delta := lt_min hepsilon zero_lt_one
    have hdelta_one : delta ≤ 1 := min_le_right _ _
    have hdelta_epsilon : delta ≤ epsilon := min_le_left _ _
    have hdelta_two : 0 < 2 + delta := by linarith
    let s : ℝ := delta / (2 + delta)
    have hs : 0 < s := div_pos hdelta hdelta_two
    have hs_half : s ≤ 1 / 2 := by
      apply (div_le_iff₀ hdelta_two).2
      linarith
    have hs_one : s < 1 := lt_of_le_of_lt hs_half (by norm_num)
    let r : ℝ := (riemannianEDist I p (gamma x)).toReal
    have hfin := Exponential.riemannianEDist_ne_top (I := I) p (gamma x)
    have hdist_ne : riemannianEDist I p (gamma x) ≠ 0 := by
      intro hzero
      exact hpx (Exponential.riemannianEDist_eq_zero_imp_eq (I := I) p (gamma x) hzero)
    have hr : 0 < r := ENNReal.toReal_pos hdist_ne hfin
    obtain ⟨rho, U, hU, hxU, hrho, hvalue, hupper, hhess⟩ :=
      calabiDist_sharp_hess_support_on_minimizing_lens (I := I) g hEnorm (hsec x hxD) hpx hfin s hs hs_half
    let w : ℝ → ℝ := fun t => rho (gamma t)
    have hw : ContDiffAt ℝ 2 w x := by
      have h := ((hrho (gamma x) hxU).contMDiffAt (hU.mem_nhds hxU)).comp
        x hgamma.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp h).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    change w x = r at hvalue
    refine ⟨fun t => t ^ 2 - w t ^ 2, contDiffAt_id.pow 2 |>.sub (hw.pow 2), ?_, ?_, ?_⟩
    · change x ^ 2 - w x ^ 2 = x ^ 2 - r ^ 2
      rw [hvalue]
    · filter_upwards [hgamma.continuous.continuousAt.eventually hupper] with t ht
      have hsq := mul_self_le_mul_self ENNReal.toReal_nonneg ht
      change t ^ 2 - w t ^ 2 ≤ t ^ 2 - (riemannianEDist I p (gamma t)).toReal ^ 2
      dsimp only [w]
      nlinarith
    · have hfirst : deriv w x =
          g.inner (gamma x) (gradientFun (I := I) g rho (gamma x))
            (ParallelTransport.curveVelocity (I := I) gamma x) := by
        rw [inner_gradientFun]
        have hd := DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along
          I rho gamma x
          (((hrho (gamma x) hxU).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))
          (hgamma.contMDiffAt.mdifferentiableAt (by simp))
        with_unfolding_all exact hd.deriv
      have hsecond : deriv (deriv w) x =
          hessFun (I := I) g rho (gamma x)
            (ParallelTransport.curveVelocity (I := I) gamma x) (ParallelTransport.curveVelocity (I := I) gamma x) := by
        exact Hessian.deriv2_comp_geo_on (I := I) g hU hrho hgamma hgeo hxU
      have hbound := hhess (ParallelTransport.curveVelocity (I := I) gamma x)
      rw [hspeed x, ← hfirst, ← hsecond] at hbound
      change deriv (deriv w) x ≤ (1 - (deriv w x) ^ 2) / ((1 - s) * r) at hbound
      have hden_pos : 0 < (1 - s) * r := mul_pos (sub_pos.mpr hs_one) hr
      have hden : ((1 - s) * r) * (2 + delta) = 2 * r := by
        dsimp only [s]
        field_simp
        ring
      have hscaled : 2 * r * deriv (deriv w) x ≤
          (1 - (deriv w x) ^ 2) * (2 + delta) := by
        calc
          _ = (deriv (deriv w) x * ((1 - s) * r)) * (2 + delta) := by
            linear_combination -(deriv (deriv w) x) * hden
          _ ≤ _ := mul_le_mul_of_nonneg_right
            ((le_div_iff₀ hden_pos).1 hbound) hdelta_two.le
      rw [second_deriv_id_sq_sub_sq hw, hvalue]
      nlinarith [mul_nonneg hdelta.le (sq_nonneg (deriv w x))]

end DifferentialGeometry.Geometry.Comparison

end
end

section

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Comparison.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

private theorem comparisonAngle_shorten_first_local
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (o : M) (u v : TangentSpace I o) (a1 a2 b : ℝ)
    (ha1 : 0 < a1) (ha12 : a1 ≤ a2) (hb : 0 < b) (hu : g.inner o u u = 1)
    (hminB : (riemannianEDist I o (intrinsicGeodesic (I := I) g hEnorm o v b)).toReal = b)
    (hsec : ∀ s ∈ interior (Icc (0 : ℝ) a2), ∀ y : M,
      riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o v b) y +
        riemannianEDist I y (intrinsicGeodesic (I := I) g hEnorm o u s) =
        riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o v b)
          (intrinsicGeodesic (I := I) g hEnorm o u s) →
      metricRm04At (I := I) g y ∈ tensor04SectionalNonnegativeCone (I := I) (M := M)) :
    comparisonAngle a2 b
      (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u a2)
        (intrinsicGeodesic (I := I) g hEnorm o v b)).toReal ≤
    comparisonAngle a1 b
      (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u a1)
        (intrinsicGeodesic (I := I) g hEnorm o v b)).toReal := by
  let F : ℝ → ℝ := fun s => s ^ 2 + b ^ 2 -
    (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u s)
      (intrinsicGeodesic (I := I) g hEnorm o v b)).toReal ^ 2
  have hbase := DifferentialGeometry.Geometry.Comparison.convexOn_sq_sub_sq_of_sectional_nonnegative_on_minimizing_lenses (I := I)
    g hEnorm (intrinsicGeodesic (I := I) g hEnorm o v b) o u hu
    (convex_Icc 0 a2) hsec
  have hF : ConvexOn ℝ (Icc 0 a2) F := by
    convert! hbase.add_const (b ^ 2) using 1
    funext s
    dsimp only [F, Pi.add_apply]
    rw [riemannianEDist_comm]
    ring
  have hzero : F 0 = 0 := by
    dsimp only [F]
    rw [intrinsicGeodesic_zero, hminB]
    ring
  have hratio := convex_quotient_mono hF hzero ha1 ha12 le_rfl
  have hdiv := div_le_div_of_nonneg_right hratio (by positivity : 0 ≤ 2 * b)
  dsimp only [comparisonAngle]
  apply Real.arccos_le_arccos
  convert! hdiv using 1 <;> dsimp only [F] <;> ring

theorem comparisonAngle_shortening_of_sectional_nonnegative_on_minimizing_lenses
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (o : M) (u v : TangentSpace I o) (a1 a2 b1 b2 : ℝ)
    (ha1 : 0 < a1) (ha12 : a1 ≤ a2) (hb1 : 0 < b1) (hb12 : b1 ≤ b2)
    (hu : g.inner o u u = 1) (hv : g.inner o v v = 1)
    (hminA : (riemannianEDist I o (intrinsicGeodesic (I := I) g hEnorm o u a2)).toReal = a2)
    (hminB : (riemannianEDist I o (intrinsicGeodesic (I := I) g hEnorm o v b2)).toReal = b2)
    (hsec : ∀ s ∈ Icc (0 : ℝ) a2, ∀ t ∈ Icc (0 : ℝ) b2, ∀ y : M,
      riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u s) y +
        riemannianEDist I y (intrinsicGeodesic (I := I) g hEnorm o v t) =
        riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u s)
          (intrinsicGeodesic (I := I) g hEnorm o v t) →
      metricRm04At (I := I) g y ∈ tensor04SectionalNonnegativeCone (I := I) (M := M)) :
    comparisonAngle a2 b2
      (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u a2)
        (intrinsicGeodesic (I := I) g hEnorm o v b2)).toReal ≤
    comparisonAngle a1 b1
      (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm o u a1)
        (intrinsicGeodesic (I := I) g hEnorm o v b1)).toReal := by
  have hminA1 := unit_intrinsic_subsegment_dist (I := I) g hEnorm o u hu a2 a1
    (ha1.trans_le ha12) ha1.le ha12 hminA
  have hfirst := comparisonAngle_shorten_first_local (I := I) g hEnorm o u v
    a1 a2 b2 ha1 ha12 (hb1.trans_le hb12) hu hminB (by
      intro s hs y hy
      apply hsec s (interior_subset hs) b2 ⟨(hb1.trans_le hb12).le, le_rfl⟩ y
      simpa only [riemannianEDist_comm, add_comm] using hy)
  have hsecond := comparisonAngle_shorten_first_local (I := I) g hEnorm o v u
    b1 b2 a1 hb1 hb12 ha1 hv hminA1 (by
      intro t ht y hy
      exact hsec a1 ⟨ha1.le, ha12⟩ t (interior_subset ht) y hy)
  rw [comparisonAngle_comm b2 a1, comparisonAngle_comm b1 a1,
    riemannianEDist_comm (I := I)
      (x := intrinsicGeodesic (I := I) g hEnorm o v b2),
    riemannianEDist_comm (I := I)
      (x := intrinsicGeodesic (I := I) g hEnorm o v b1)] at hsecond
  exact hfirst.trans hsecond

end DifferentialGeometry.Geometry.Comparison.Ends
end
end

section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Ends

open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Curvature

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

section PathELengthAdd
variable {X : Type u} [MetricSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ X]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem pathELength_add_metricPathELength (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel X)
    (gamma : ℝ → X) {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) :
    metricPathELength g gamma a s + metricPathELength g gamma s b =
      metricPathELength g gamma a b := by
  let : RiemannianBundle (fun x : X => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.pathELength_add has hsb

end PathELengthAdd

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

theorem exists_finiteHorn_compact_completeSpace_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : Comparison.Ends.FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ outer : ℕ, ∃ inner : ℕ,
        closure (H.subend inner) ⊆ H.subend outer ∧
        ∀ A B : Set W, IsCompact A → IsCompact B →
          A ⊆ H.subend inner → B ⊆ H.subend inner →
          ∃ (g' : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (U K : Set W) (eta : ℝ),
            RiemannianMetricComplete g' ∧ IsOpen U ∧ IsCompact K ∧ 0 < eta ∧
            K ⊆ U ∧ A ∪ B ⊆ U ∧
            (∀ z ∈ U, g'.inner z = g.inner z) ∧
            (∀ z (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z), g.inner z v v ≤ g'.inner z v v) ∧
            ∀ x ∈ A, ∀ y ∈ B,
              riemannianEDistOf g' x y = ENNReal.ofReal (dist x y) ∧
              (∀ z : W, dist x z + dist z y ≤ dist x y + eta →
                z ∈ H.subend outer ∩ K) ∧
              ∀ gamma : ℝ → W,
                ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 gamma (Icc (0 : ℝ) 1) →
                gamma 0 = x → gamma 1 = y →
                metricPathELength g gamma 0 1 ≤
                  ENNReal.ofReal (dist x y) + ENNReal.ofReal eta →
                ∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ H.subend outer ∩ K := by
  obtain ⟨Hsave, hHsave, hsave⟩ := DifferentialGeometry.Geometry.Comparison.exists_no_endpoint_shortcut_depth (W := W)
  obtain ⟨Hmin, _hHmin, hmin⟩ := Comparison.Ends.exists_finiteHorn_deep_minimizer_depth (W := W)
  refine ⟨max Hsave Hmin, hHsave.trans_le (le_max_left _ _), ?_⟩
  intro g H hdepth outer
  obtain ⟨j, hj, _hconnect⟩ := hmin g H ((le_max_right _ _).trans hdepth) outer
  obtain ⟨d, hd, hrays⟩ := Comparison.Ends.FiniteHorn.exists_intrinsic_endRay_near_endpoint g H
  obtain ⟨delta, hdelta, hball⟩ := Comparison.Ends.FiniteHorn.finiteHorn_ball_subset_subend g H outer
  obtain ⟨k, hk⟩ := Comparison.Ends.FiniteHorn.finiteHorn_subend_radial_small g H
    (lt_min hd (by positivity : 0 < delta / 8))
  have hmono : Antitone H.subend := antitone_nat_of_succ_le H.nested
  refine ⟨max j k, (closure_mono (hmono (le_max_left j k))).trans hj, ?_⟩
  intro A B hA hB hAin hBin
  have hsmall (z : W) (hz : z ∈ H.subend (max j k)) :
      dist (z : UniformSpace.Completion W) H.endpoint < min d (delta / 8) :=
    hk z (hmono (le_max_right j k) hz)
  have hgap : ∀ x ∈ A, ∀ y ∈ B,
      dist x y < dist (x : UniformSpace.Completion W) H.endpoint +
        dist (y : UniformSpace.Completion W) H.endpoint := by
    intro x hx y hy
    obtain ⟨a, ha⟩ := hrays x ((hsmall x (hAin hx)).trans_le (min_le_left _ _))
    obtain ⟨b, hb⟩ := hrays y ((hsmall y (hBin hy)).trans_le (min_le_left _ _))
    have haRad := a.radial a.length ⟨a.length_pos, le_rfl⟩
    have hbRad := b.radial b.length ⟨b.length_pos, le_rfl⟩
    rw [ha] at haRad
    rw [hb] at hbRad
    have h := hsave g H ((le_max_left _ _).trans hdepth) a b
    rwa [ha, hb, ← haRad, ← hbRad] at h
  obtain ⟨eps, heps, K₀, hK₀, hcapture⟩ :=
    Comparison.Ends.FiniteHorn.exists_compact_near_minimizing_hull g H outer hA hB hgap
  let eta : ℝ := min eps (delta / 4)
  have heta : 0 < eta := lt_min heps (by positivity)
  let K : Set W := K₀ ∪ (A ∪ B)
  have hK : IsCompact K := hK₀.union (hA.union hB)
  have hpointTrap : ∀ x ∈ A, ∀ y ∈ B, ∀ z : W,
      dist x z + dist z y ≤ dist x y + eta → z ∈ H.subend outer ∩ K := by
    intro x hx y hy z hlength
    have hxrad := (hsmall x (hAin hx)).trans_le (min_le_right _ _)
    have hyrad := (hsmall y (hBin hy)).trans_le (min_le_right _ _)
    have hxy := hgap x hx y hy
    have htri := dist_triangle (z : UniformSpace.Completion W)
      (x : UniformSpace.Completion W) H.endpoint
    rw [UniformSpace.Completion.dist_eq, dist_comm z x] at htri
    have hetadelta : eta ≤ delta / 4 := min_le_right _ _
    have hrad : dist (z : UniformSpace.Completion W) H.endpoint < delta := by
      linarith [dist_nonneg (x := z) (y := y)]
    have houter : z ∈ H.subend outer := hball _ hrad
    refine ⟨houter, Or.inl (hcapture x hx y hy z houter ?_)⟩
    exact hlength.trans (by
      dsimp only [eta]
      gcongr
      exact min_le_left _ _)
  have htrap : ∀ x ∈ A, ∀ y ∈ B, ∀ gamma : ℝ → W,
      ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 gamma (Icc (0 : ℝ) 1) → gamma 0 = x → gamma 1 = y →
      metricPathELength g gamma 0 1 ≤ riemannianEDistOf g x y + ENNReal.ofReal eta →
      ∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ H.subend outer ∩ K := by
    intro x hx y hy gamma hsmooth hstart hend hnear s hs
    have hleft := edistOf_le_metricPathELength g hs.1
      (hsmooth.mono (Icc_subset_Icc le_rfl hs.2))
    have hright := edistOf_le_metricPathELength g hs.2
      (hsmooth.mono (Icc_subset_Icc hs.1 le_rfl))
    rw [hstart, H.edist_eq_ofReal_dist] at hleft
    rw [hend, H.edist_eq_ofReal_dist] at hright
    have hsum := ((add_le_add hleft hright).trans_eq
      (pathELength_add_metricPathELength g gamma hs.1 hs.2)).trans hnear
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg, H.edist_eq_ofReal_dist,
      ← ENNReal.ofReal_add dist_nonneg heta.le] at hsum
    have hlength : dist x (gamma s) + dist (gamma s) y ≤ dist x y + eta :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum
    exact hpointTrap x hx y hy (gamma s) hlength
  obtain ⟨g', U, hcomplete, hU, hKU, heq, hle⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact g hK
  refine ⟨g', U, K, eta, hcomplete, hU, hK, heta, hKU,
    fun z hz => hKU (Or.inr hz), heq, hle, ?_⟩
  intro x hx y hy
  have hfinite : riemannianEDistOf g x y ≠ ⊤ := by
    rw [H.edist_eq_ofReal_dist]
    exact ENNReal.ofReal_ne_top
  have hdist := Geometry.riemannianEDistOf_eq_of_near_minimizer_trapping g g' heta hfinite
    (fun z hz => heq z (hKU hz)) hle
    (fun gamma hsmooth hstart hend hnear s hs =>
      (htrap x hx y hy gamma hsmooth hstart hend hnear s hs).2)
  refine ⟨hdist.trans (Comparison.Ends.FiniteHorn.edist_eq_ofReal_dist g H x y), hpointTrap x hx y hy, ?_⟩
  simpa only [H.edist_eq_ofReal_dist] using htrap x hx y hy

omit [SigmaCompactSpace W] in
theorem auxiliary_sectional_nonnegative_of_distance_add
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : Comparison.Ends.FiniteHorn g)
    (g' : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) {U : Set W}
    (hU : IsOpen U) (heq : ∀ z ∈ U, g'.inner z = g.inner z)
    (hle : ∀ z (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z), g.inner z v v ≤ g'.inner z v v)
    {x y : W} (hdist : riemannianEDistOf g' x y = ENNReal.ofReal (dist x y))
    {eta : ℝ} (heta : 0 ≤ eta)
    (hcapture : ∀ z : W, dist x z + dist z y ≤ dist x y + eta → z ∈ U)
    {z : W} (hz : riemannianEDistOf g' x z + riemannianEDistOf g' z y =
      riemannianEDistOf g' x y) :
    metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g' z ∈ tensor04SectionalNonnegativeCone (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W) := by
  have hsum := (add_le_add (edistOf_mono g g' hle x z)
    (edistOf_mono g g' hle z y)).trans_eq (hz.trans hdist)
  rw [H.edist_eq_ofReal_dist, H.edist_eq_ofReal_dist,
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hsum
  have hmetric : dist x z + dist z y ≤ dist x y :=
    (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hsum
  have hzU : z ∈ U := hcapture z (hmetric.trans (le_add_of_nonneg_right heta))
  apply (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff g' z).mpr
  intro v w
  rw [metricRm04StandardAt_congr_metric g g' hU heq hzU v w w v]
  have hslots : (fun i => ![v, w, w, v] i) = vec4 v w w v := by
    funext i
    fin_cases i <;> rfl
  simpa only [zero_mul, metricRm04StandardAt_apply, hslots] using H.nonnegative z (mem_univ z) v w

theorem compact_completeSpace_of_endRay_dist_lt_sum
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : Comparison.Ends.FiniteHorn g)
    (hsave : ∀ a b : Geometry.EndRay H.endpoint,
      dist (a.point a.length) (b.point b.length) < a.length + b.length) :
    ∀ outer : ℕ, ∃ inner : ℕ,
        closure (H.subend inner) ⊆ H.subend outer ∧
        ∀ A B : Set W, IsCompact A → IsCompact B →
          A ⊆ H.subend inner → B ⊆ H.subend inner →
          ∃ (g' : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (U K : Set W) (eta : ℝ),
            RiemannianMetricComplete g' ∧ IsOpen U ∧ IsCompact K ∧ 0 < eta ∧
            K ⊆ U ∧ A ∪ B ⊆ U ∧
            (∀ z ∈ U, g'.inner z = g.inner z) ∧
            (∀ z (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z), g.inner z v v ≤ g'.inner z v v) ∧
            ∀ x ∈ A, ∀ y ∈ B,
              riemannianEDistOf g' x y = ENNReal.ofReal (dist x y) ∧
              (∀ z : W, dist x z + dist z y ≤ dist x y + eta →
                z ∈ H.subend outer ∩ K) ∧
              ∀ gamma : ℝ → W,
                ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 gamma (Icc (0 : ℝ) 1) →
                gamma 0 = x → gamma 1 = y →
                metricPathELength g gamma 0 1 ≤
                  ENNReal.ofReal (dist x y) + ENNReal.ofReal eta →
                ∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ H.subend outer ∩ K := by
  intro outer
  obtain ⟨j, hjheight⟩ :=
    ((tendsto_order.1 H.cut_height_zero).2 _ (H.cut_height_mem outer).1).exists
  have hj : closure (H.subend j) ⊆ H.subend outer := by
    have hclosed : IsClosed {z : W | H.tube.height z ≤ H.cutHeight j} :=
      isClosed_le H.tube.continuous_height continuous_const
    have hsub : H.subend j ⊆ {z : W | H.tube.height z ≤ H.cutHeight j} := by
      intro z hz
      rw [H.subend_eq j] at hz
      change H.tube.height z < H.cutHeight j at hz
      exact hz.le
    intro z hz
    rw [H.subend_eq outer]
    exact (closure_minimal hsub hclosed hz).trans_lt hjheight
  obtain ⟨d, hd, hrays⟩ := Comparison.Ends.FiniteHorn.exists_intrinsic_endRay_near_endpoint g H
  obtain ⟨delta, hdelta, hball⟩ := Comparison.Ends.FiniteHorn.finiteHorn_ball_subset_subend g H outer
  obtain ⟨k, hk⟩ := Comparison.Ends.FiniteHorn.finiteHorn_subend_radial_small g H
    (lt_min hd (by positivity : 0 < delta / 8))
  have hmono : Antitone H.subend := antitone_nat_of_succ_le H.nested
  refine ⟨max j k, (closure_mono (hmono (le_max_left j k))).trans hj, ?_⟩
  intro A B hA hB hAin hBin
  have hsmall (z : W) (hz : z ∈ H.subend (max j k)) :
      dist (z : UniformSpace.Completion W) H.endpoint < min d (delta / 8) :=
    hk z (hmono (le_max_right j k) hz)
  have hgap : ∀ x ∈ A, ∀ y ∈ B,
      dist x y < dist (x : UniformSpace.Completion W) H.endpoint +
        dist (y : UniformSpace.Completion W) H.endpoint := by
    intro x hx y hy
    obtain ⟨a, ha⟩ := hrays x ((hsmall x (hAin hx)).trans_le (min_le_left _ _))
    obtain ⟨b, hb⟩ := hrays y ((hsmall y (hBin hy)).trans_le (min_le_left _ _))
    have haRad := a.radial a.length ⟨a.length_pos, le_rfl⟩
    have hbRad := b.radial b.length ⟨b.length_pos, le_rfl⟩
    rw [ha] at haRad
    rw [hb] at hbRad
    have h := hsave a b
    rwa [ha, hb, ← haRad, ← hbRad] at h
  obtain ⟨eps, heps, K₀, hK₀, hcapture⟩ :=
    Comparison.Ends.FiniteHorn.exists_compact_near_minimizing_hull g H outer hA hB hgap
  let eta : ℝ := min eps (delta / 4)
  have heta : 0 < eta := lt_min heps (by positivity)
  let K : Set W := K₀ ∪ (A ∪ B)
  have hK : IsCompact K := hK₀.union (hA.union hB)
  have hpointTrap : ∀ x ∈ A, ∀ y ∈ B, ∀ z : W,
      dist x z + dist z y ≤ dist x y + eta → z ∈ H.subend outer ∩ K := by
    intro x hx y hy z hlength
    have hxrad := (hsmall x (hAin hx)).trans_le (min_le_right _ _)
    have hyrad := (hsmall y (hBin hy)).trans_le (min_le_right _ _)
    have hxy := hgap x hx y hy
    have htri := dist_triangle (z : UniformSpace.Completion W)
      (x : UniformSpace.Completion W) H.endpoint
    rw [UniformSpace.Completion.dist_eq, dist_comm z x] at htri
    have hetadelta : eta ≤ delta / 4 := min_le_right _ _
    have hrad : dist (z : UniformSpace.Completion W) H.endpoint < delta := by
      linarith [dist_nonneg (x := z) (y := y)]
    have houter : z ∈ H.subend outer := hball _ hrad
    refine ⟨houter, Or.inl (hcapture x hx y hy z houter ?_)⟩
    exact hlength.trans (by
      dsimp only [eta]
      gcongr
      exact min_le_left _ _)
  have htrap : ∀ x ∈ A, ∀ y ∈ B, ∀ gamma : ℝ → W,
      ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 gamma (Icc (0 : ℝ) 1) → gamma 0 = x → gamma 1 = y →
      metricPathELength g gamma 0 1 ≤ riemannianEDistOf g x y + ENNReal.ofReal eta →
      ∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ H.subend outer ∩ K := by
    intro x hx y hy gamma hsmooth hstart hend hnear s hs
    have hleft := edistOf_le_metricPathELength g hs.1
      (hsmooth.mono (Icc_subset_Icc le_rfl hs.2))
    have hright := edistOf_le_metricPathELength g hs.2
      (hsmooth.mono (Icc_subset_Icc hs.1 le_rfl))
    rw [hstart, H.edist_eq_ofReal_dist] at hleft
    rw [hend, H.edist_eq_ofReal_dist] at hright
    have hsum := ((add_le_add hleft hright).trans_eq
      (pathELength_add_metricPathELength g gamma hs.1 hs.2)).trans hnear
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg, H.edist_eq_ofReal_dist,
      ← ENNReal.ofReal_add dist_nonneg heta.le] at hsum
    have hlength : dist x (gamma s) + dist (gamma s) y ≤ dist x y + eta :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum
    exact hpointTrap x hx y hy (gamma s) hlength
  obtain ⟨g', U, hcomplete, hU, hKU, heq, hle⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact g hK
  refine ⟨g', U, K, eta, hcomplete, hU, hK, heta, hKU,
    fun z hz => hKU (Or.inr hz), heq, hle, ?_⟩
  intro x hx y hy
  have hfinite : riemannianEDistOf g x y ≠ ⊤ := by
    rw [H.edist_eq_ofReal_dist]
    exact ENNReal.ofReal_ne_top
  have hdist := Geometry.riemannianEDistOf_eq_of_near_minimizer_trapping g g' heta hfinite
    (fun z hz => heq z (hKU hz)) hle
    (fun gamma hsmooth hstart hend hnear s hs =>
      (htrap x hx y hy gamma hsmooth hstart hend hnear s hs).2)
  refine ⟨hdist.trans (Comparison.Ends.FiniteHorn.edist_eq_ofReal_dist g H x y), hpointTrap x hx y hy, ?_⟩
  simpa only [H.edist_eq_ofReal_dist] using htrap x hx y hy

end DifferentialGeometry.Geometry.Comparison.Ends
end
end

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Comparison.Ends

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem _root_.DifferentialGeometry.Geometry.Comparison.comparison_of_complete_metric_segments
    {W : Type u} [TopologicalSpace W] [T2Space W] [ChartedSpace ThreeSpace W]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W] [ConnectedSpace W]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (hcomplete : RiemannianMetricComplete g)
    (arm : Fin 2 → ℝ → W) (L : Fin 2 → ℝ) (hL : ∀ k, 0 < L k)
    (hstart : arm 0 0 = arm 1 0)
    (hmetric : ∀ k s, s ∈ Icc 0 (L k) → ∀ t ∈ Icc 0 (L k),
      riemannianEDistOf g (arm k s) (arm k t) = ENNReal.ofReal |s - t|)
    (hsec : ∀ s ∈ Icc 0 (L 0), ∀ t ∈ Icc 0 (L 1), ∀ y : W,
      riemannianEDistOf g (arm 0 s) y + riemannianEDistOf g y (arm 1 t) =
        riemannianEDistOf g (arm 0 s) (arm 1 t) →
      metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y ∈ tensor04SectionalNonnegativeCone (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W))
    (a1 a2 b1 b2 : ℝ) (ha1 : 0 < a1) (ha12 : a1 ≤ a2) (haL : a2 ≤ L 0)
    (hb1 : 0 < b1) (hb12 : b1 ≤ b2) (hbL : b2 ≤ L 1) :
    comparisonAngle a2 b2 (riemannianEDistOf g (arm 0 a2) (arm 1 b2)).toReal ≤
      comparisonAngle a1 b1 (riemannianEDistOf g (arm 0 a1) (arm 1 b1)).toReal := by
  let : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 W := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace W := Manifold.metrizableSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W
  let : T3Space W := inferInstance
  let : RiemannianBundle (fun x : W => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (fun x : W => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace W := EMetricSpace.ofRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W
  let : CompleteSpace W := hcomplete.complete
  have hEnorm : IsMetricNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hdistOf (x y : W) : riemannianEDistOf g x y = riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x y :=
    riemannianEDistOf_eq_riemannianEDist g hEnorm x y
  have hnmetric (k : Fin 2) (s t : Icc (0 : ℝ) (L k)) :
      riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (arm k s) (arm k t) = ENNReal.ofReal |(s : ℝ) - t| := by
    rw [← hdistOf]
    exact hmetric k s s.property t t.property
  obtain ⟨u, hu, huall⟩ := exists_intrinsicGeodesic_eq_metric_segment g hEnorm (hL 0)
    (fun s : Icc (0 : ℝ) (L 0) => arm 0 s) (hnmetric 0)
  obtain ⟨v, hv, hvall⟩ := exists_intrinsicGeodesic_eq_metric_segment g hEnorm (hL 1)
    (fun s : Icc (0 : ℝ) (L 1) => arm 1 s) (hnmetric 1)
  let o : W := arm 0 0
  let v₀ : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel o := (v : ThreeSpace)
  have hv₀ : g.inner o v₀ v₀ = 1 :=
    (congrArg (fun p => g.inner p (v : ThreeSpace) (v : ThreeSpace)) hstart).trans hv
  have hgeo₀ (s : ℝ) (hs : s ∈ Icc 0 (L 0)) :
      arm 0 s = intrinsicGeodesic g hEnorm o u s := huall ⟨s, hs⟩
  have hgeo₁ (t : ℝ) (ht : t ∈ Icc 0 (L 1)) :
      arm 1 t = intrinsicGeodesic g hEnorm o v₀ t :=
    (hvall ⟨t, ht⟩).trans
      (congrArg (fun p => intrinsicGeodesic g hEnorm p (v : ThreeSpace) t) hstart.symm)
  have ha2 : 0 < a2 := ha1.trans_le ha12
  have hb2 : 0 < b2 := hb1.trans_le hb12
  have hminA : (riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel o (intrinsicGeodesic g hEnorm o u a2)).toReal = a2 := by
    rw [← hgeo₀ a2 ⟨ha2.le, haL⟩]
    have h := congrArg ENNReal.toReal (hnmetric 0 ⟨0, ⟨le_rfl, (hL 0).le⟩⟩
      ⟨a2, ⟨ha2.le, haL⟩⟩)
    simpa only [zero_sub, abs_neg, abs_of_pos ha2, ENNReal.toReal_ofReal ha2.le] using h
  have hminB : (riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel o (intrinsicGeodesic g hEnorm o v₀ b2)).toReal = b2 := by
    rw [← hgeo₁ b2 ⟨hb2.le, hbL⟩]
    have h := congrArg ENNReal.toReal (hnmetric 1 ⟨0, ⟨le_rfl, (hL 1).le⟩⟩
      ⟨b2, ⟨hb2.le, hbL⟩⟩)
    rw [← hstart] at h
    simpa only [zero_sub, abs_neg, abs_of_pos hb2, ENNReal.toReal_ofReal hb2.le] using h
  have h := comparisonAngle_shortening_of_sectional_nonnegative_on_minimizing_lenses
    g hEnorm o u v₀ a1 a2 b1 b2 ha1 ha12 hb1 hb12 hu hv₀ hminA hminB (by
      intro s hs t ht y hy
      have hsL : s ∈ Icc 0 (L 0) := ⟨hs.1, hs.2.trans haL⟩
      have htL : t ∈ Icc 0 (L 1) := ⟨ht.1, ht.2.trans hbL⟩
      rw [← hgeo₀ s hsL, ← hgeo₁ t htL] at hy
      simp only [← hdistOf] at hy
      exact hsec s hsL t htL y hy)
  simpa only [← hgeo₀ a1 ⟨ha1.le, ha12.trans haL⟩, ← hgeo₀ a2 ⟨ha2.le, haL⟩,
    ← hgeo₁ b1 ⟨hb1.le, hb12.trans hbL⟩, ← hgeo₁ b2 ⟨hb2.le, hbL⟩,
    ← hdistOf] using h

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

theorem exists_finiteHorn_arm_comparison_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : Comparison.Ends.FiniteHorn g),
      H₀ ≤ H.collarDepth → ∃ inner : ℕ,
        ∀ (arm : Fin 2 → ℝ → W) (L : Fin 2 → ℝ), (∀ k, 0 < L k) →
          (∀ k, ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (arm k) (Icc 0 (L k))) →
          (∀ k s, s ∈ Icc 0 (L k) → arm k s ∈ H.subend inner) →
          arm 0 0 = arm 1 0 →
          (∀ k s, s ∈ Icc 0 (L k) → ∀ t ∈ Icc 0 (L k),
            dist (arm k s) (arm k t) = |s - t|) →
          ∀ a1 a2 b1 b2 : ℝ, 0 < a1 → a1 ≤ a2 → a2 ≤ L 0 →
            0 < b1 → b1 ≤ b2 → b2 ≤ L 1 →
            comparisonAngle a2 b2 (dist (arm 0 a2) (arm 1 b2)) ≤
              comparisonAngle a1 b1 (dist (arm 0 a1) (arm 1 b1)) := by
  obtain ⟨H₀, hH₀, hcomplete⟩ := Comparison.Ends.exists_finiteHorn_compact_completeSpace_depth (W := W)
  refine ⟨H₀, hH₀, ?_⟩
  intro g H hdepth
  obtain ⟨inner, _hbuffer, hfamily⟩ := hcomplete g H hdepth 0
  refine ⟨inner, ?_⟩
  intro arm L hL hsmooth hmem hstart hmetric a1 a2 b1 b2 ha1 ha12 haL hb1 hb12 hbL
  let S : Set W := arm 0 '' Icc 0 (L 0) ∪ arm 1 '' Icc 0 (L 1)
  have hS : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn (hsmooth 0).continuousOn).union
      (isCompact_Icc.image_of_continuousOn (hsmooth 1).continuousOn)
  have hSin : S ⊆ H.subend inner := by
    intro x hx
    rcases hx with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩
    · exact hmem 0 s hs
    · exact hmem 1 t ht
  have hSarm (k : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 (L k)) : arm k s ∈ S := by
    fin_cases k
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩
  obtain ⟨g', U, K, eta, hcomplete', hU, _hK, heta, hKU, _hSU, heq, hle, hdata⟩ :=
    hfamily S S hS hS hSin hSin
  let : ConnectedSpace W := connectedSpace_iff_univ.mpr H.tube.isConnected_univ
  have hmetric' (k : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 (L k)) (t : ℝ) (ht : t ∈ Icc 0 (L k)) :
      riemannianEDistOf g' (arm k s) (arm k t) = ENNReal.ofReal |s - t| := by
    simpa only [hmetric k s hs t ht] using
      (hdata (arm k s) (hSarm k s hs) (arm k t) (hSarm k t ht)).1
  have hsec (s : ℝ) (hs : s ∈ Icc 0 (L 0)) (t : ℝ) (ht : t ∈ Icc 0 (L 1))
      (y : W) (hy : riemannianEDistOf g' (arm 0 s) y + riemannianEDistOf g' y (arm 1 t) =
        riemannianEDistOf g' (arm 0 s) (arm 1 t)) :
      metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g' y ∈ tensor04SectionalNonnegativeCone (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W) := by
    have hpair := hdata (arm 0 s) (hSarm 0 s hs) (arm 1 t) (hSarm 1 t ht)
    exact Comparison.Ends.auxiliary_sectional_nonnegative_of_distance_add g H g' hU heq hle
      hpair.1 heta.le (fun z hz => hKU ((hpair.2.1 z hz).2)) hy
  have h := Geometry.Comparison.comparison_of_complete_metric_segments g' hcomplete' arm L hL hstart hmetric' hsec
    a1 a2 b1 b2 ha1 ha12 haL hb1 hb12 hbL
  have hd₁ := (hdata (arm 0 a1) (hSarm 0 a1 ⟨ha1.le, ha12.trans haL⟩)
    (arm 1 b1) (hSarm 1 b1 ⟨hb1.le, hb12.trans hbL⟩)).1
  have hd₂ := (hdata (arm 0 a2) (hSarm 0 a2 ⟨(ha1.trans_le ha12).le, haL⟩)
    (arm 1 b2) (hSarm 1 b2 ⟨(hb1.trans_le hb12).le, hbL⟩)).1
  simpa only [hd₁, hd₂, ENNReal.toReal_ofReal dist_nonneg] using h

omit [SigmaCompactSpace W] in
theorem FiniteHorn.arm_comparison_of_endRay_dist_lt_sum
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : Comparison.Ends.FiniteHorn g)
    (hsave : ∀ a b : Geometry.EndRay H.endpoint,
      dist (a.point a.length) (b.point b.length) < a.length + b.length) :
    ∃ inner : ℕ,
        ∀ (arm : Fin 2 → ℝ → W) (L : Fin 2 → ℝ),
          (∀ k s, s ∈ Icc 0 (L k) → arm k s ∈ H.subend inner) →
          arm 0 0 = arm 1 0 →
          (∀ k s, s ∈ Icc 0 (L k) → ∀ t ∈ Icc 0 (L k),
            dist (arm k s) (arm k t) = |s - t|) →
          ∀ a1 a2 b1 b2 : ℝ, 0 < a1 → a1 ≤ a2 → a2 ≤ L 0 →
            0 < b1 → b1 ≤ b2 → b2 ≤ L 1 →
            comparisonAngle a2 b2 (dist (arm 0 a2) (arm 1 b2)) ≤
              comparisonAngle a1 b1 (dist (arm 0 a1) (arm 1 b1)) := by
  let : LocallyCompactSpace H.tube.map.source := H.tube.map.open_source.locallyCompactSpace
  have hsource : IsSigmaCompact H.tube.map.source :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have himage := hsource.image_of_continuousOn H.tube.map.contMDiffOn_toFun.continuousOn
  rw [H.tube.map.toPartialEquiv.image_source_eq_target, H.tube.target_eq] at himage
  let : SigmaCompactSpace W := isSigmaCompact_univ_iff.mp himage
  obtain ⟨inner, _hbuffer, hfamily⟩ :=
    Comparison.Ends.compact_completeSpace_of_endRay_dist_lt_sum g H hsave 0
  refine ⟨inner, ?_⟩
  intro arm L hmem hstart hmetric a1 a2 b1 b2 ha1 ha12 haL hb1 hb12 hbL
  have hL (k : Fin 2) : 0 < L k := by
    fin_cases k
    · exact ha1.trans_le (ha12.trans haL)
    · exact hb1.trans_le (hb12.trans hbL)
  have hcont (k : Fin 2) : ContinuousOn (arm k) (Icc 0 (L k)) := by
    have hLip : LipschitzOnWith 1 (arm k) (Icc 0 (L k)) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs t ht
      simpa only [hmetric k s hs t ht, NNReal.coe_one, one_mul, Real.dist_eq] using
        (le_rfl : |s - t| ≤ |s - t|)
    exact hLip.continuousOn
  let S : Set W := arm 0 '' Icc 0 (L 0) ∪ arm 1 '' Icc 0 (L 1)
  have hS : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn (hcont 0)).union
      (isCompact_Icc.image_of_continuousOn (hcont 1))
  have hSin : S ⊆ H.subend inner := by
    intro x hx
    rcases hx with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩
    · exact hmem 0 s hs
    · exact hmem 1 t ht
  have hSarm (k : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 (L k)) : arm k s ∈ S := by
    fin_cases k
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩
  obtain ⟨g', U, K, eta, hcomplete', hU, _hK, heta, hKU, _hSU, heq, hle, hdata⟩ :=
    hfamily S S hS hS hSin hSin
  let : ConnectedSpace W := connectedSpace_iff_univ.mpr H.tube.isConnected_univ
  have hmetric' (k : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 (L k)) (t : ℝ) (ht : t ∈ Icc 0 (L k)) :
      riemannianEDistOf g' (arm k s) (arm k t) = ENNReal.ofReal |s - t| := by
    simpa only [hmetric k s hs t ht] using
      (hdata (arm k s) (hSarm k s hs) (arm k t) (hSarm k t ht)).1
  have hsec (s : ℝ) (hs : s ∈ Icc 0 (L 0)) (t : ℝ) (ht : t ∈ Icc 0 (L 1))
      (y : W) (hy : riemannianEDistOf g' (arm 0 s) y + riemannianEDistOf g' y (arm 1 t) =
        riemannianEDistOf g' (arm 0 s) (arm 1 t)) :
      metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g' y ∈ tensor04SectionalNonnegativeCone (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W) := by
    have hpair := hdata (arm 0 s) (hSarm 0 s hs) (arm 1 t) (hSarm 1 t ht)
    exact Comparison.Ends.auxiliary_sectional_nonnegative_of_distance_add g H g' hU heq hle
      hpair.1 heta.le (fun z hz => hKU ((hpair.2.1 z hz).2)) hy
  have h := Geometry.Comparison.comparison_of_complete_metric_segments g' hcomplete' arm L hL hstart hmetric' hsec
    a1 a2 b1 b2 ha1 ha12 haL hb1 hb12 hbL
  have hd₁ := (hdata (arm 0 a1) (hSarm 0 a1 ⟨ha1.le, ha12.trans haL⟩)
    (arm 1 b1) (hSarm 1 b1 ⟨hb1.le, hb12.trans hbL⟩)).1
  have hd₂ := (hdata (arm 0 a2) (hSarm 0 a2 ⟨(ha1.trans_le ha12).le, haL⟩)
    (arm 1 b2) (hSarm 1 b2 ⟨(hb1.trans_le hb12).le, hbL⟩)).1
  simpa only [hd₁, hd₂, ENNReal.toReal_ofReal dist_nonneg] using h

end DifferentialGeometry.Geometry.Comparison.Ends
