module

public import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import DifferentialGeometry.Geometry.Comparison.Toponogov.CalabiTail
import all DifferentialGeometry.Geometry.Exponential.Inverse.Radius
public import Mathlib.Algebra.Ring.IsFormallyReal

public section
section

noncomputable section
open Bundle Filter Manifold Set Topology
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Variation.Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem calabiDist_sharp_hess_support_of_sectional_lower_bound_on_minimizing_lens
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {O x : M} {K : ℝ} (hK : K ≤ 0)
    (hsec : ∀ y : M, riemannianEDist I O y + riemannianEDist I y x =
        riemannianEDist I O x →
      SectionalBoundedBelowAt (I := I) g y K)
    (hOx : O ≠ x) (hfin : riemannianEDist I O x ≠ (⊤ : ENNReal))
    (s : Real) (hs : 0 < s) (hs_half : s ≤ 1 / 2) :
    let r := (riemannianEDist I O x).toReal
    ∃ rho : M → Real, ∃ U : Set M,
      IsOpen U ∧ x ∈ U ∧ ContMDiffOn I 𝓘(Real, Real) ∞ rho U ∧
      rho x = r ∧
      (∀ᶠ y in nhds x, (riemannianEDist I O y).toReal ≤ rho y) ∧
      g.inner x (gradientFun (I := I) g rho x)
        (gradientFun (I := I) g rho x) = 1 ∧
      ∀ Y : TangentSpace I x,
        hessFun (I := I) g rho x Y Y ≤
          modelRadialLogDeriv K ((1 - s) * r) *
            (g.inner x Y Y -
              (g.inner x (gradientFun (I := I) g rho x) Y) ^ 2) := by
  dsimp only
  let r : Real := (riemannianEDist I O x).toReal
  have hdist_ne : riemannianEDist I O x ≠ 0 := by
    intro hzero
    exact hOx (DifferentialGeometry.Geometry.Exponential.riemannianEDist_eq_zero_imp_eq (I := I) O x hzero)
  have hr : 0 < r := ENNReal.toReal_pos hdist_ne hfin
  obtain ⟨v, hexp, hlen⟩ := DifferentialGeometry.Geometry.Exponential.minExp_of_ne_top (I := I) g hEnorm O x hfin
  obtain ⟨tail, _hleft, hell⟩ :=
    exists_calabiTail_fraction (I := I) g hEnorm v hexp hlen hr rfl s hs hs_half
  let rho : M → Real := fun y =>
    tail.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch y
  have hrad_x :
      DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch x = tail.terminalLength := by
    calc
      DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch x =
          DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch
            (expMapIntrinsic (I := I) g hEnorm tail.splitPoint tail.endpointVector) :=
        congrArg (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch) tail.exp_eq.symm
      _ = Real.sqrt (g.inner tail.splitPoint tail.endpointVector tail.endpointVector) :=
        DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius_exp (I := I) tail.branch tail.source_mem
      _ = tail.terminalLength := tail.endpointVector_norm
  have hrho_x : rho x = r := by
    dsimp only [rho]
    rw [hrad_x, tail.length_sum]
  have hupper : ∀ᶠ y in nhds x, (riemannianEDist I O y).toReal ≤ rho y := by
    filter_upwards [tail.branch.hom.open_target.mem_nhds tail.target_mem] with y hy
    have hdist : riemannianEDist I O y ≤
        ENNReal.ofReal tail.initialLength + ENNReal.ofReal (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch y) :=
      Manifold.riemannianEDist_triangle.trans
        (add_le_add tail.initial_edist.le (tail.branch.edist_le_radius hy))
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hdist
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal tail.initialLength_nonneg,
      ENNReal.toReal_ofReal (show 0 ≤ DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch y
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
      (DifferentialGeometry.metric_inner_self_nonneg (I := I) g tail.splitPoint tail.endpointVector)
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
      DifferentialGeometry.Geometry.Comparison.Variation.Curve.riemannianEDist_le_arcLength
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
      SectionalBoundedBelowAt (I := I) g (gamma t) K := by
    intro t ht
    apply hsec (gamma t)
    have hleft : riemannianEDist I tail.splitPoint (gamma t) ≤ ENNReal.ofReal t := by
      simpa only [intrinsicGeodesic_zero, he_unit, Real.sqrt_one, one_mul, sub_zero] using
        DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm tail.splitPoint e
          (s := (0 : ℝ)) (t := t) ht.1
    have hright : riemannianEDist I (gamma t) x ≤ ENNReal.ofReal (tail.terminalLength - t) := by
      calc
        riemannianEDist I (gamma t) x =
            riemannianEDist I (gamma t) (gamma tail.terminalLength) :=
          congrArg (riemannianEDist I (gamma t)) hend.symm
        _ ≤ ENNReal.ofReal (tail.terminalLength - t) := by
          simpa only [he_unit, Real.sqrt_one, one_mul] using
            DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm tail.splitPoint e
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
    DifferentialGeometry.Geometry.Comparison.branchHess_gradient_le_of_minimizing_of_sectional_lower_bound
      (I := I) g hEnorm tail.splitPoint e tail.terminalLength K tail.branch hK tail.terminalLength_pos he_unit
        hsrc hmin hsec_tail
  rw [hend'] at hcomp
  obtain ⟨U, hUopen, hxU, hbrU⟩ :=
    DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius_open (I := I) tail.branch tail.source_mem
      (Real.sqrt_pos.mp (tail.endpointVector_norm.symm ▸ tail.terminalLength_pos))
  rw [tail.exp_eq] at hxU
  have hhess := hessFun_add_const (I := I) g tail.initialLength hUopen hbrU hxU
  have hbrDiff := (hbrU x hxU).contMDiffAt (hUopen.mem_nhds hxU) |>.mdifferentiableAt
    (by simp)
  have hgrad : gradientFun (I := I) g rho x =
      gradientFun (I := I) g (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch) x := by
    dsimp only [rho]
    rw [gradientFun_add (I := I) g mdifferentiableAt_const hbrDiff,
      gradientFun_const, zero_add]
  let velocityAtOne : TangentSpace I
      (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector 1) :=
    (mfderiv 𝓘(Real, Real) I
      (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector) 1) 1
  let velocityE : E :=
    tangentSpaceModelContinuousLinearEquiv (I := I)
      (intrinsicGeodesic (I := I) g hEnorm tail.splitPoint tail.endpointVector 1) velocityAtOne
  let Vx : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
      velocityE
  have hgrad_br :
      gradientFun (I := I) g
          (DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch) x =
        (Real.sqrt (g.inner tail.splitPoint tail.endpointVector tail.endpointVector))⁻¹ •
          Vx := by
    have h :=
      DifferentialGeometry.Geometry.Exponential.Inverse.grad_branchRadius
        (I := I) tail.branch tail.source_mem
        (Real.sqrt_pos.mp (tail.endpointVector_norm.symm ▸ tail.terminalLength_pos))
    rw [tail.exp_eq] at h
    dsimp only [Vx, velocityE, velocityAtOne]
    with_unfolding_all
      convert h using 1
      rfl
  have hspeed :
      g.inner x Vx Vx =
        g.inner tail.splitPoint tail.endpointVector tail.endpointVector := by
    have h :=
      DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_speedSq_eq
        (I := I) g hEnorm tail.splitPoint tail.endpointVector 1
    rw [← expMapIntrinsic_def, tail.exp_eq] at h
    dsimp only [Vx, velocityE, velocityAtOne]
    convert h using 1
    rfl
  have hgrad_norm :
      g.inner x
          (gradientFun (I := I) g rho x)
          (gradientFun (I := I) g rho x) = 1 := by
    rw [hgrad, hgrad_br,
      SmoothRiemannianMetric.metric_inner_smul_self (I := I) g x, hspeed, tail.endpointVector_norm,
      hu_sq]
    field_simp [tail.terminalLength_pos.ne']
  refine ⟨rho, U, hUopen, hxU, contMDiffOn_const.add hbrU,
    hrho_x, hupper, hgrad_norm, ?_⟩
  intro Y
  change hessFun (I := I) g
    (fun y => tail.initialLength + DifferentialGeometry.Geometry.Exponential.Inverse.branchRadius (I := I) g tail.branch y) x Y Y ≤ _
  rw [hhess, hgrad, ← hell]
  exact hcomp Y

end DifferentialGeometry
end
end

noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Variation.Curve

namespace DifferentialGeometry

private theorem second_deriv_cosh_comp {f : ℝ → ℝ} {x k : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun t => Real.cosh (k * f t))) x =
      k ^ 2 * Real.cosh (k * f x) * (deriv f x) ^ 2 +
        k * Real.sinh (k * f x) * deriv (deriv f) x := by
  have hfDiff : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
    (hf.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  have hfirst : deriv (fun t => Real.cosh (k * f t)) =ᶠ[𝓝 x]
      fun t => Real.sinh (k * f t) * (k * deriv f t) := by
    filter_upwards [hfDiff] with t ht
    exact (ht.hasDerivAt.const_mul k |>.cosh).deriv
  have hsecond : DifferentiableAt ℝ (deriv f) x :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd := (((hf.differentiableAt (by norm_num)).hasDerivAt.const_mul k).sinh).mul
    (hsecond.hasDerivAt.const_mul k)
  rw [hfirst.deriv_eq]
  convert! hd.deriv using 1; ring

private theorem modelRadialLogDeriv_neg_sq {k r : ℝ} (hk : 0 < k) :
    modelRadialLogDeriv (-k ^ 2) r = k * Real.cosh (k * r) / Real.sinh (k * r) := by
  rw [modelRadialLogDeriv_of_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hk.ne')),
    neg_neg, Real.sqrt_sq hk.le]
  ring

private theorem exists_small_fraction_modelRadialLogDeriv {K r delta : ℝ}
    (hK : K ≤ 0) (hr : 0 < r) (hdelta : 0 < delta) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 2 ∧
      modelRadialLogDeriv K ((1 - s) * r) ≤ modelRadialLogDeriv K r + delta := by
  have hc : ContinuousAt (modelRadialLogDeriv K) r :=
    (continuous_modelRadialDeriv K).continuousAt.div
      (continuous_modelRadial K).continuousAt (modelRadial_pos hK hr).ne'
  have ht : Tendsto (fun s : ℝ => modelRadialLogDeriv K ((1 - s) * r)) (𝓝 0)
      (𝓝 (modelRadialLogDeriv K r)) := by
    apply hc.tendsto.comp
    convert! (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0))).mul_const r) using 1; simp
  have he := ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hdelta))
  have hi : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 / 2 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨s, hs, hb, hm⟩ := (hp.and (hi.and (he.filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨s, hs, hb.le, hm.le⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem metric_inner_sq_le_one (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) :
    (g.inner x u v) ^ 2 ≤ 1 := by
  have h := DifferentialGeometry.metric_inner_self_nonneg (I := I) g x (v - (g.inner x u v) • u)
  simp only [map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul] at h
  rw [hu, hv, g.symm x v u] at h
  nlinarith

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem intrinsicGeodesic_riemannianEDist_toReal_le_abs_sub_of_unit
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (q : M) (u : TangentSpace I q) (hu : g.inner q u u = 1) (s t : ℝ) :
    (riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm q u s)
      (intrinsicGeodesic (I := I) g hEnorm q u t)).toReal ≤ |t - s| := by
  have hbound : riemannianEDist I
      (intrinsicGeodesic (I := I) g hEnorm q u s)
      (intrinsicGeodesic (I := I) g hEnorm q u t) ≤ ENNReal.ofReal |t - s| := by
    rcases le_total s t with hst | hts
    · simpa only [hu, Real.sqrt_one, one_mul, abs_of_nonneg (sub_nonneg.mpr hst)] using
        DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm q u hst
    · rw [riemannianEDist_comm]
      simpa only [hu, Real.sqrt_one, one_mul,
        abs_of_nonpos (sub_nonpos.mpr hts), neg_sub] using
        DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm q u hts
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h

theorem cosh_distance_upper_support_of_sectional_lower_bound_on_minimizing_lens
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p q : M) (u : TangentSpace I q) (hu : g.inner q u u = 1)
    {k : ℝ} (hk : 0 < k) (x : ℝ)
    (hfin : riemannianEDist I p (intrinsicGeodesic (I := I) g hEnorm q u x) ≠ ⊤)
    (hsec : ∀ y : M,
      riemannianEDist I p y +
        riemannianEDist I y (intrinsicGeodesic (I := I) g hEnorm q u x) =
        riemannianEDist I p (intrinsicGeodesic (I := I) g hEnorm q u x) →
      SectionalBoundedBelowAt (I := I) g y (-k ^ 2))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ psi : ℝ → ℝ,
      ContDiffAt ℝ 2 psi x ∧
      psi x = Real.cosh (k * (riemannianEDist I p
        (intrinsicGeodesic (I := I) g hEnorm q u x)).toReal) ∧
      (∀ᶠ t in 𝓝 x,
        Real.cosh (k * (riemannianEDist I p
          (intrinsicGeodesic (I := I) g hEnorm q u t)).toReal) ≤ psi t) ∧
      deriv (deriv psi) x ≤ k ^ 2 * psi x + epsilon := by
  let gamma : ℝ → M := intrinsicGeodesic (I := I) g hEnorm q u
  have hgamma : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm q u
  have hgeo : DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesic (I := I) g gamma :=
    intrinsicGeodesic_isGeodesic (I := I) g hEnorm q u
  have hspeed (t : ℝ) : g.inner (gamma t)
      (ParallelTransport.curveVelocity (I := I) gamma t) (ParallelTransport.curveVelocity (I := I) gamma t) = 1 :=
    (DifferentialGeometry.Geometry.Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm q u t).trans hu
  by_cases hpx : p = gamma x
  · refine ⟨fun t => Real.cosh (k * (t - x)), by fun_prop, ?_, ?_, ?_⟩
    · change Real.cosh (k * (x - x)) = Real.cosh (k * (riemannianEDist I p (gamma x)).toReal)
      rw [hpx, riemannianEDist_self, ENNReal.toReal_zero, sub_self]
    · apply Filter.Eventually.of_forall
      intro t
      apply Real.cosh_le_cosh.mpr
      rw [abs_mul, abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg k)
      rw [hpx]
      exact intrinsicGeodesic_riemannianEDist_toReal_le_abs_sub_of_unit g hEnorm q u hu x t
    · have hd : deriv (fun t => Real.cosh (k * (t - x))) =
          fun t => Real.sinh (k * (t - x)) * k := by
        funext t
        simpa using ((((hasDerivAt_id t).sub_const x).const_mul k).cosh).deriv
      have hdd : deriv (fun t => Real.sinh (k * (t - x)) * k) x = k ^ 2 := by
        have hh := (((((hasDerivAt_id x).sub_const x).const_mul k).sinh).mul_const k).deriv
        simpa [pow_two] using hh
      simp only [hd, hdd, sub_self, mul_zero, Real.cosh_zero, mul_one]
      exact le_add_of_nonneg_right hepsilon.le
  · let r : ℝ := (riemannianEDist I p (gamma x)).toReal
    have hr : 0 < r := ENNReal.toReal_pos
      (fun hz => hpx (DifferentialGeometry.Geometry.Exponential.riemannianEDist_eq_zero_imp_eq (I := I) p (gamma x) hz)) hfin
    have hksinh : 0 < k * Real.sinh (k * r) :=
      mul_pos hk (Real.sinh_pos_iff.mpr (mul_pos hk hr))
    let delta : ℝ := epsilon / (k * Real.sinh (k * r))
    have hdelta : 0 < delta := div_pos hepsilon hksinh
    obtain ⟨s, hs, hs_half, hsmodel⟩ :=
      exists_small_fraction_modelRadialLogDeriv (neg_nonpos.mpr (sq_nonneg k)) hr hdelta
    obtain ⟨rho, U, hU, hxU, hrho, hvalue, hupper, hgrad, hhess⟩ :=
      calabiDist_sharp_hess_support_of_sectional_lower_bound_on_minimizing_lens
        (I := I) g hEnorm (neg_nonpos.mpr (sq_nonneg k)) hsec hpx hfin s hs hs_half
    let w : ℝ → ℝ := fun t => rho (gamma t)
    have hw : ContDiffAt ℝ 2 w x := by
      have h := ((hrho (gamma x) hxU).contMDiffAt (hU.mem_nhds hxU)).comp
        x hgamma.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp h).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    change w x = r at hvalue
    refine ⟨fun t => Real.cosh (k * w t), (contDiffAt_const.mul hw).cosh, ?_, ?_, ?_⟩
    · change Real.cosh (k * w x) = Real.cosh (k * r)
      rw [hvalue]
    · filter_upwards [hgamma.continuous.continuousAt.eventually hupper] with t ht
      apply Real.cosh_le_cosh.mpr
      rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg (ENNReal.toReal_nonneg.trans ht)]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg k)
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
            (ParallelTransport.curveVelocity (I := I) gamma x) (ParallelTransport.curveVelocity (I := I) gamma x) :=
        Hessian.deriv2_comp_geo_on (I := I) g hU hrho hgamma hgeo hxU
      have hwsq : (deriv w x) ^ 2 ≤ 1 := by
        rw [hfirst]
        exact metric_inner_sq_le_one g (gamma x) _ _ hgrad (hspeed x)
      have hb := hhess (ParallelTransport.curveVelocity (I := I) gamma x)
      rw [hspeed x, ← hfirst, ← hsecond] at hb
      have hb' : deriv (deriv w) x ≤
          (modelRadialLogDeriv (-k ^ 2) r + delta) * (1 - (deriv w x) ^ 2) :=
        hb.trans (mul_le_mul_of_nonneg_right hsmodel (sub_nonneg.mpr hwsq))
      rw [modelRadialLogDeriv_neg_sq hk] at hb'
      have hmul := mul_le_mul_of_nonneg_left hb' hksinh.le
      have hcancel : k * Real.sinh (k * r) *
          (k * Real.cosh (k * r) / Real.sinh (k * r) + delta) =
          k ^ 2 * Real.cosh (k * r) + epsilon := by
        dsimp [delta]
        field_simp [(Real.sinh_pos_iff.mpr (mul_pos hk hr)).ne', hk.ne']
      rw [← mul_assoc, hcancel] at hmul
      change deriv (deriv (fun t => Real.cosh (k * w t))) x ≤
        k ^ 2 * Real.cosh (k * w x) + epsilon
      rw [second_deriv_cosh_comp hw, hvalue]
      nlinarith [mul_nonneg hepsilon.le (sq_nonneg (deriv w x))]

end DifferentialGeometry
