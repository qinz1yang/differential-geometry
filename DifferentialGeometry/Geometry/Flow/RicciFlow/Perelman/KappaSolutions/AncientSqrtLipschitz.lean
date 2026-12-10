module

public import DifferentialGeometry.Geometry.Comparison.Distance.SqrtSupport
public import DifferentialGeometry.Geometry.Comparison.Variation.Curve.FixedInitialGerm
public import DifferentialGeometry.Geometry.Curvature.Bounds.NonnegativeCurvatureScalarNorm
public import DifferentialGeometry.Geometry.Curve.Reparametrization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.TraceCorollaries
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCostContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientEndpoint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientScalarMonotonicity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.UpperSupport.TerminalUpperSupport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.TailVariation

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section

open Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance pairingTopology : TopologicalSpace F.M := F.topology
local instance pairingCharted : ChartedSpace H F.M := F.charted
local instance pairingSmooth : IsManifold I ∞ F.M := F.smooth
local instance pairingT2 : T2Space F.M := F.t2
local instance pairingSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem lRegularizedSpeedSq_le_twelve_mul_redLength_of_ancient_action_eq_lCost
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (p : F.M) {tau : ℝ} (htau : 0 < tau)
    (hgeo : IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioo 0 (Real.sqrt tau)))
    (hcost : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lCost F.S 0 p (alpha (Real.sqrt tau)) tau) :
    (F.S.metric (-tau)).inner (alpha (Real.sqrt tau))
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (Real.sqrt tau))
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (Real.sqrt tau)) ≤
      12 * redLength F.S 0 p (alpha (Real.sqrt tau)) tau := by
  have hb : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  have he := lRegularizedLagrangian_mul_le_three_mul_action_of_ancientKappa
    F hF alpha halpha hb.le hgeo
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  have hR : 0 ≤ F.S.scalar (-tau) (alpha (Real.sqrt tau)) :=
    (hC (-tau) (by simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic] using neg_nonpos.mpr htau.le)
      (alpha (Real.sqrt tau))).1
  rw [hcost] at he
  dsimp only [lRegularizedLagrangian] at he
  rw [Real.sq_sqrt htau.le, zero_sub] at he
  have hc : lCost F.S 0 p (alpha (Real.sqrt tau)) tau =
      2 * Real.sqrt tau * redLength F.S 0 p (alpha (Real.sqrt tau)) tau := by
    unfold redLength
    field_simp
  rw [hc] at he
  have hRterm : 0 ≤ Real.sqrt tau * (2 * tau * F.S.scalar (-tau) (alpha (Real.sqrt tau))) :=
    mul_nonneg hb.le (mul_nonneg (mul_nonneg (by norm_num) htau.le) hR)
  nlinarith

theorem abs_lRegularized_endpoint_pairing_le_of_ancient_action_eq_lCost
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (p : F.M) {tau : ℝ} (htau : 0 < tau)
    (hgeo : IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioo 0 (Real.sqrt tau)))
    (hcost : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lCost F.S 0 p (alpha (Real.sqrt tau)) tau)
    (v : TangentSpace I (alpha (Real.sqrt tau))) :
    |(F.S.metric (-tau)).inner (alpha (Real.sqrt tau)) v
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (Real.sqrt tau)) / (2 * Real.sqrt tau)| ≤
      Real.sqrt 3 / Real.sqrt tau *
        Real.sqrt (redLength F.S 0 p (alpha (Real.sqrt tau)) tau) *
        Real.sqrt ((F.S.metric (-tau)).inner (alpha (Real.sqrt tau)) v v) := by
  have hb : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  have hs := lRegularizedSpeedSq_le_twelve_mul_redLength_of_ancient_action_eq_lCost
    F hF alpha halpha p htau hgeo hcost
  let g := F.S.metric (-tau)
  let q := alpha (Real.sqrt tau)
  let w := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (Real.sqrt tau)
  let ell := redLength F.S 0 p q tau
  change g.inner q w w ≤ 12 * ell at hs
  have hsqrt : Real.sqrt (g.inner q w w) ≤ 2 * Real.sqrt 3 * Real.sqrt ell := by
    calc
      _ ≤ Real.sqrt (12 * ell) := Real.sqrt_le_sqrt hs
      _ = 2 * Real.sqrt 3 * Real.sqrt ell := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12)]
        have h12 : Real.sqrt (12 : ℝ) = 2 * Real.sqrt 3 := by
          rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
          norm_num
        rw [h12]
  have hCS := DifferentialGeometry.SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
    g q v w
  have hbound := hCS.trans (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _))
  change |g.inner q v w / (2 * Real.sqrt tau)| ≤
    Real.sqrt 3 / Real.sqrt tau * Real.sqrt ell * Real.sqrt (g.inner q v v)
  rw [abs_div, abs_of_pos (mul_pos (by norm_num) hb)]
  apply (div_le_iff₀ (mul_pos (by norm_num) hb)).mpr
  calc
    _ ≤ Real.sqrt (g.inner q v v) * (2 * Real.sqrt 3 * Real.sqrt ell) := hbound
    _ = Real.sqrt 3 / Real.sqrt tau * Real.sqrt ell * Real.sqrt (g.inner q v v) *
        (2 * Real.sqrt tau) := by field_simp

end

section

open Set Filter
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Variation.Curve
open DifferentialGeometry.Geometry.Geodesic.Equation
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance supportTopology : TopologicalSpace F.M := F.topology
local instance supportCharted : ChartedSpace H F.M := F.charted
local instance supportSmooth : IsManifold I ∞ F.M := F.smooth
local instance supportT2 : T2Space F.M := F.t2
local instance supportSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_redLength_upper_support_of_ancient_minimizer
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) {tau : ℝ} (htau : 0 < tau)
    (alpha beta : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (halpha0 : alpha 0 = p)
    (hgeo : IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioc 0 (Real.sqrt tau)))
    (hcost : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lCost F.S 0 p (alpha (Real.sqrt tau)) tau)
    (hbeta : IsGeodesicAt (I := I) (F.S.metric (-tau)) beta 0)
    (hbeta0 : beta 0 = alpha (Real.sqrt tau)) :
    ∃ phi : ℝ → ℝ, ∃ d : ℝ,
      phi 0 = redLength F.S 0 p (beta 0) tau ∧
      (fun r ↦ redLength F.S 0 p (beta r) tau) ≤ᶠ[𝓝 (0 : ℝ)] phi ∧
      HasDerivAt phi d 0 ∧
      d ≤ Real.sqrt 3 / Real.sqrt tau * Real.sqrt (redLength F.S 0 p (beta 0) tau) *
        Real.sqrt ((F.S.metric (-tau)).inner (beta 0)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0)) := by
  have hb : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  obtain ⟨c, hc, f, hf, hcenter, hcenterGeo, _hfix, hgerm, hend, hvel⟩ :=
    exists_lRegularizedGeodesic_tail_variation F.S F.isSolution 0 hb hgeo
      (by simpa only [Real.sq_sqrt htau.le, zero_sub] using hbeta) hbeta0
  obtain ⟨fnew, hfnew, hnew0, hnewfix, hnewend⟩ :=
    exists_smooth_variation_fixed_initial_germ f hf hc.2
  have hnewcenter : EqOn (fnew 0) alpha (Icc c (Real.sqrt tau)) := by
    rwa [hnew0]
  have hnewGeo : IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 (fnew 0) (Icc c (Real.sqrt tau)) := by
    rwa [hnew0]
  have hfixed : ∀ r, fnew r =ᶠ[𝓝 c] alpha := fun r ↦ (hnewfix r).trans hgerm
  have hback : ∀ s ∈ Icc (0 : ℝ) (Real.sqrt tau), 0 - s ^ 2 ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
    intro s _hs
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, zero_sub] using neg_nonpos.mpr (sq_nonneg s)
  obtain ⟨B, hB⟩ := ancientKappa_rmNormSqBounded_finrank F hF
  have hRm : ∃ B : ℝ, ∀ t ∈ Icc (0 - (Real.sqrt tau) ^ 2) 0, ∀ y : F.M,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (F.S.metric t) y 4 (F.S.rm04 t y) ≤ B := by
    refine ⟨B, fun t ht y ↦ hB t ?_ y⟩
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic] using ht.2
  have hmin : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lCost F.S 0 (alpha 0) (alpha (Real.sqrt tau)) ((Real.sqrt tau) ^ 2) := by
    simpa only [halpha0, Real.sq_sqrt htau.le] using hcost
  obtain ⟨phi, hphi, hupper, hd⟩ :=
    exists_redLength_upper_support_of_fixed_germ_variation F.S F.isSolution 0 (Real.sqrt tau)
      hc.1 hc.2 alpha halpha hmin fnew hfnew hnewcenter hnewGeo hfixed hback hRm
  have hendNew : (fun r ↦ fnew r (Real.sqrt tau)) =ᶠ[𝓝 (0 : ℝ)] beta :=
    Filter.EventuallyEq.trans (Filter.Eventually.of_forall hnewend) hend
  have hbase : fnew 0 (Real.sqrt tau) = beta 0 := hendNew.self_of_nhds
  have hvelNew : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r ↦ fnew r (Real.sqrt tau)) 0 =
      DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0 := by
    unfold DifferentialGeometry.Geometry.Metric.Defs.lVelocity
    exact congrArg (fun f : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace I (beta 0) ↦ f (1 : ℝ)) hendNew.mfderiv_eq
  have hcentralVel : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fnew 0) (Real.sqrt tau) =
      DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (Real.sqrt tau) := by rw [hnew0]; exact hvel
  let d : ℝ := (F.S.metric (-tau)).inner (beta 0)
    (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (Real.sqrt tau)) / (2 * Real.sqrt tau)
  have hderiv : HasDerivAt phi d 0 := by
    simp only [Real.sq_sqrt htau.le, zero_sub, hvelNew, hcentralVel] at hd
    dsimp only [d]
    convert hd using 1
    exact congrArg (fun q : F.M ↦ (F.S.metric (-tau)).inner q
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (Real.sqrt tau)) /
        (2 * Real.sqrt tau)) hbase.symm
  refine ⟨phi, d, ?_, ?_, hderiv, ?_⟩
  · simpa only [halpha0, Real.sq_sqrt htau.le, hbeta0] using hphi
  · filter_upwards [hendNew] with r hr
    simpa only [halpha0, Real.sq_sqrt htau.le, hr] using hupper r
  · have hp := abs_lRegularized_endpoint_pairing_le_of_ancient_action_eq_lCost
      F hF alpha halpha p htau (fun s hs ↦ hgeo s ⟨hs.1, hs.2.le⟩) hcost
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0)
    have hp' : |d| ≤ Real.sqrt 3 / Real.sqrt tau * Real.sqrt (redLength F.S 0 p (beta 0) tau) *
        Real.sqrt ((F.S.metric (-tau)).inner (beta 0)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0)) := by
      dsimp only [d]
      have hmetric : (F.S.metric (-tau)).inner (beta 0) =
          (F.S.metric (-tau)).inner (alpha (Real.sqrt tau)) := congrArg _ hbeta0
      rw [hmetric, hbeta0]
      convert hp using 1
    exact (le_abs_self d).trans hp'

end

section

open Set Filter
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Geodesic.Equation
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance lipschitzTopology : TopologicalSpace F.M := F.topology
local instance lipschitzCharted : ChartedSpace H F.M := F.charted
local instance lipschitzSmooth : IsManifold I ∞ F.M := F.smooth
local instance lipschitzT2 : T2Space F.M := F.t2
local instance lipschitzSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem sqrt_redLength_sub_le_distance_of_continuous_and_minimizers
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p x y : F.M) {tau : ℝ} (htau : 0 < tau)
    (hcont : Continuous (fun z ↦ redLength F.S 0 p z tau))
    (hmin : ∀ z : F.M, ∃ alpha : ℝ → F.M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧ alpha 0 = p ∧ alpha (Real.sqrt tau) = z ∧
      IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioc 0 (Real.sqrt tau)) ∧
      lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
        lCost F.S 0 p (alpha (Real.sqrt tau)) tau) :
    Real.sqrt (redLength F.S 0 p y tau) ≤ Real.sqrt (redLength F.S 0 p x tau) +
      Real.sqrt 3 / (2 * Real.sqrt tau) * (riemannianEDistOf (F.S.metric (-tau)) x y).toReal := by
  let _ : ConnectedSpace F.M := hF.connected
  have htime : -tau ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic] using neg_nonpos.mpr htau.le
  apply DifferentialGeometry.Geometry.sqrt_sub_le_distance_of_geodesic_upper_support
    (F.S.metric (-tau)) ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (F.atTime (-tau)) (hF.complete (-tau) htime)⟩ hcont
    (by positivity : 0 ≤ Real.sqrt 3 / (2 * Real.sqrt tau)) ?_ x y
    (DifferentialGeometry.riemannianEDistOf_ne_top _ _ _)
  intro gamma t hgamma _hpos
  let beta : ℝ → F.M := fun r ↦ gamma (r + t)
  have hbeta : IsGeodesicAt (I := I) (F.S.metric (-tau)) beta 0 := by
    simpa only [sub_self] using DifferentialGeometry.Geometry.isGeodesicAt_comp_add hgamma t
  obtain ⟨alpha, halpha, halpha0, hend, hgeo, hcost⟩ := hmin (gamma t)
  have hbeta0 : beta 0 = alpha (Real.sqrt tau) := by simpa only [beta, zero_add] using hend.symm
  obtain ⟨phi, d, heq, hupper, hd, hbound⟩ :=
    exists_redLength_upper_support_of_ancient_minimizer F hF p htau alpha beta
      halpha halpha0 hgeo hcost hbeta hbeta0
  have hshift : Tendsto (fun r : ℝ ↦ r - t) (𝓝 t) (𝓝 (0 : ℝ)) := by
    have hh : Continuous (fun r : ℝ ↦ r - t) := continuous_id.sub continuous_const
    simpa only [sub_self] using hh.tendsto t
  have hupper' : (fun r ↦ redLength F.S 0 p (gamma r) tau) ≤ᶠ[𝓝 t]
      (fun r ↦ phi (r - t)) := by
    filter_upwards [hshift hupper] with r hr
    change redLength F.S 0 p (gamma ((r - t) + t)) tau ≤ phi (r - t) at hr
    simpa only [sub_add_cancel] using hr
  have hderiv : HasDerivAt (fun r ↦ phi (r - t)) d t := by
    have hd' : HasDerivAt phi d (t - t) := by simpa only [sub_self] using hd
    have hp := HasDerivAt.comp t (h₂ := phi) (h := fun r : ℝ ↦ r - t) hd' ((hasDerivAt_id t).sub_const t)
    convert hp using 1 <;> first | rfl | simp only [mul_one]
  have hgammaDiff : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma (0 + t) := by
    simpa only [zero_add] using (DifferentialGeometry.Geometry.contMDiffAt_of_isGeodesicAt hgamma).mdifferentiableAt (by simp)
  have hvelocity : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0 = mfderiv 𝓘(ℝ, ℝ) I gamma t 1 := by
    have hv := DifferentialGeometry.Geometry.mfderiv_comp_add_apply_one 0 t hgammaDiff
    have hm : (mfderiv 𝓘(ℝ, ℝ) I gamma (0 + t) (1 : ℝ) : E) =
        (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ) : E) :=
      congrArg (fun s : ℝ ↦ (mfderiv 𝓘(ℝ, ℝ) I gamma s (1 : ℝ) : E)) (zero_add t)
    rw [hm] at hv
    exact hv
  refine ⟨fun r ↦ phi (r - t), d, ?_, hupper'.filter_mono nhdsWithin_le_nhds, hderiv, ?_⟩
  · simpa only [sub_self, beta, zero_add] using heq
  · have hbound' : d ≤ Real.sqrt 3 / Real.sqrt tau * Real.sqrt (redLength F.S 0 p (gamma t) tau) *
      Real.sqrt ((F.S.metric (-tau)).inner (gamma t)
        (mfderiv 𝓘(ℝ, ℝ) I gamma t 1) (mfderiv 𝓘(ℝ, ℝ) I gamma t 1)) := by
      simp only [hvelocity] at hbound
      have hbase : beta 0 = gamma t := congrArg gamma (zero_add t)
      have hmetric : (F.S.metric (-tau)).inner (beta 0) =
          (F.S.metric (-tau)).inner (gamma t) := congrArg _ hbase
      rw [hmetric, hbase] at hbound
      exact hbound
    have hfactor : 2 * (Real.sqrt 3 / (2 * Real.sqrt tau)) = Real.sqrt 3 / Real.sqrt tau := by ring
    rw [hfactor]
    exact hbound'

end

section

open Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance AncientSqrtLipschitz.topology : TopologicalSpace F.M := F.topology
local instance AncientSqrtLipschitz.charted : ChartedSpace H F.M := F.charted
local instance AncientSqrtLipschitz.smooth : IsManifold I ∞ F.M := F.smooth
private local instance t2 : T2Space F.M := F.t2
private local instance sigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem abs_sqrt_redLength_sub_le_rescaled_distance
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p x y : F.M) {tau : ℝ} (htau : 0 < tau) :
    |Real.sqrt (redLength F.S 0 p x tau) - Real.sqrt (redLength F.S 0 p y tau)| ≤
      Real.sqrt 3 / 2 * (riemannianEDistOf
        (scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.metric (-tau))) x y).toReal := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : T2Space (TangentBundle I F.M) := F.t2TangentBundle
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _ht, z, hz⟩ := hF.notFlat
    exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.metric t) z (by norm_num : 0 < 4) _ hz⟩
  have hroot (a b : F.M) := sqrt_redLength_sub_le_distance_of_continuous_and_minimizers
    F hF p a b htau (continuous_redLength_of_ancient F hF p htau)
    (fun z => exists_lRegularized_minimizer_of_ancient F hF p z htau)
  have hxy := hroot x y
  have hyx := hroot y x
  rw [riemannianEDistOf_comm] at hyx
  rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_inv]
  have heq : Real.sqrt 3 / 2 * ((Real.sqrt tau)⁻¹ *
      (riemannianEDistOf (F.S.metric (-tau)) x y).toReal) =
      Real.sqrt 3 / (2 * Real.sqrt tau) *
        (riemannianEDistOf (F.S.metric (-tau)) x y).toReal := by ring
  rw [heq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem redLength_le_of_rescaled_distance_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q x : F.M) {tau A D : ℝ} (htau : 0 < tau) (hD : 0 ≤ D)
    (hbase : redLength F.S 0 p q tau ≤ A)
    (hdist : riemannianEDistOf
      (scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.metric (-tau))) q x ≤
      ENNReal.ofReal D) :
    redLength F.S 0 p x tau ≤ (Real.sqrt A + Real.sqrt 3 / 2 * D) ^ 2 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : T2Space (TangentBundle I F.M) := F.t2TangentBundle
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _ht, z, hz⟩ := hF.notFlat
    exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.metric t) z (by norm_num : 0 < 4) _ hz⟩
  have hnonneg : 0 ≤ redLength F.S 0 p x tau := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    apply div_nonneg _ (by positivity)
    apply lCost_nonneg_of_scalar_nonneg F.S 0 htau.le
    intro s hs y
    simpa only [zero_sub] using (hC (-s) (by
      rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier]
      exact neg_nonpos.mpr hs.1) y).1
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
  rw [edistOf_scale, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal hD,
    Real.sqrt_inv] at hreal
  have hroot := sqrt_redLength_sub_le_distance_of_continuous_and_minimizers
    F hF p q x htau (continuous_redLength_of_ancient F hF p htau)
    (fun y ↦ exists_lRegularized_minimizer_of_ancient F hF p y htau)
  have hterm : Real.sqrt 3 / (2 * Real.sqrt tau) *
      (riemannianEDistOf (F.S.metric (-tau)) q x).toReal ≤
      Real.sqrt 3 / 2 * D := by
    calc
      _ = (Real.sqrt 3 / 2) * ((Real.sqrt tau)⁻¹ *
          (riemannianEDistOf (F.S.metric (-tau)) q x).toReal) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hreal (by positivity)
  have hbound : Real.sqrt (redLength F.S 0 p x tau) ≤
      Real.sqrt A + Real.sqrt 3 / 2 * D :=
    hroot.trans (add_le_add (Real.sqrt_le_sqrt hbase) hterm)
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg (redLength F.S 0 p x tau))
    (by positivity : 0 ≤ Real.sqrt A + Real.sqrt 3 / 2 * D)).2 hbound
  rwa [Real.sq_sqrt hnonneg] at hsq

theorem scalar_le_on_past_of_rescaled_distance_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q x : F.M) {tau A D s : ℝ} (htau : 0 < tau) (hD : 0 ≤ D)
    (hbase : redLength F.S 0 p q tau ≤ A)
    (hdist : riemannianEDistOf
      (scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.metric (-tau))) q x ≤
      ENNReal.ofReal D) (hs : s ≤ -tau) :
    tau * F.S.scalar s x ≤ 3 * (Real.sqrt A + Real.sqrt 3 / 2 * D) ^ 2 := by
  have hterminal := (le_div_iff₀ htau).mp
    (scalar_le_three_mul_redLength_div_of_ancient F hF p x htau)
  have hlength := redLength_le_of_rescaled_distance_le F hF p q x htau hD hbase hdist
  have hmon : F.S.scalar s x ≤ F.S.scalar (-tau) x := by
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let _ : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
    let _ : NeZero (Module.finrank ℝ E) := by
      obtain ⟨t, _ht, y, hy⟩ := hF.notFlat
      exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
        (F.S.metric t) y (by norm_num : 0 < 4) _ hy⟩
    have hcomplete : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular,
        RiemannianMetricComplete (I := I) (F.S.metric t) :=
      fun t ht ↦ ⟨hF.complete t (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset ht)⟩
    obtain ⟨K, hK⟩ := hF.exists_rmNormSq_le
    have hcurv : ∀ a b : ℝ, Icc a b ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular →
        ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ y : F.M,
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (F.S.metric t) y 4
            (F.S.rm04 t y) ≤ C := by
      intro a b hab
      exact ⟨K, fun t ht y ↦ hK t (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset (hab ht)) y⟩
    have hR : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular, ∀ y : F.M,
        metricAlgebraicCurvatureTensorAt (I := I) (F.S.metric t) y ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
      intro t ht y
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
        (I := I) (F.S.metric t) y).mpr
      intro n c v w
      simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
        hF.nonnegativeCurvatureOperator t (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset ht) y n c v w
    exact hamilton_ancient_scalar_two_time F.S F.isSolution hcomplete hcurv hR hs
      (fun r hr ↦ by
        simpa only [hF.regular_eq, mem_Iio] using hr.trans_lt (neg_lt_zero.mpr htau)) x
  nlinarith

theorem rmNorm_le_on_past_of_rescaled_distance_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q x : F.M) {tau A D s : ℝ} (htau : 0 < tau) (hD : 0 ≤ D)
    (hbase : redLength F.S 0 p q tau ≤ A)
    (hdist : riemannianEDistOf
      (scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.metric (-tau))) q x ≤
      ENNReal.ofReal D) (hs : s ≤ -tau) :
    let g := scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.metric s)
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        (3 * (Real.sqrt A + Real.sqrt 3 / 2 * D) ^ 2) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let g := scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.metric s)
  change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) ≤ _
  have hop : metricAlgebraicCurvatureTensorAt (I := I) g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    dsimp only [g]
    rw [metricAlgebraicCurvatureTensorAt_scaleMetric]
    apply algebraicCurvatureOperatorNonnegativeCone.smul_mem ?_ (inv_pos.mpr htau).le
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (F.S.metric s) x).mpr
    intro n c v w
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hF.nonnegativeCurvatureOperator s (hs.trans (neg_nonpos.mpr htau.le)) x n c v w
  have hscalar : metricScalarAt (I := I) g x ≤
      3 * (Real.sqrt A + Real.sqrt 3 / 2 * D) ^ 2 := by
    dsimp only [g]
    rw [metricScalarAt_scaleMetric, inv_inv]
    exact scalar_le_on_past_of_rescaled_distance_le F hF p q x htau hD hbase hdist hs
  exact (sqrt_metricRm_normSq_le_finrank_sq_mul_scalar g x hop).trans
    (mul_le_mul_of_nonneg_left hscalar (sq_nonneg _))

theorem scalar_le_of_rescaled_distance_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q x : F.M) {tau A D : ℝ} (htau : 0 < tau) (hD : 0 ≤ D)
    (hbase : redLength F.S 0 p q tau ≤ A)
    (hdist : riemannianEDistOf
      (scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.metric (-tau))) q x ≤
      ENNReal.ofReal D) :
    tau * F.S.scalar (-tau) x ≤ 3 * (Real.sqrt A + Real.sqrt 3 / 2 * D) ^ 2 := by
  exact scalar_le_on_past_of_rescaled_distance_le F hF p q x htau hD hbase hdist le_rfl

theorem rmNorm_le_of_rescaled_distance_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q x : F.M) {tau A D : ℝ} (htau : 0 < tau) (hD : 0 ≤ D)
    (hbase : redLength F.S 0 p q tau ≤ A)
    (hdist : riemannianEDistOf
      (scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.metric (-tau))) q x ≤
      ENNReal.ofReal D) :
    let g := scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.metric (-tau))
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        (3 * (Real.sqrt A + Real.sqrt 3 / 2 * D) ^ 2) := by
  exact rmNorm_le_on_past_of_rescaled_distance_le F hF p q x htau hD hbase hdist le_rfl

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
