module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSpeed
public import DifferentialGeometry.Analysis.Integration.Gaussian.DistanceCoercivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.TerminalRicci
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientTerminalBounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DifferentialGeometry.Geometry.Metric.Family.DistanceContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientPrefix
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSqrtLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostLocalRicci

@[expose] public section

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section



open _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance movingDistanceTopology : TopologicalSpace F.M := F.topology
local instance movingDistanceCharted : ChartedSpace H F.M := F.charted
local instance movingDistanceSmooth : IsManifold I ∞ F.M := F.smooth
local instance movingDistanceT2 : T2Space F.M := F.t2
local instance movingDistanceSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem absolutelyContinuousOnInterval_moving_distance
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (x y : ℝ → F.M)
    (hx : ContMDiffOn 𝓘(ℝ, ℝ) I 1 x (Icc a b))
    (hy : ContMDiffOn 𝓘(ℝ, ℝ) I 1 y (Icc a b)) :
    AbsolutelyContinuousOnInterval
      (fun t => (riemannianEDistOf (F.S.metric (-t)) (x t) (y t)).toReal) a b := by
  let _ : ConnectedSpace F.M := hF.connected
  obtain ⟨K, hK⟩ := ancientKappa_rmNormSqBounded_finrank F hF
  have hreg : Icc ((0 : ℝ) - b) (0 - a) ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := by
    intro t ht
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, mem_Iio] using ht.2.trans_lt (by linarith : 0 - a < 0)
  have hRm (t : ℝ) (ht : t ∈ Icc ((0 : ℝ) - b) (0 - a)) (z : F.M) :
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (F.S.metric t) z 4 (F.S.rm04 t z) ≤ K :=
    hK t (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset (hreg ht)) z
  simpa only [zero_sub] using
    absolutelyContinuousOnInterval_riemannianEDistOf_toReal_of_normSq0S_metricRm04_le
      F.S F.isSolution hab hreg hRm x y hx hy

end

section



open _root_.Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped ENNReal _root_.Manifold ContDiff _root_.Topology _root_.Bundle


open CanonicalNeighborhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  (F : PointedFlowData (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance terminalDistanceTopology : TopologicalSpace F.M := F.topology
local instance terminalDistanceCharted : ChartedSpace H F.M := F.charted
local instance terminalDistanceSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalDistanceT2 : T2Space F.M := F.t2

private theorem continuousWithinAt_moving_distance_zero
    (x y : ℝ → F.M) (hx : ContinuousAt x 0) (hy : ContinuousAt y 0)
    (hxy : x 0 = y 0) :
    ContinuousWithinAt
      (fun t => (riemannianEDistOf (F.S.metric (-t)) (x t) (y t)).toReal)
      (Ici 0) 0 := by
  let g : ℝ → SmoothRiemannianMetric I F.M := fun t => F.S.metric (-|t|)
  have hquad : Continuous (metricTimeBundleQuad g (univ : Set ℝ)) := by
    have hb := DifferentialGeometry.Geometry.Metric.Family.metricTimeBundleQuad_cont_of_metricFamilySmoothOn
      F.S.metric F.isSolution.smoothMetric (Subset.refl DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier)
    let f : {t : ℝ // t ∈ (univ : Set ℝ)} × TangentBundle I F.M →
        DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier × TangentBundle I F.M :=
      fun q => (⟨-|q.1.1|, by
        rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier]
        exact neg_nonpos.mpr (abs_nonneg (q.1.1 : ℝ))⟩, q.2)
    have hf : Continuous f := by
      apply Continuous.prodMk _ continuous_snd
      apply Continuous.subtype_mk
      exact (continuous_abs.comp (continuous_subtype_val.comp continuous_fst)).neg
    exact hb.comp hf
  let p := x 0
  have hx0 : Tendsto (fun t : ℝ => riemannianEDistOf (g t) p (x t)) (𝓝 0) (𝓝 0) := by
    have hh := (DifferentialGeometry.continuousAt_riemannianEDistOf_center_of_continuous_metric g (Filter.univ_mem) hquad p).tendsto.comp
      (continuousAt_id.prodMk hx).tendsto
    simpa only [p, Function.comp_def, id_eq, riemannianEDistOf_self] using hh
  have hy0 : Tendsto (fun t : ℝ => riemannianEDistOf (g t) p (y t)) (𝓝 0) (𝓝 0) := by
    have hpair : Tendsto (fun t : ℝ => (t, y t)) (𝓝 0) (𝓝 (0, p)) := by
      simpa only [id_eq, p, hxy] using (continuousAt_id.prodMk hy).tendsto
    have hh := (DifferentialGeometry.continuousAt_riemannianEDistOf_center_of_continuous_metric g (Filter.univ_mem) hquad p).tendsto.comp hpair
    simpa only [Function.comp_def, riemannianEDistOf_self] using hh
  have hsum : Tendsto (fun t : ℝ => riemannianEDistOf (g t) p (x t) +
      riemannianEDistOf (g t) p (y t)) (𝓝 0) (𝓝 0) := by simpa using hx0.add hy0
  have hed : Tendsto (fun t : ℝ => riemannianEDistOf (g t) (x t) (y t)) (𝓝 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le)
    intro t
    simpa only [riemannianEDistOf_comm (g t) (x t) p] using
      riemannianEDistOf_triangle (g t) (x t) p (y t)
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hed
  change Tendsto _ (𝓝[Ici 0] 0) _
  simp only [neg_zero, hxy, riemannianEDistOf_self, ENNReal.toReal_zero]
  apply (hreal.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_def, g, abs_of_nonneg (mem_Ici.mp ht)]

theorem continuousOn_moving_distance_from_common_initial_point
    [I.Boundaryless] {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {tau : ℝ} (x y : ℝ → F.M)
    (hx0 : ContinuousAt x 0) (hy0 : ContinuousAt y 0) (hxy : x 0 = y 0)
    (hx : ∀ s ∈ Ioc 0 tau, ContMDiffAt 𝓘(ℝ, ℝ) I 1 x s)
    (hy : ∀ s ∈ Ioc 0 tau, ContMDiffAt 𝓘(ℝ, ℝ) I 1 y s) :
    ContinuousOn
      (fun t => (riemannianEDistOf (F.S.metric (-t)) (x t) (y t)).toReal)
      (Icc 0 tau) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    exact (continuousWithinAt_moving_distance_zero F x y hx0 hy0 hxy).mono Icc_subset_Ici_self
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hhalf : 0 < t / 2 := half_pos htpos
  have hhalf_le : t / 2 ≤ tau := (half_le_self htpos.le).trans ht.2
  have hac := Perelman.KappaSolutions.absolutelyContinuousOnInterval_moving_distance
    F hF hhalf hhalf_le x y
    (fun s hs => (hx s ⟨hhalf.trans_le hs.1, hs.2⟩).contMDiffWithinAt)
    (fun s hs => (hy s ⟨hhalf.trans_le hs.1, hs.2⟩).contMDiffWithinAt)
  have hc := hac.continuousOn t (by simpa only [uIcc_of_le hhalf_le] using
    (show t ∈ Icc (t / 2) tau from ⟨half_le_self htpos.le, ht.2⟩))
  apply hc.mono_of_mem_nhdsWithin
  rw [uIcc_of_le hhalf_le]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (half_lt_self htpos))]
    with s hs hsleft
  exact ⟨hsleft, hs.2⟩

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood Set MeasureTheory
open _root_.Bundle Filter Function DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
local instance physicalSpeedTopology : TopologicalSpace F.M := F.topology
local instance physicalSpeedCharted : ChartedSpace H F.M := F.charted
local instance physicalSpeedSmooth : IsManifold I ∞ F.M := F.smooth
local instance physicalSpeedT2 : T2Space F.M := F.t2
local instance physicalSpeedSigma : SigmaCompactSpace F.M := F.sigmaCompact

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem lSpeedSq_squareRootReparametrization_le_of_ancient_action_eq_lCost
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (x y : F.M) {s tau : ℝ} (hs : 0 < s) (hst : s ≤ tau)
    (hstart : alpha 0 = x) (hend : alpha (Real.sqrt tau) = y)
    (hgeo : IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioo 0 (Real.sqrt tau)))
    (hcost : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lCost F.S 0 (alpha 0) (alpha (Real.sqrt tau)) tau) :
    (F.S.metric (-s)).inner (squareRootReparametrization alpha s)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (squareRootReparametrization alpha) s)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (squareRootReparametrization alpha) s) ≤
      3 * Real.sqrt tau * redLength F.S 0 x y tau / (s ^ (3 / 2 : ℝ)) := by
  rw [hstart] at hcost
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have htauSqrt : 0 < Real.sqrt tau := Real.sqrt_pos.mpr (hs.trans_le hst)
  have hsqrtLe : Real.sqrt s ≤ Real.sqrt tau := Real.sqrt_le_sqrt hst
  have hLag := lRegularizedLagrangian_continuousOn_carrier F.S F.isSolution alpha halpha
  have hcont : ContinuousOn (lRegularizedLagrangian F.S 0 alpha) (Icc 0 (Real.sqrt tau)) := by
    apply hLag.comp (continuous_const.prodMk continuous_id).continuousOn
    intro r hr
    change (0 : ℝ) - r ^ 2 ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, zero_sub] using neg_nonpos.mpr (sq_nonneg r)
  have hInt : IntervalIntegrable (lRegularizedLagrangian F.S 0 alpha) volume 0 (Real.sqrt tau) :=
    (by rw [← uIcc_of_le htauSqrt.le] at hcont; exact hcont.intervalIntegrable)
  have hIntHead : IntervalIntegrable (lRegularizedLagrangian F.S 0 alpha) volume 0 (Real.sqrt s) :=
    hInt.mono_set (by rw [uIcc_of_le hsqrt.le, uIcc_of_le htauSqrt.le]; exact Icc_subset_Icc le_rfl hsqrtLe)
  have hIntTail : IntervalIntegrable (lRegularizedLagrangian F.S 0 alpha) volume (Real.sqrt s) (Real.sqrt tau) :=
    hInt.mono_set (by rw [uIcc_of_le hsqrtLe, uIcc_of_le htauSqrt.le]; exact Icc_subset_Icc hsqrt.le le_rfl)
  have hscalar : ∀ r ∈ Icc 0 tau, ∀ z : F.M, 0 ≤ F.S.scalar (0-r) z := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    intro r hr z
    exact (hC (0-r) (by simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, zero_sub] using neg_nonpos.mpr hr.1) z).1
  have htail : 0 ≤ lRegularizedAction F.S 0 alpha (Real.sqrt s) (Real.sqrt tau) := by
    apply intervalIntegral.integral_nonneg hsqrtLe
    intro r hr
    have hr2 : r ^ 2 ≤ tau := (pow_le_pow_left₀ (hsqrt.le.trans hr.1) hr.2 2).trans_eq (Real.sq_sqrt (hs.trans_le hst).le)
    dsimp only [lRegularizedLagrangian]
    exact add_nonneg (mul_nonneg (by norm_num) (lRegularizedSpeedSq_nonneg F.S 0 alpha r))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r)) (hscalar (r^2) ⟨sq_nonneg r, hr2⟩ (alpha r)))
  have hadd := lRegularizedAction_add F.S 0 alpha 0 (Real.sqrt s) (Real.sqrt tau) hIntHead hIntTail
  have hact : lRegularizedAction F.S 0 alpha 0 (Real.sqrt s) ≤ lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) := by linarith
  have hspeed := lRegularizedSpeedSq_le_six_action_div_of_ancient F hF alpha halpha hsqrt (fun r hr => hgeo r ⟨hr.1, hr.2.trans_le hsqrtLe⟩)
  have hsAct : lRegularizedAction F.S 0 alpha 0 (Real.sqrt s) ≤
      2 * Real.sqrt tau * redLength F.S 0 x y tau := by
    calc
      _ ≤ lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) := hact
      _ = lCost F.S 0 x (alpha (Real.sqrt tau)) tau := hcost
      _ = 2 * Real.sqrt tau * redLength F.S 0 x y tau := by rw [hend]; unfold redLength; field_simp [htauSqrt.ne']
  have hspeed2 : lRegularizedSpeedSq F.S 0 alpha (Real.sqrt s) ≤
      6 * (2 * Real.sqrt tau * redLength F.S 0 x y tau) / Real.sqrt s :=
    hspeed.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsAct (by norm_num)) hsqrt.le)
  have hvel := lVelocity_squareRootReparametrization_of_pos (I := I) alpha hs
  have hmetric := metric_smul2 (I := I) (F.S.metric (-s)) (2 * Real.sqrt s)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (squareRootReparametrization alpha) s)
  have hsq : (Real.sqrt s)^2 = s := Real.sq_sqrt hs.le
  dsimp only [lRegularizedSpeedSq] at hspeed2
  rw [Real.sq_sqrt hs.le, zero_sub] at hspeed2
  change (F.S.metric (-s)).inner (alpha (Real.sqrt s))
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (Real.sqrt s)) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (Real.sqrt s)) ≤ _ at hspeed2
  rw [hvel] at hspeed2
  have hspeed3 := hmetric.symm.trans_le hspeed2
  dsimp only [squareRootReparametrization] at hspeed3 ⊢
  have hpower : s ^ (3 / 2 : ℝ) = s * Real.sqrt s := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpower]
  apply (le_div_iff₀ (mul_pos hs hsqrt)).mpr
  have hfactor : 2 * Real.sqrt s * (2 * Real.sqrt s) = 4 * s := by nlinarith [hsq]
  rw [hfactor] at hspeed3
  have hc := (le_div_iff₀ hsqrt).mp hspeed3
  nlinarith

end

section




open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Analysis.Integration

open _root_.Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped ENNReal _root_.Manifold ContDiff _root_.Topology _root_.Bundle


open CanonicalNeighborhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance geometricDistanceTopology : TopologicalSpace F.M := F.topology
local instance geometricDistanceCharted : ChartedSpace H F.M := F.charted
local instance geometricDistanceSmooth : IsManifold I ∞ F.M := F.smooth
local instance geometricDistanceT2 : T2Space F.M := F.t2
local instance geometricDistanceSigma : SigmaCompactSpace F.M := F.sigmaCompact

omit [I.Boundaryless] in
private theorem ancient_reduced_length_nonneg
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau) : 0 ≤ redLength F.S 0 p q tau := by
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  apply div_nonneg _ (by positivity)
  apply lCost_nonneg_of_scalar_nonneg F.S 0 htau.le
  intro s hs z
  simpa only [zero_sub] using (hC (-s) (by
    rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier]
    exact neg_nonpos.mpr hs.1) z).1

private theorem physicalSpeed_of_ancient_minimizer
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (p q : F.M) {s tau : ℝ} (hs : 0 < s) (hst : s ≤ tau)
    (hstart : alpha 0 = p) (hend : alpha (Real.sqrt tau) = q)
    (hgeo : IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioc 0 (Real.sqrt tau)))
    (hcost : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lCost F.S 0 p (alpha (Real.sqrt tau)) tau) :
    Real.sqrt ((F.S.metric (-s)).inner (squareRootReparametrization alpha s)
      (mfderiv 𝓘(ℝ, ℝ) I (squareRootReparametrization alpha) s 1)
      (mfderiv 𝓘(ℝ, ℝ) I (squareRootReparametrization alpha) s 1)) ≤
        Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * s ^ (-(3 / 4) : ℝ) *
          Real.sqrt (redLength F.S 0 p q tau) := by
  have hspeed := lSpeedSq_squareRootReparametrization_le_of_ancient_action_eq_lCost F hF
    alpha halpha p q hs hst hstart hend (fun r hr => hgeo r ⟨hr.1, hr.2.le⟩)
    (by simpa only [hstart] using hcost)
  have hL := ancient_reduced_length_nonneg F hF p q (hs.trans_le hst)
  have h := Real.sqrt_le_sqrt hspeed
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at h
  have hquarter : Real.sqrt (Real.sqrt tau) = tau ^ ((1 / 4) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (hs.trans_le hst).le]
    norm_num
  have hthreequarter : Real.sqrt (s ^ ((3 / 2) : ℝ)) = s ^ ((3 / 4) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
    norm_num
  rw [hquarter, hthreequarter] at h
  change Real.sqrt _ ≤ _ at h
  calc
    _ ≤ (Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * Real.sqrt (redLength F.S 0 p q tau)) /
        s ^ ((3 / 4) : ℝ) := h
    _ = _ := by rw [div_eq_mul_inv, ← Real.rpow_neg hs.le]; ring

private theorem exists_reduced_minimizing_curves_with_endpoint_controls
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q₁ q₂ : F.M) {tau : ℝ} (htau : 0 < tau) :
    let L₁ := redLength F.S 0 p q₁ tau
    let L₂ := redLength F.S 0 p q₂ tau
    let B := fun s : ℝ => 1 + tau ^ ((1 / 4) : ℝ) * s ^ (-(1 / 4) : ℝ) *
      (Real.sqrt L₁ + Real.sqrt L₂)
    ∃ gamma₁ gamma₂ : ℝ → F.M,
      gamma₁ 0 = p ∧ gamma₂ 0 = p ∧ gamma₁ tau = q₁ ∧ gamma₂ tau = q₂ ∧
      ContinuousOn (fun s => (riemannianEDistOf (F.S.metric (-s))
        (gamma₁ s) (gamma₂ s)).toReal) (Icc 0 tau) ∧
      (∀ s ∈ Ioc 0 tau, ContMDiffAt 𝓘(ℝ, ℝ) I 1 gamma₁ s ∧
        ContMDiffAt 𝓘(ℝ, ℝ) I 1 gamma₂ s) ∧
      (∀ s ∈ Ioc 0 tau,
        Real.sqrt ((F.S.metric (-s)).inner (gamma₁ s)
          (mfderiv 𝓘(ℝ, ℝ) I gamma₁ s 1) (mfderiv 𝓘(ℝ, ℝ) I gamma₁ s 1)) ≤
          Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * s ^ (-(3 / 4) : ℝ) * Real.sqrt L₁) ∧
      (∀ s ∈ Ioc 0 tau,
        Real.sqrt ((F.S.metric (-s)).inner (gamma₂ s)
          (mfderiv 𝓘(ℝ, ℝ) I gamma₂ s 1) (mfderiv 𝓘(ℝ, ℝ) I gamma₂ s 1)) ≤
          Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * s ^ (-(3 / 4) : ℝ) * Real.sqrt L₂) ∧
      (∀ s ∈ Ioc 0 tau, ∀ z : F.M, ∀ w : TangentSpace I z,
        (riemannianEDistOf (F.S.metric (-s)) (gamma₁ s) z <
            ENNReal.ofReal (Real.sqrt s / B s) ∨
          riemannianEDistOf (F.S.metric (-s)) (gamma₂ s) z <
            ENNReal.ofReal (Real.sqrt s / B s)) →
        ricciTensor (F.S.metric (-s)) z w w ≤
          3 * (B s) ^ 2 / s * (F.S.metric (-s)).inner z w w) := by
  obtain ⟨alpha₁, ha₁, h0₁, ht₁, hg₁, hc₁⟩ :=
    exists_lRegularized_minimizer_of_ancient F hF p q₁ htau
  obtain ⟨alpha₂, ha₂, h0₂, ht₂, hg₂, hc₂⟩ :=
    exists_lRegularized_minimizer_of_ancient F hF p q₂ htau
  let gamma₁ := squareRootReparametrization alpha₁
  let gamma₂ := squareRootReparametrization alpha₂
  have hsmooth₁ : ∀ s ∈ Ioc 0 tau, ContMDiffAt 𝓘(ℝ, ℝ) I 1 gamma₁ s := by
    intro s hs
    exact ha₁.contMDiffAt.comp s (Real.contDiffAt_sqrt hs.1.ne').contMDiffAt
  have hsmooth₂ : ∀ s ∈ Ioc 0 tau, ContMDiffAt 𝓘(ℝ, ℝ) I 1 gamma₂ s := by
    intro s hs
    exact ha₂.contMDiffAt.comp s (Real.contDiffAt_sqrt hs.1.ne').contMDiffAt
  have hgamma₁0 : gamma₁ 0 = p := by
    simp only [gamma₁, squareRootReparametrization, Real.sqrt_zero, h0₁]
  have hgamma₂0 : gamma₂ 0 = p := by
    simp only [gamma₂, squareRootReparametrization, Real.sqrt_zero, h0₂]
  refine ⟨gamma₁, gamma₂, hgamma₁0, hgamma₂0, ht₁, ht₂, ?_, ?_, ?_, ?_, ?_⟩
  · apply continuousOn_moving_distance_from_common_initial_point F hF gamma₁ gamma₂
      (ha₁.continuous.comp Real.continuous_sqrt).continuousAt
      (ha₂.continuous.comp Real.continuous_sqrt).continuousAt
      (hgamma₁0.trans hgamma₂0.symm) hsmooth₁ hsmooth₂
  · exact fun s hs => ⟨hsmooth₁ s hs, hsmooth₂ s hs⟩
  · intro s hs
    exact physicalSpeed_of_ancient_minimizer F hF alpha₁ ha₁ p q₁ hs.1 hs.2 h0₁ ht₁ hg₁ hc₁
  · intro s hs
    exact physicalSpeed_of_ancient_minimizer F hF alpha₂ ha₂ p q₂ hs.1 hs.2 h0₂ ht₂ hg₂ hc₂
  · intro s hs
    apply ricciTensor_le_on_endpoint_balls_of_sqrt_redLength_lipschitz F hF p
      (gamma₁ s) (gamma₂ s) q₁ q₂ hs.1 htau
      (redLength_prefix_le_of_ancient_action_eq_lCost F hF alpha₁ ha₁ p q₁ hs.1 hs.2 h0₁ ht₁ hc₁)
      (redLength_prefix_le_of_ancient_action_eq_lCost F hF alpha₂ ha₂ p q₂ hs.1 hs.2 h0₂ ht₂ hc₂)
    · exact fun z => scalar_le_three_mul_redLength_div_of_ancient F hF p z hs.1
    · let _ : NeZero (Module.finrank ℝ E) := by
        obtain ⟨t, ht, z, hz⟩ := hF.notFlat
        exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
          (F.S.metric t) z (by norm_num : 0 < 4) _ hz⟩
      exact fun x y => sqrt_redLength_sub_le_distance_of_continuous_and_minimizers F hF p x y hs.1
        (continuous_redLength_of_ancient F hF p hs.1)
        (fun z => exists_lRegularized_minimizer_of_ancient F hF p z hs.1)

theorem ancient_reducedCost_two_point_between
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q₁ q₂ : F.M) {tau : ℝ} (htau : 0 < tau) :
    (1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) *
        ((riemannianEDistOf (F.S.metric (-tau)) q₁ q₂).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p q₁ tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p q₂ tau / (2 * Real.sqrt tau) := by
  have hdim : 2 ≤ Module.finrank ℝ E := by
    by_contra hdim
    have hsmall : Module.finrank ℝ E ≤ 1 := by omega
    obtain ⟨t, _, x, hx⟩ := hF.notFlat
    apply hx
    change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (F.S.metric t) x 4
      (metricRm04At (F.S.metric t) x) = 0
    rw [metricRm04At_eq_zero_of_finrank_le_one _ hsmall]
    exact ((DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (F.S.metric t) x 4).inner_self_eq_zero_iff
      0).2 rfl
  let _ : ConnectedSpace F.M := hF.connected
  let L₁ := redLength F.S 0 p q₁ tau
  let L₂ := redLength F.S 0 p q₂ tau
  have hL₁ : 0 ≤ L₁ := ancient_reduced_length_nonneg F hF p q₁ htau
  have hL₂ : 0 ≤ L₂ := ancient_reduced_length_nonneg F hF p q₂ htau
  obtain ⟨gamma₁, gamma₂, h0₁, h0₂, ht₁, ht₂, hcont, hsmooth, hspeed₁, hspeed₂, hRic⟩ :=
    exists_reduced_minimizing_curves_with_endpoint_controls F hF p q₁ q₂ htau
  let d := fun s : ℝ => (riemannianEDistOf (F.S.metric (-s)) (gamma₁ s) (gamma₂ s)).toReal
  have hac : ∀ c ∈ Ioc (0 : ℝ) tau, AbsolutelyContinuousOnInterval d c tau := by
    intro c hc
    exact Perelman.KappaSolutions.absolutelyContinuousOnInterval_moving_distance
      F hF hc.1 hc.2 gamma₁ gamma₂
      (fun s hs => (hsmooth s ⟨hc.1.trans_le hs.1, hs.2⟩).1.contMDiffWithinAt)
      (fun s hs => (hsmooth s ⟨hc.1.trans_le hs.1, hs.2⟩).2.contMDiffWithinAt)
  have hzero : d 0 = 0 := by simp [d, h0₁, h0₂, riemannianEDistOf_self]
  have hnonneg : 0 ≤ d tau := ENNReal.toReal_nonneg
  have hdini : ∀ t ∈ Ioo (0 : ℝ) tau, ∀ ε > 0, ∀ᶠ s in 𝓝[>] t,
      slope d t s ≤ (2 * ((Module.finrank ℝ E : ℝ) + 1)) * t ^ (-(1 / 2) : ℝ) +
        (2 * ((Module.finrank ℝ E : ℝ) + 1) + Real.sqrt 3) * (Real.sqrt L₁ + Real.sqrt L₂) *
          tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) + ε := by
    intro t ht
    let B := 1 + tau ^ ((1 / 4) : ℝ) * t ^ (-(1 / 4) : ℝ) *
      (Real.sqrt L₁ + Real.sqrt L₂)
    have hB : 0 < B := by
      dsimp only [B]
      have hp₁ := Real.rpow_nonneg htau.le ((1 / 4) : ℝ)
      have hp₂ := Real.rpow_nonneg ht.1.le (-(1 / 4) : ℝ)
      positivity
    have htreg : (0 : ℝ) - t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := by
      simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, mem_Iio, zero_sub] using neg_neg_of_pos ht.1
    have hcomplete : RiemannianMetricComplete (F.S.metric (0 - t)) :=
      ⟨hF.complete (0 - t) (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset htreg)⟩
    have hh := upperRightDiniLE_moving_distance_of_endpoint_ricci_bounds_of_two_le_finrank
      F.S F.isSolution hdim
      ht.1 hB htreg hcomplete gamma₁ gamma₂ (hsmooth t ⟨ht.1, ht.2.le⟩).1
      (hsmooth t ⟨ht.1, ht.2.le⟩).2 (by simpa only [zero_sub] using hspeed₁ t ⟨ht.1, ht.2.le⟩)
      (by simpa only [zero_sub] using hspeed₂ t ⟨ht.1, ht.2.le⟩)
      (by simpa only [zero_sub, B, L₁, L₂] using hRic t ⟨ht.1, ht.2.le⟩)
    have hrpow : t ^ (-(1 / 4) : ℝ) / Real.sqrt t = t ^ (-(3 / 4) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub ht.1]
      norm_num
    have hinv : 1 / Real.sqrt t = t ^ (-(1 / 2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, one_div, Real.rpow_neg ht.1.le]
    have hcoef : 2 * ((Module.finrank ℝ E : ℝ) + 1) * B / Real.sqrt t +
        Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) * Real.sqrt L₁ +
        Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) * Real.sqrt L₂ =
        (2 * ((Module.finrank ℝ E : ℝ) + 1)) * t ^ (-(1 / 2) : ℝ) +
          (2 * ((Module.finrank ℝ E : ℝ) + 1) + Real.sqrt 3) *
          (Real.sqrt L₁ + Real.sqrt L₂) * tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) := by
      dsimp only [B]
      calc
        _ = 2 * ((Module.finrank ℝ E : ℝ) + 1) * (1 / Real.sqrt t) +
            2 * ((Module.finrank ℝ E : ℝ) + 1) * tau ^ ((1 / 4) : ℝ) *
            (Real.sqrt L₁ + Real.sqrt L₂) * (t ^ (-(1 / 4) : ℝ) / Real.sqrt t) +
            Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) * Real.sqrt L₁ +
            Real.sqrt 3 * tau ^ ((1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) * Real.sqrt L₂ := by ring
        _ = _ := by rw [hrpow, hinv]; ring
    simpa only [UpperRightDiniLE, zero_sub, hcoef, L₁, L₂, d] using hh
  have ha : Real.sqrt 3 ≤ (Module.finrank ℝ E : ℝ) + 1 := by
    have hn : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    have hs : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hh := two_point_coercivity_of_upper_dini_sum_bound_interval_scaled ha htau hL₁ hL₂
    hcont hac hzero hnonneg hdini
  dsimp only [d, L₁, L₂, redLength] at hh
  rw [ht₁, ht₂] at hh
  linarith

private theorem ancient_reducedCost_two_point
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau) :
    (1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) *
        ((riemannianEDistOf (F.S.metric (-tau)) p q).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p p tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p q tau / (2 * Real.sqrt tau) := by
  exact ancient_reducedCost_two_point_between F hF p p q htau

private theorem ancientKappaThree_reducedCost_two_point_between
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p q₁ q₂ : F.M) {tau : ℝ} (htau : 0 < tau) :
    collapsedVolumeChi *
        ((riemannianEDistOf (F.S.metric (-tau)) q₁ q₂).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p q₁ tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p q₂ tau / (2 * Real.sqrt tau) := by
  simpa only [hdim, Nat.cast_ofNat, collapsedVolumeChi] using
    ancient_reducedCost_two_point_between F hF p q₁ q₂ htau

theorem ancientKappaThree_reducedCost_two_point
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau) :
    collapsedVolumeChi *
        ((riemannianEDistOf (F.S.metric (-tau)) p q).toReal) ^ 2 / tau - 1 -
      lCost F.S 0 p p tau / (2 * Real.sqrt tau) ≤
        lCost F.S 0 p q tau / (2 * Real.sqrt tau) := by
  exact ancientKappaThree_reducedCost_two_point_between F hF hdim p p q htau

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
