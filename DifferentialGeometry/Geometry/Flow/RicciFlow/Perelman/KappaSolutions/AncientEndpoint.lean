module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientTerminalBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientTerminalMinimizer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.TraceCorollaries
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Hamilton.Basic

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

@[expose] public section

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lHamilton_ge_neg_scalar_div_of_ancient
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hcomplete : ∀ t ∈ D.regular,
      RiemannianMetricComplete (I := I) (S.metric t))
    (hcurv : ∀ a b : ℝ, Icc a b ⊆ D.regular →
      ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : M,
        normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (T : ℝ) {tau : ℝ} (htau : 0 < tau)
    (hregular : Iic (T - tau) ⊆ D.regular)
    (x : M) (V : TangentSpace I x) :
    -(S.scalar (T - tau) x / tau) ≤ lHamilton S T tau x V := by
  have ht : T - tau ∈ D.regular := hregular (mem_Iic.mpr le_rfl)
  have h := hamilton_ancient_backward_time_trace (I := I) S hS
    hcomplete hcurv hR T ⟨tau, htau⟩ hregular x V
  change 0 ≤ -deriv (fun s : ℝ => S.scalar (T - s) x) tau -
    2 * (S.metric (T - tau)).inner x
      (gradientFun (I := I) (S.metric (T - tau))
        (S.scalar (T - tau)) x) V +
    2 * S.ricciAt (T - tau) x (vec2 V V) at h
  rw [lHamilton_eq S hS T tau ht x V]
  linarith

theorem lHamSq_ge_neg_sq_mul_scalar_of_ancient
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hcomplete : ∀ t ∈ D.regular,
      RiemannianMetricComplete (I := I) (S.metric t))
    (hcurv : ∀ a b : ℝ, Icc a b ⊆ D.regular →
      ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : M,
        normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (T : ℝ) (alpha : ℝ → M) {s : ℝ} (hs : s ≠ 0)
    (hregular : Iic (T - s ^ 2) ⊆ D.regular) :
    -(s ^ 2 * S.scalar (T - s ^ 2) (alpha s)) ≤ lHamSq S T alpha s := by
  let V : TangentSpace I (alpha s) := (2 * s)⁻¹ • DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s
  have hV : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s = (2 * s) • V := by
    dsimp only [V]
    rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero (by norm_num) hs), one_smul]
  have h := mul_le_mul_of_nonneg_left
    (lHamilton_ge_neg_scalar_div_of_ancient S hS hcomplete hcurv hR T
      (sq_pos_of_ne_zero hs) hregular (alpha s) V) (pow_nonneg (by exact sq_nonneg s) 2)
  rw [lHamSq_eq S T alpha s V hV]
  calc
    -(s ^ 2 * S.scalar (T - s ^ 2) (alpha s)) =
        (s ^ 2) ^ 2 * -(S.scalar (T - s ^ 2) (alpha s) / s ^ 2) := by
      field_simp [hs]
    _ ≤ (s ^ 2) ^ 2 * lHamilton S T (s ^ 2) (alpha s) V := h
    _ = s ^ 4 * lHamilton S T (s ^ 2) (alpha s) V := by ring

theorem lK_ge_neg_lRegularizedAction_of_ancient
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hcomplete : ∀ t ∈ D.regular,
      RiemannianMetricComplete (I := I) (S.metric t))
    (hcurv : ∀ a b : ℝ, Icc a b ⊆ D.regular →
      ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : M,
        normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (T : ℝ) (alpha : ℝ → M) {b : ℝ} (hb : 0 ≤ b)
    (hregular : ∀ s ∈ Ioc 0 b, Iic (T - s ^ 2) ⊆ D.regular)
    (hLag : IntervalIntegrable (lRegularizedLagrangian S T alpha)
      MeasureTheory.volume 0 b)
    (hHam : IntervalIntegrable (lHamSq S T alpha) MeasureTheory.volume 0 b) :
    -lRegularizedAction S T alpha 0 b ≤ lK S T alpha b := by
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 b) :
      -lRegularizedLagrangian S T alpha s ≤ 2 * lHamSq S T alpha s := by
    by_cases hs0 : s = 0
    · subst s
      have hspeed := metric_inner_self_nonneg (S.metric T) (alpha 0)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha 0)
      norm_num [lRegularizedLagrangian, lHamSq]
      exact hspeed
    have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have hbound := lHamSq_ge_neg_sq_mul_scalar_of_ancient S hS hcomplete hcurv hR T
      alpha hs0 (hregular s ⟨hspos, hs.2⟩)
    have hspeed : 0 ≤ (S.metric (T - s ^ 2)).inner (alpha s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) :=
      metric_inner_self_nonneg _ _ _
    dsimp only [lRegularizedLagrangian]
    linarith
  have h := intervalIntegral.integral_mono_on hb hLag.neg (hHam.const_mul 2) hpoint
  simpa only [Pi.neg_apply, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    lRegularizedAction, lK] using h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem lK_energy_eq_of_geodesic
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (alpha : ℝ → M) {b : ℝ} (hb : 0 ≤ b)
    (hgeo : IsLRegularizedGeodesicOn S D T alpha (Ioo 0 b))
    (hcont : ContinuousOn (lRegularizedLagrangian S T alpha) (Icc 0 b))
    (hHam : IntervalIntegrable (lHamSq S T alpha) MeasureTheory.volume 0 b) :
    lK S T alpha b =
      (lRegularizedAction S T alpha 0 b - b * lRegularizedLagrangian S T alpha b) / 2 := by
  have h := integral_lHamSq_eq_boundary_of_geodesic S hS T alpha hb hgeo hcont hHam
  simp only [zero_mul, sub_zero] at h
  dsimp only [lK]
  linarith only [h]

theorem lRegularizedLagrangian_mul_le_three_mul_action_of_ancient
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hcomplete : ∀ t ∈ D.regular,
      RiemannianMetricComplete (I := I) (S.metric t))
    (hcurv : ∀ a b : ℝ, Icc a b ⊆ D.regular →
      ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : M,
        normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (T : ℝ) (alpha : ℝ → M) {b : ℝ} (hb : 0 ≤ b)
    (hregular : ∀ s ∈ Ioo 0 b, Iic (T - s ^ 2) ⊆ D.regular)
    (hgeo : IsLRegularizedGeodesicOn S D T alpha (Ioo 0 b))
    (hcont : ContinuousOn (lRegularizedLagrangian S T alpha) (Icc 0 b)) :
    b * lRegularizedLagrangian S T alpha b ≤ 3 * lRegularizedAction S T alpha 0 b := by
  let G : ℝ → ℝ := fun s => s * lRegularizedLagrangian S T alpha s -
    3 * lRegularizedAction S T alpha 0 s
  have hLag : IntervalIntegrable (lRegularizedLagrangian S T alpha) MeasureTheory.volume 0 b :=
    hcont.intervalIntegrable_of_Icc hb
  have hactionCont : ContinuousOn (fun s => lRegularizedAction S T alpha 0 s) (Icc 0 b) := by
    simpa only [lRegularizedAction, uIcc_of_le hb] using
      intervalIntegral.continuousOn_primitive_interval' hLag (a := 0) left_mem_uIcc
  have hGcont : ContinuousOn G (Icc 0 b) :=
    (continuousOn_id.mul hcont).sub (continuousOn_const.mul hactionCont)
  have hcurve : IsLRegularizedCurveOn S D T alpha (Ioo 0 b) (alpha 0)
      ((1 / 2 : ℝ) • DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha 0) := by
    refine ⟨rfl, ?_, hgeo⟩
    rw [two_smul, ← add_smul]
    norm_num
  have hderiv (s : ℝ) (hs : s ∈ Ioo 0 b) :
      HasDerivAt G (-2 * lRegularizedLagrangian S T alpha s - 4 * lHamSq S T alpha s) s := by
    have hscc : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.le⟩
    let _ : Fact (s ∈ Icc 0 b) := ⟨hscc⟩
    have hhead : IntervalIntegrable (lRegularizedLagrangian S T alpha) MeasureTheory.volume 0 s :=
      hLag.mono_set (by rw [uIcc_of_le hs.1.le, uIcc_of_le hb]; exact Icc_subset_Icc le_rfl hs.2.le)
    have hFTC : HasDerivWithinAt
        (fun r => ∫ q in (0 : ℝ)..r, lRegularizedLagrangian S T alpha q)
        (lRegularizedLagrangian S T alpha s) (Icc 0 b) s :=
      intervalIntegral.integral_hasDerivWithinAt_right hhead
      (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hcont s hscc)
    have ha : HasDerivAt (fun r => lRegularizedAction S T alpha 0 r)
        (lRegularizedLagrangian S T alpha s) s :=
      hFTC.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have h := (lLagMul_deriv S hS T hcurve hs).sub (ha.const_mul 3)
    apply h.congr_deriv
    ring
  have hnonpos (s : ℝ) (hs : s ∈ Ioo 0 b) :
      -2 * lRegularizedLagrangian S T alpha s - 4 * lHamSq S T alpha s ≤ 0 := by
    have hHam := lHamSq_ge_neg_sq_mul_scalar_of_ancient S hS hcomplete hcurv hR T
      alpha (ne_of_gt hs.1) (hregular s hs)
    have hspeed := metric_inner_self_nonneg (S.metric (T - s ^ 2)) (alpha s)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)
    dsimp only [lRegularizedLagrangian]
    linarith
  have hanti : AntitoneOn G (Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hGcont
    · intro s hs
      have hs' : s ∈ Ioo 0 b := by simpa only [interior_Icc] using hs
      exact (hderiv s hs').differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Ioo 0 b := by simpa only [interior_Icc] using hs
      rw [(hderiv s hs').deriv]
      exact hnonpos s hs'
  have h := hanti ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
  dsimp only [G] at h
  have hzero : lRegularizedAction S T alpha 0 0 = 0 := intervalIntegral.integral_same
  rw [hzero, zero_mul, mul_zero, sub_zero] at h
  linarith

end DifferentialGeometry.RicciFlow.Perelman

end

end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Set MeasureTheory Filter Function
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance ancientEndpointTopology : TopologicalSpace F.M := F.topology
local instance ancientEndpointCharted : ChartedSpace H F.M := F.charted
local instance ancientEndpointSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientEndpointC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance ancientEndpointT2 : T2Space F.M := F.t2
local instance ancientEndpointSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem lRegularizedLagrangian_mul_le_three_mul_action_of_ancientKappa
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    {b : ℝ} (hb : 0 ≤ b)
    (hgeo : IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioo 0 b)) :
    b * lRegularizedLagrangian F.S 0 alpha b ≤ 3 * lRegularizedAction F.S 0 alpha 0 b := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    obtain ⟨t, ht, x, hx⟩ := hF.notFlat
    exact finrank_ne_zero_of_normSq0S_ne_zero (F.S.metric t) x (by norm_num : 0 < 4)
      (F.S.rm04 t x) hx⟩
  have hcomplete : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular,
      RiemannianMetricComplete (I := I) (F.S.metric t) :=
    fun t ht => ⟨hF.complete t (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset ht)⟩
  have hR : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular, ∀ x : F.M,
      metricAlgebraicCurvatureTensorAt (I := I) (F.S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    intro t ht x
    apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
    intro n c v w
    have h := hF.nonnegativeCurvatureOperator t (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset ht) x n c v w
    simpa only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
      tensor04StandardAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using h
  have hregular : ∀ s ∈ Ioo 0 b, Iic ((0 : ℝ) - s ^ 2) ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := by
    intro s hs t ht
    rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular]
    exact lt_of_le_of_lt (mem_Iic.mp ht) (by nlinarith [sq_pos_of_pos hs.1])
  have hLag := lRegularizedLagrangian_continuousOn_carrier F.S F.isSolution alpha halpha
  have hcont : ContinuousOn (lRegularizedLagrangian F.S 0 alpha) (Icc 0 b) := by
    apply hLag.comp (continuous_const.prodMk continuous_id).continuousOn
    intro r hr
    change (0 : ℝ) - r ^ 2 ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, zero_sub] using neg_nonpos.mpr (sq_nonneg r)
  exact lRegularizedLagrangian_mul_le_three_mul_action_of_ancient F.S F.isSolution hcomplete
    (ancientKappa_regularSlabBound_finrank F hF) hR 0 alpha hb hregular hgeo hcont

theorem scalar_le_three_mul_redLength_div_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {tau : ℝ} (htau : 0 < tau) :
    F.S.scalar (-tau) q ≤ 3 * redLength F.S 0 p q tau / tau := by
  obtain ⟨alpha, halpha, _hstart, hend, hgeo, hcost⟩ :=
    exists_lRegularized_minimizer_of_ancient F hF p q htau
  rw [← hend]
  have hsqrt : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  have henergy := lRegularizedLagrangian_mul_le_three_mul_action_of_ancientKappa F hF alpha
    halpha hsqrt.le (fun s hs => hgeo s ⟨hs.1, hs.2.le⟩)
  have hspeed := metric_inner_self_nonneg (F.S.metric (-tau)) (alpha (Real.sqrt tau))
    (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (Real.sqrt tau))
  rw [hcost] at henergy
  dsimp only [lRegularizedLagrangian] at henergy
  rw [Real.sq_sqrt htau.le, zero_sub] at henergy
  have hbound : 2 * Real.sqrt tau * tau * F.S.scalar (-tau) (alpha (Real.sqrt tau)) ≤
      3 * lCost F.S 0 p (alpha (Real.sqrt tau)) tau := by
    nlinarith [mul_nonneg hsqrt.le hspeed]
  unfold redLength
  apply (le_div_iff₀ htau).mpr
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (mul_pos (by norm_num) hsqrt)).mpr
  nlinarith

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood Set MeasureTheory
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance tailScalarTopology : TopologicalSpace F.M := F.topology
local instance tailScalarCharted : ChartedSpace H F.M := F.charted
local instance tailScalarSmooth : IsManifold I ∞ F.M := F.smooth
local instance tailScalarT2 : T2Space F.M := F.t2
private local instance tailScalarSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem scalar_le_three_mul_action_div_cube_on_tail_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    {c s b : ℝ} (hc : 0 < c) (hcs : c ≤ s) (hsb : s ≤ b)
    (hgeo : IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioo 0 b)) :
    F.S.scalar (-(s ^ 2)) (alpha s) ≤
      3 * lRegularizedAction F.S 0 alpha 0 b / (2 * c ^ 3) := by
  have hs : 0 < s := hc.trans_le hcs
  have henergy := lRegularizedLagrangian_mul_le_three_mul_action_of_ancientKappa
    F hF alpha halpha hs.le (fun r hr => hgeo r ⟨hr.1, hr.2.trans_le hsb⟩)
  have hscalar (r : ℝ) : 0 ≤ F.S.scalar (0 - r ^ 2) (alpha r) := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    exact (hC (0 - r ^ 2) (by
      simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, zero_sub] using
        neg_nonpos.mpr (sq_nonneg r)) (alpha r)).1
  have hlag (r : ℝ) : 0 ≤ lRegularizedLagrangian F.S 0 alpha r := by
    change 0 ≤ (1 / 2 : ℝ) * lRegularizedSpeedSq F.S 0 alpha r +
      2 * r ^ 2 * F.S.scalar (0 - r ^ 2) (alpha r)
    exact add_nonneg (mul_nonneg (by norm_num) (lRegularizedSpeedSq_nonneg F.S 0 alpha r))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r)) (hscalar r))
  have hcont : ContinuousOn (lRegularizedLagrangian F.S 0 alpha) (Icc 0 b) := by
    apply (lRegularizedLagrangian_continuousOn_carrier F.S F.isSolution alpha halpha).comp
      (continuous_const.prodMk continuous_id).continuousOn
    intro r _
    change (0 : ℝ) - r ^ 2 ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, zero_sub] using
      neg_nonpos.mpr (sq_nonneg r)
  have hint : IntervalIntegrable (lRegularizedLagrangian F.S 0 alpha) volume 0 b :=
    hcont.intervalIntegrable_of_Icc (hs.le.trans hsb)
  have haction : lRegularizedAction F.S 0 alpha 0 s ≤
      lRegularizedAction F.S 0 alpha 0 b :=
    intervalIntegral.integral_mono_interval le_rfl hs.le hsb
      (Filter.Eventually.of_forall hlag) hint
  change s * ((1 / 2 : ℝ) * lRegularizedSpeedSq F.S 0 alpha s +
      2 * s ^ 2 * F.S.scalar (0 - s ^ 2) (alpha s)) ≤
    3 * lRegularizedAction F.S 0 alpha 0 s at henergy
  have hspeed := lRegularizedSpeedSq_nonneg F.S 0 alpha s
  have hpotential : F.S.scalar (0 - s ^ 2) (alpha s) * (2 * s ^ 3) ≤
      3 * lRegularizedAction F.S 0 alpha 0 s := by
    nlinarith [mul_nonneg hs.le hspeed]
  have hcube : c ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hc.le hcs 3
  rw [← zero_sub (s ^ 2)]
  apply (le_div_iff₀ (by positivity : 0 < 2 * c ^ 3)).mpr
  calc
    F.S.scalar (0 - s ^ 2) (alpha s) * (2 * c ^ 3) ≤
        F.S.scalar (0 - s ^ 2) (alpha s) * (2 * s ^ 3) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcube (by norm_num)) (hscalar s)
    _ ≤ 3 * lRegularizedAction F.S 0 alpha 0 s := hpotential
    _ ≤ 3 * lRegularizedAction F.S 0 alpha 0 b :=
      mul_le_mul_of_nonneg_left haction (by norm_num)

theorem scalar_le_twenty_four_mul_redLength_div_on_half_tail_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (p : F.M) {tau s : ℝ} (htau : 0 < tau)
    (hs : s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau))
    (hgeo : IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioo 0 (Real.sqrt tau)))
    (hcost : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lCost F.S 0 p (alpha (Real.sqrt tau)) tau) :
    F.S.scalar (-(s ^ 2)) (alpha s) ≤
      24 * redLength F.S 0 p (alpha (Real.sqrt tau)) tau / tau := by
  have hb : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  have h := scalar_le_three_mul_action_div_cube_on_tail_of_ancient F hF alpha halpha
    (half_pos hb) hs.1 hs.2 hgeo
  rw [hcost] at h
  convert h using 1
  unfold redLength
  have hden : 2 * (Real.sqrt tau / 2) ^ 3 = Real.sqrt tau * tau / 4 := by
    calc
      2 * (Real.sqrt tau / 2) ^ 3 = Real.sqrt tau * (Real.sqrt tau) ^ 2 / 4 := by ring
      _ = Real.sqrt tau * tau / 4 := by rw [Real.sq_sqrt htau.le]
  rw [hden]
  field_simp
  ring

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
