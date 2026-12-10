module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarBoundAdditiveDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientMetricMonotonicity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.MetricUpperBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalEnergy
public import DifferentialGeometry.Geometry.Metric.Comparison.GeometricCurveEnergy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientTerminalBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.SquareClock
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.DynamicProgramming
public import DifferentialGeometry.Analysis.Asymptotics.MultiplicativeComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.BaseTimeComparison
public import DifferentialGeometry.Analysis.Real.NormalizedCostComparison
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Basic.Real.Star
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Data.Nat.Basic
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Preprocessing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.Defs

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section

open Set CanonicalNeighborhood
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance instTopologicalSpaceAncientAdditiveDistance : TopologicalSpace F.M := F.topology
local instance instChartedSpaceAncientAdditiveDistance : ChartedSpace H F.M := F.charted
local instance instIsManifoldAncientAdditiveDistance : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

private theorem exists_ancientKappa_riemannianEDist_sub_le
    (hdim : 2 ≤ Module.finrank ℝ E) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ x y : F.M,
      0 ≤ (riemannianEDistOf (F.S.metric s) x y).toReal -
        (riemannianEDistOf (F.S.metric t) x y).toReal ∧
      (riemannianEDistOf (F.S.metric s) x y).toReal -
        (riemannianEDistOf (F.S.metric t) x y).toReal ≤ C * (t - s) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨R, hR⟩ := hF.globalScalarBound
  have hRnonneg : 0 ≤ R :=
    (hR 0 (by simp only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, le_refl]) F.basepoint).1.trans
      (hR 0 (by simp only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, le_refl]) F.basepoint).2
  refine ⟨(10 / 3 : ℝ) * Real.sqrt (((Module.finrank ℝ E : ℝ) - 1) * R),
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
  intro s t hst ht x y
  apply ricciFlow_additive_distance_bound_of_scalar_upper F.S F.isSolution hdim hF.connected
    hst hRnonneg (fun r hr => hr.2.trans ht) (fun r hr => hr.2.trans_le ht)
    (fun r hr => ⟨hF.complete r (hr.2.trans ht)⟩)
  · intro r hr z
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (F.S.metric r) z).mpr
    intro n c v w
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hF.nonnegativeCurvatureOperator r (hr.2.trans ht) z n c v w
  · intro r hr z
    exact (hR r (hr.2.trans ht) z).2

end

section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff

open CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance costUpperTopology : TopologicalSpace F.M := F.topology
local instance costUpperCharted : ChartedSpace H F.M := F.charted
local instance costUpperSmooth : IsManifold I ∞ F.M := F.smooth
private local instance costUpperT2 : T2Space F.M := F.t2
private local instance costUpperTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle
private local instance costUpperSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem ancient_lCost_le_earlier_distance_sq_div_add
    {kappa R : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hR : PointedFlowScalarBounded F R)
    {T r : ℝ} (hT : T ≤ 0) (hr : 0 < r) (p q : F.M) :
    lCost F.S T p q (r ^ 2) ≤
      (riemannianEDistOf (I := I) (F.S.metric (T - r ^ 2)) p q).toReal ^ 2 /
        (2 * r) + 2 * R * r ^ 3 := by
  let : ConnectedSpace F.M := hF.connected
  have htime (u : ℝ) : T - u ^ 2 ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
    change T - u ^ 2 ≤ 0
    nlinarith [sq_nonneg u]
  have hcomplete : RiemannianMetricComplete (I := I) (F.S.metric (T - r ^ 2)) :=
    ⟨hF.complete (T - r ^ 2) (htime r)⟩
  apply lCost_le_riemannianEDistOf_sq_div_add_of_metric_le F.S F.isSolution
    (F.S.metric (T - r ^ 2)) hcomplete hr (fun u _ => htime u)
  · intro u hu z v
    have hu2 : u ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hu.1 hr.le).mpr hu.2
    exact hF.metric_inner_le (by linarith) (htime u) z v
  · intro u hu z
    exact hR (T - u) (by change T - u ≤ 0; linarith [hu.1]) z

private theorem exists_ancient_lCost_upper_bound
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) :
    ∃ R : ℝ, 0 ≤ R ∧ PointedFlowScalarBounded F R ∧
      ∀ T ≤ 0, ∀ r > 0, ∀ p q : F.M,
      lCost F.S T p q (r ^ 2) ≤
        (riemannianEDistOf (I := I) (F.S.metric (T - r ^ 2)) p q).toReal ^ 2 /
          (2 * r) + 2 * R * r ^ 3 := by
  obtain ⟨R, hR⟩ := hF.globalScalarBound
  have hRnonneg : 0 ≤ R := (hR 0 (by change (0 : ℝ) ≤ 0; rfl) F.basepoint).1.trans
    (hR 0 (by change (0 : ℝ) ≤ 0; rfl) F.basepoint).2
  exact ⟨R, hRnonneg, hR, fun T hT r hr p q =>
    ancient_lCost_le_earlier_distance_sq_div_add F hF hR hT hr p q⟩

private theorem ancient_lCost_shifted_le_distance_sq_div_add
    {kappa R : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hR : PointedFlowScalarBounded F R)
    {d s : ℝ} (hd : 0 < d) (hs : Real.sqrt d < s) (p q : F.M) :
    let r := Real.sqrt (s ^ 2 - d)
    lCost F.S (-d) p q (r ^ 2) ≤
      (riemannianEDistOf (I := I) (F.S.metric (-(s ^ 2))) p q).toReal ^ 2 /
        (2 * r) + 2 * R * r ^ 3 := by
  let r := Real.sqrt (s ^ 2 - d)
  have hspos : 0 < s := (Real.sqrt_nonneg d).trans_lt hs
  have hpos : 0 < s ^ 2 - d := by
    have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg d) hspos.le).mpr hs
    rw [Real.sq_sqrt hd.le] at hsq
    exact sub_pos.mpr hsq
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = s ^ 2 - d := Real.sq_sqrt hpos.le
  have htime : -d - r ^ 2 = -(s ^ 2) := by rw [hr2]; ring
  have h := ancient_lCost_le_earlier_distance_sq_div_add F hF hR
    (neg_nonpos.mpr hd.le) hr p q
  rw [htime] at h
  exact h

end

section

open Set MeasureTheory CanonicalNeighborhood
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
open scoped _root_.Manifold ContDiff

private theorem distance_prefix_bound
    {d s r D D0 C R : ℝ} (hd : 0 ≤ d) (hs : 0 < s) (hr : 0 < r)
    (hrsq : r ^ 2 = s ^ 2 - d) (hds : 4 * d ≤ s ^ 2)
    (hD : 0 ≤ D) (hD0 : 0 ≤ D0) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hcompare : D ≤ D0 + C * s ^ 2) :
    D ^ 2 / (2 * r) + 2 * R * r ^ 3 ≤
      2 * (D0 ^ 2 / s) + 2 * (C ^ 2 + R) * s ^ 3 := by
  have hsr : s ≤ 2 * r := by nlinarith
  have hrs : r ≤ s := by nlinarith
  have hnum : D ^ 2 ≤ 2 * D0 ^ 2 + 2 * C ^ 2 * s ^ 4 := by
    have hsquare := (sq_le_sq₀ hD
      (add_nonneg hD0 (mul_nonneg hC (sq_nonneg s)))).mpr hcompare
    nlinarith [sq_nonneg (D0 - C * s ^ 2)]
  have hnum0 : 0 ≤ 2 * D0 ^ 2 + 2 * C ^ 2 * s ^ 4 := by positivity
  have hquot : D ^ 2 / (2 * r) ≤ 2 * (D0 ^ 2 / s) + 2 * C ^ 2 * s ^ 3 := by
    calc
      D ^ 2 / (2 * r) ≤ (2 * D0 ^ 2 + 2 * C ^ 2 * s ^ 4) / (2 * r) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (2 * D0 ^ 2 + 2 * C ^ 2 * s ^ 4) / s :=
        div_le_div_of_nonneg_left hnum0 hs hsr
      _ = _ := by field_simp [hs.ne']
  have hcube : r ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hr.le hrs 3
  have hscalar := mul_le_mul_of_nonneg_left hcube
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR)
  nlinarith [hquot, hscalar]

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance ancientDyadicTopology : TopologicalSpace F.M := F.topology
local instance ancientDyadicCharted : ChartedSpace H F.M := F.charted
local instance ancientDyadicSmooth : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

private theorem lCost_le_mul_action_add_of_distance_bound
    {kappa C R : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hC : 0 ≤ C) (hR : PointedFlowScalarBounded F R)
    (hdistance : ∀ s : ℝ, 0 ≤ s → ∀ x y : F.M,
      (riemannianEDistOf (F.S.metric (-(s ^ 2))) x y).toReal ≤
        (riemannianEDistOf (F.S.metric 0) x y).toReal + C * s ^ 2)
    {d L c : ℝ} (hd : 0 < d) (hL : 0 < L) (hdL : 4 * d ≤ L ^ 2)
    (n : ℕ) (hc : L * (4 : ℝ) ^ n < c)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha) :
    lCost F.S (-d) (alpha 0) (alpha c) (c ^ 2 - d) ≤
      (1 + 16 / (n + 1 : ℝ)) * lRegularizedAction F.S 0 alpha 0 c +
        2 * (C ^ 2 + R) * (L * (4 : ℝ) ^ n) ^ 3 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : ConnectedSpace F.M := hF.connected
  let _ : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace I F.M
  let _ : PseudoMetricSpace F.M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  have hR0 : 0 ≤ R :=
    (hR 0 (by simp only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, le_refl]) (alpha 0)).1.trans
      (hR 0 (by simp only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, le_refl]) (alpha 0)).2
  have hpow (j : ℕ) : 1 ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hcnonneg : 0 < c := (mul_pos hL (pow_pos (by norm_num) n)).trans hc
  have hsmall_exists :
      ∃ j ≤ n,
        (riemannianEDistOf (F.S.metric 0) (alpha 0)
          (alpha (L * (4 : ℝ) ^ j))).toReal ^ 2 / (L * (4 : ℝ) ^ j) ≤
          8 * lRegularizedAction F.S 0 alpha 0 c / (n + 1 : ℝ) := by
    obtain ⟨j, hj, hsmall⟩ := exists_riemannianEDistOf_sq_div_le_curveEnergy
      (F.S.metric 0) alpha halpha hL n
    have hlast : 0 ≤ L * (4 : ℝ) ^ n := mul_nonneg hL.le (pow_nonneg (by norm_num) n)
    have henergy : curveEnergy (F.S.metric 0) alpha 0 (L * (4 : ℝ) ^ n) ≤
        2 * lRegularizedAction F.S 0 alpha 0 c := by
      have hInt := integrableOn_inner_mfderiv_self_of_contMDiffOn
        (F.S.metric 0) (a := 0) (b := c) halpha.contMDiffOn
      exact (curveEnergy_mono (F.S.metric 0) le_rfl hlast hc.le hInt).trans
        (curveEnergy_terminal_le_two_mul_action_of_ancient F hF alpha halpha
          (hlast.trans hc.le))
    refine ⟨j, hj, hsmall.trans ?_⟩
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left henergy (by norm_num : (0 : ℝ) ≤ 4))
      (by positivity : 0 ≤ (n + 1 : ℝ))
    convert h using 1
    ring
  obtain ⟨j, hj, hsmall⟩ := hsmall_exists
  let s : ℝ := L * (4 : ℝ) ^ j
  let r : ℝ := Real.sqrt (s ^ 2 - d)
  let b : ℝ := Real.sqrt (c ^ 2 - d)
  let tail : ℝ → F.M := fun t => alpha (Real.sqrt (t ^ 2 + d))
  have hLs : L ≤ s := by
    simpa only [mul_one, s] using mul_le_mul_of_nonneg_left (hpow j) hL.le
  have hs : 0 < s := hL.trans_le hLs
  have hsmax : s ≤ L * (4 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) hL.le
  have hsc : s < c := hsmax.trans_lt hc
  have hds : 4 * d ≤ s ^ 2 := hdL.trans ((sq_le_sq₀ hL.le hs.le).mpr hLs)
  have hrad : 0 < s ^ 2 - d := by linarith only [hd, hds]
  have hr : 0 < r := Real.sqrt_pos.mpr hrad
  have hrsq : r ^ 2 = s ^ 2 - d := Real.sq_sqrt hrad.le
  have hbrad : 0 < c ^ 2 - d :=
    hrad.trans_le (sub_le_sub_right ((sq_le_sq₀ hs.le hcnonneg.le).mpr hsc.le) d)
  have hb : 0 < b := Real.sqrt_pos.mpr hbrad
  have hbsq : b ^ 2 = c ^ 2 - d := Real.sq_sqrt hbrad.le
  have hrb : r < b := by
    apply Real.sqrt_lt_sqrt hrad.le
    exact sub_lt_sub_right ((sq_lt_sq₀ hs.le hcnonneg.le).mpr hsc) d
  have hclock : ContDiff ℝ 1 (fun t : ℝ => Real.sqrt (t ^ 2 + d)) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt (fun t => by positivity)
  have htail : ContMDiff 𝓘(ℝ, ℝ) I 1 tail := halpha.comp hclock.contMDiff
  have hstartr : tail r = alpha s := by
    dsimp only [tail]
    rw [hrsq, sub_add_cancel, Real.sqrt_sq hs.le]
  have hendb : tail b = alpha c := by
    dsimp only [tail]
    rw [hbsq, sub_add_cancel, Real.sqrt_sq hcnonneg.le]
  obtain ⟨K, hK⟩ := ancientKappa_rmNormSqBounded_finrank F hF
  have hjoin := lCost_le_add_lRegularizedAction_of_curvature_bound_on_carrier
    F.S F.isSolution K (-d) hr hrb
    (fun t ht => ht.2.trans (neg_nonpos.mpr hd.le))
    (fun t ht x => hK t (ht.2.trans (neg_nonpos.mpr hd.le)) x)
    (alpha 0) tail htail
  rw [hstartr, hendb, hbsq] at hjoin
  have hprefix := ancient_lCost_le_earlier_distance_sq_div_add F hF hR
    (T := -d) (neg_nonpos.mpr hd.le) hr (alpha 0) (alpha s)
  have htime : -d - r ^ 2 = -(s ^ 2) := by rw [hrsq]; ring
  rw [htime] at hprefix
  have hdist := hdistance s hs.le (alpha 0) (alpha s)
  have hnumeric := distance_prefix_bound hd.le hs hr hrsq hds
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hC hR0 hdist
  have hprefix' : lCost F.S (-d) (alpha 0) (alpha s) (r ^ 2) ≤
      2 * ((riemannianEDistOf (F.S.metric 0) (alpha 0) (alpha s)).toReal ^ 2 / s) +
        2 * (C ^ 2 + R) * s ^ 3 := hprefix.trans hnumeric
  have htailBound := lRegularizedAction_sqrt_add_sq_le F.S F.isSolution hd hr hrb.le
    (by
      intro t _
      change -d - t ^ 2 ≤ 0
      exact sub_nonpos.mpr ((neg_nonpos.mpr hd.le).trans (sq_nonneg t)))
    (fun t _ x =>
      (hR _ (sub_nonpos.mpr ((neg_nonpos.mpr hd.le).trans (sq_nonneg t))) x).1)
    alpha halpha
  have hrsqrt : Real.sqrt (r ^ 2 + d) = s := by rw [hrsq, sub_add_cancel, Real.sqrt_sq hs.le]
  have hbsqrt : Real.sqrt (b ^ 2 + d) = c := by rw [hbsq, sub_add_cancel, Real.sqrt_sq hcnonneg.le]
  rw [hrsqrt, hbsqrt] at htailBound
  have hcont : ContinuousOn (lRegularizedLagrangian F.S 0 alpha) (Icc 0 c) := by
    apply (lRegularizedLagrangian_continuousOn_carrier F.S F.isSolution alpha halpha).comp
      (continuous_const.prodMk continuous_id).continuousOn
    intro t _
    exact sub_nonpos.mpr (sq_nonneg t)
  have htailLe : lRegularizedAction F.S 0 alpha s c ≤ lRegularizedAction F.S 0 alpha 0 c := by
    apply intervalIntegral.integral_mono_interval hs.le hsc.le le_rfl
    · apply Filter.Eventually.of_forall
      intro t
      unfold lRegularizedLagrangian
      exact add_nonneg (mul_nonneg (by norm_num) (metric_inner_self_nonneg _ _ _))
        (mul_nonneg (by positivity) (hR _ (sub_nonpos.mpr (sq_nonneg t)) (alpha t)).1)
    · exact hcont.intervalIntegrable_of_Icc hcnonneg.le
  have hscaled := mul_le_mul_of_nonneg_left hsmall (by norm_num : (0 : ℝ) ≤ 2)
  have hcube := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsmax 3)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg (sq_nonneg C) hR0))
  have hpreFinal : lCost F.S (-d) (alpha 0) (alpha s) (r ^ 2) ≤
      16 * lRegularizedAction F.S 0 alpha 0 c / (n + 1 : ℝ) +
        2 * (C ^ 2 + R) * (L * (4 : ℝ) ^ n) ^ 3 := by
    apply hprefix'.trans
    change 2 * ((riemannianEDistOf (F.S.metric 0) (alpha 0) (alpha s)).toReal ^ 2 / s) ≤
      2 * (8 * lRegularizedAction F.S 0 alpha 0 c / (n + 1 : ℝ)) at hscaled
    exact (add_le_add hscaled hcube).trans_eq (by ring)
  exact hjoin.trans ((add_le_add hpreFinal (htailBound.trans htailLe)).trans_eq (by ring))

private theorem exists_ancientKappa_lCost_shift_le_mul_terminal_add
    (hdim : 2 ≤ Module.finrank ℝ E) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d L tau : ℝ, ∀ n : ℕ,
      0 < d → 0 < L → 4 * d ≤ L ^ 2 → (L * (4 : ℝ) ^ n) ^ 2 < tau →
      ∀ p q : F.M,
      lCost F.S (-d) p q (tau - d) ≤
        (1 + 16 / (n + 1 : ℝ)) * lCost F.S 0 p q tau +
          B * (L * (4 : ℝ) ^ n) ^ 3 := by
  let _ : ConnectedSpace F.M := hF.connected
  obtain ⟨C, hC, hdist⟩ := exists_ancientKappa_riemannianEDist_sub_le F hdim hF
  obtain ⟨R, hR⟩ := hF.globalScalarBound
  have hR0 : 0 ≤ R :=
    (hR 0 (by simp only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, le_refl]) F.basepoint).1.trans
      (hR 0 (by simp only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, le_refl]) F.basepoint).2
  refine ⟨2 * (C ^ 2 + R), by positivity, ?_⟩
  intro d L tau n hd hL hdL htau p q
  have htaupos : 0 < tau := lt_of_le_of_lt (sq_nonneg _) htau
  have hc : L * (4 : ℝ) ^ n < Real.sqrt tau := Real.lt_sqrt_of_sq_lt htau
  have hfactor : 0 < 1 + 16 / (n + 1 : ℝ) := by positivity
  by_contra! hnot
  have hthreshold : lCost F.S 0 p q tau <
      (lCost F.S (-d) p q (tau - d) -
        (2 * (C ^ 2 + R)) * (L * (4 : ℝ) ^ n) ^ 3) /
          (1 + 16 / (n + 1 : ℝ)) := by
    apply (lt_div_iff₀ hfactor).mpr
    nlinarith
  obtain ⟨alpha, halpha, hstart, hend, hsmall⟩ :=
    exists_lRegularizedAction_lt_of_lCost_lt_of_preconnected F.S 0 p q tau htaupos _ hthreshold
  have hcompare := lCost_le_mul_action_add_of_distance_bound F hF hC hR
    (fun s _ x y => by
      have h := (hdist (-(s ^ 2)) 0 (neg_nonpos.mpr (sq_nonneg s)) le_rfl x y).2
      simpa only [zero_sub, neg_neg, sub_le_iff_le_add, add_comm] using h)
    hd hL hdL n hc alpha halpha
  rw [hstart, hend, Real.sq_sqrt htaupos.le] at hcompare
  have hstrict := (lt_div_iff₀ hfactor).mp hsmall
  nlinarith [hcompare, hstrict]

end

section

open Filter Set CanonicalNeighborhood
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance instTopologicalSpaceAncientReducedCostAsymptotics : TopologicalSpace F.M := F.topology
local instance instChartedSpaceAncientReducedCostAsymptotics : ChartedSpace H F.M := F.charted
local instance instIsManifoldAncientReducedCostAsymptotics : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

omit [I.Boundaryless] in
private theorem lCost_nonneg_of_ancient_time
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {T tau : ℝ} (hT : T ≤ 0) (htau : 0 ≤ tau) (p q : F.M) :
    0 ≤ lCost F.S T p q tau := by
  obtain ⟨R, hR⟩ := hF.globalScalarBound
  exact lCost_nonneg_of_scalar_nonneg F.S T htau
    (fun s hs x => (hR (T - s) ((sub_le_self T hs.1).trans hT) x).1) p q

private theorem exists_ancientKappa_lCost_baseTime_mul_add_bounds
    (hdim : 2 ≤ Module.finrank ℝ E) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) {d delta : ℝ}
    (hd : 0 < d) (hdelta : 0 < delta) :
    ∃ C T : ℝ, 0 ≤ C ∧ d < T ∧ ∀ tau > T, ∀ p q : F.M,
      lCost F.S (-d) p q (tau - d) ≤ (1 + delta) * lCost F.S 0 p q tau + C ∧
      lCost F.S 0 p q tau ≤ (1 + delta) * lCost F.S (-d) p q (tau - d) + C := by
  obtain ⟨R, hR, hforward⟩ := LGeometry.Cost.exists_ancientKappa_lCost_terminal_le_sqrt_mul_add F hF
  obtain ⟨B, hB, hreverse⟩ := exists_ancientKappa_lCost_shift_le_mul_terminal_add F hdim hF
  obtain ⟨n, hn⟩ := exists_nat_gt (16 / delta)
  have hfrac : 16 / (n + 1 : ℝ) ≤ delta := by
    apply (div_le_iff₀ (by positivity : 0 < (n + 1 : ℝ))).mpr
    have h := (div_lt_iff₀ hdelta).mp hn
    calc
      16 ≤ (n : ℝ) * delta := h.le
      _ ≤ (n + 1 : ℝ) * delta :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hdelta.le
      _ = delta * (n + 1 : ℝ) := mul_comm _ _
  let a : ℝ := Real.sqrt (d / delta) + 1
  let L : ℝ := 2 * Real.sqrt d + 1
  have ha : 0 < a := by dsimp only [a]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hdL : 4 * d ≤ L ^ 2 := by
    dsimp only [L]
    calc
      4 * d = (2 * Real.sqrt d) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hd.le]
        norm_num
      _ ≤ (2 * Real.sqrt d + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) 2
  have hda : d ≤ delta * a ^ 2 := by
    have hs := Real.sq_sqrt (div_nonneg hd.le hdelta.le)
    have hdiv : delta * (d / delta) = d := mul_div_cancel₀ d hdelta.ne'
    have hlarge : d / delta ≤ a ^ 2 := by
      dsimp only [a]
      calc
        d / delta = (Real.sqrt (d / delta)) ^ 2 := hs.symm
        _ ≤ (Real.sqrt (d / delta) + 1) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2
    exact hdiv ▸ mul_le_mul_of_nonneg_left hlarge hdelta.le
  have hfactor : Real.sqrt (a ^ 2 + d) / a ≤ 1 + delta := by
    apply (div_le_iff₀ ha).mpr
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by positivity) ha.le, ?_⟩
    have hdeltaOne : (1 : ℝ) ≤ 1 + delta := le_add_of_nonneg_right hdelta.le
    have hdeltaFactor : 1 + delta ≤ (1 + delta) ^ 2 := by
      calc
        1 + delta = (1 + delta) * 1 := (mul_one _).symm
        _ ≤ (1 + delta) * (1 + delta) :=
          mul_le_mul_of_nonneg_left hdeltaOne (zero_le_one.trans hdeltaOne)
        _ = (1 + delta) ^ 2 := (pow_two _).symm
    calc
      a ^ 2 + d ≤ a ^ 2 + delta * a ^ 2 := add_le_add le_rfl hda
      _ = (1 + delta) * a ^ 2 := by rw [add_mul, one_mul]
      _ ≤ (1 + delta) ^ 2 * a ^ 2 :=
        mul_le_mul_of_nonneg_right hdeltaFactor (sq_nonneg a)
      _ = ((1 + delta) * a) ^ 2 := (mul_pow _ _ 2).symm
  let C1 : ℝ := 2 * R * (Real.sqrt (a ^ 2 + d)) ^ 3
  let C2 : ℝ := B * (L * (4 : ℝ) ^ n) ^ 3
  let T : ℝ := max (a ^ 2 + d) ((L * (4 : ℝ) ^ n) ^ 2) + d + 1
  have hC1 : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hC2 : 0 ≤ C2 := by dsimp only [C2]; positivity
  have hT : d < T := by
    dsimp only [T]
    have hmax := (sq_nonneg (L * (4 : ℝ) ^ n)).trans (le_max_right (a ^ 2 + d) _)
    linarith only [hmax]
  refine ⟨max C1 C2, T, hC1.trans (le_max_left _ _), hT, ?_⟩
  intro tau htau p q
  have hforwardTime : a ^ 2 + d < tau := by
    have hmax := le_max_left (a ^ 2 + d) ((L * (4 : ℝ) ^ n) ^ 2)
    dsimp only [T] at htau
    linarith only [hmax, htau, hd]
  have hreverseTime : (L * (4 : ℝ) ^ n) ^ 2 < tau := by
    have hmax := le_max_right (a ^ 2 + d) ((L * (4 : ℝ) ^ n) ^ 2)
    dsimp only [T] at htau
    linarith only [hmax, htau, hd]
  have hpos : 0 < tau := hd.trans (hT.trans htau)
  have hsigma : 0 < tau - d := sub_pos.mpr (hT.trans htau)
  constructor
  · apply (hreverse d L tau n hd hL hdL hreverseTime p q).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add_right hfrac 1)
        (lCost_nonneg_of_ancient_time F hF le_rfl hpos.le p q))
      (le_max_right C1 C2)
  · apply (hforward d a tau hd.le ha hforwardTime p q).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_right hfactor
        (lCost_nonneg_of_ancient_time F hF (neg_nonpos.mpr hd.le) hsigma.le p q))
      (le_max_left C1 C2)

private theorem tendsto_lCost_baseTime_sub_div_sqrt_of_redLength_le
    (hdim : 2 ≤ Module.finrank ℝ E) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) {d : ℝ} (hd : 0 < d)
    (p : F.M) {tau : ℕ → ℝ} (htau : Tendsto tau atTop atTop) (q : ℕ → F.M)
    {A : ℝ} (hbound : ∀ᶠ i in atTop, redLength F.S 0 p (q i) (tau i) ≤ A) :
    Tendsto (fun i =>
      lCost F.S (-d) p (q i) (tau i - d) / (2 * Real.sqrt (tau i)) -
        redLength F.S 0 p (q i) (tau i)) atTop (𝓝 0) := by
  apply DifferentialGeometry.Analysis.tendsto_sub_zero_of_mul_add_div_sqrt_bounds htau hbound
  · intro delta hdelta
    obtain ⟨C, T, _, _, hcompare⟩ :=
      exists_ancientKappa_lCost_baseTime_mul_add_bounds F hdim hF hd hdelta
    refine ⟨C / 2, ?_⟩
    filter_upwards [htau.eventually_gt_atTop (max T 0)] with i hi
    have ht : T < tau i := lt_of_le_of_lt (le_max_left _ _) hi
    have hpos : 0 < tau i := lt_of_le_of_lt (le_max_right _ _) hi
    have h := div_le_div_of_nonneg_right ((hcompare (tau i) ht p (q i)).1)
      (by positivity : 0 ≤ 2 * Real.sqrt (tau i))
    change lCost F.S (-d) p (q i) (tau i - d) / (2 * Real.sqrt (tau i)) ≤ _
    exact h.trans_eq (by unfold redLength; ring)
  · intro delta hdelta
    obtain ⟨C, T, _, _, hcompare⟩ :=
      exists_ancientKappa_lCost_baseTime_mul_add_bounds F hdim hF hd hdelta
    refine ⟨C / 2, ?_⟩
    filter_upwards [htau.eventually_gt_atTop (max T 0)] with i hi
    have ht : T < tau i := lt_of_le_of_lt (le_max_left _ _) hi
    have hpos : 0 < tau i := lt_of_le_of_lt (le_max_right _ _) hi
    have h := div_le_div_of_nonneg_right ((hcompare (tau i) ht p (q i)).2)
      (by positivity : 0 ≤ 2 * Real.sqrt (tau i))
    change redLength F.S 0 p (q i) (tau i) ≤ _
    exact h.trans_eq (by ring)

end

section

open Set CanonicalNeighborhood
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance instTopologicalSpaceAncientReducedLengthMultiplicativeComparison : TopologicalSpace F.M := F.topology
local instance instChartedSpaceAncientReducedLengthMultiplicativeComparison : ChartedSpace H F.M := F.charted
local instance instIsManifoldAncientReducedLengthMultiplicativeComparison : IsManifold I ∞ F.M := F.smooth
local instance instT2SpaceAncientReducedLengthMultiplicativeComparison : T2Space F.M := F.t2
local instance instSigmaCompactSpaceAncientReducedLengthMultiplicativeComparison : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_ancientKappa_redLength_baseTime_mul_add_bounds
    (hdim : 2 ≤ Module.finrank ℝ E) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) {d delta : ℝ}
    (hd : 0 < d) (hdelta : 0 < delta) :
    ∃ C T : ℝ, 0 ≤ C ∧ d < T ∧ ∀ tau > T, ∀ p q : F.M,
      redLength F.S (-d) p q (tau - d) ≤
          (1 + delta) * redLength F.S 0 p q tau + C / Real.sqrt tau ∧
        redLength F.S 0 p q tau ≤
          (1 + delta) * redLength F.S (-d) p q (tau - d) + C / Real.sqrt tau := by
  let epsilon : ℝ := min (delta / 4) (1 / 4)
  have heps : 0 < epsilon := by dsimp only [epsilon]; positivity
  have hepsQuarter : epsilon ≤ 1 / 4 := min_le_right _ _
  have hfour : 4 * epsilon ≤ delta := by
    have h := min_le_left (delta / 4) (1 / 4 : ℝ)
    dsimp only [epsilon]
    linarith
  obtain ⟨C, T0, hC, hdT0, hcost⟩ :=
    exists_ancientKappa_lCost_baseTime_mul_add_bounds F hdim hF hd heps
  let T : ℝ := max T0 (d + d / epsilon)
  have hdT : d < T := hdT0.trans_le (le_max_left _ _)
  refine ⟨C, T, hC, hdT, ?_⟩
  intro tau htau p q
  have htau0 : T0 < tau := lt_of_le_of_lt (le_max_left _ _) htau
  have htauEps : d + d / epsilon < tau := lt_of_le_of_lt (le_max_right _ _) htau
  have hsigma : 0 < tau - d := sub_pos.mpr (hdT.trans htau)
  have htaupos : 0 < tau := hd.trans (hdT.trans htau)
  have hv : 0 < Real.sqrt (tau - d) := Real.sqrt_pos.mpr hsigma
  have hvu : Real.sqrt (tau - d) ≤ Real.sqrt tau :=
    Real.sqrt_le_sqrt (sub_le_self _ hd.le)
  have hde : d ≤ epsilon * (tau - d) := by
    have h := (div_lt_iff₀ heps).mp (show d / epsilon < tau - d by linarith)
    nlinarith
  have hsqrtRatio : Real.sqrt tau ≤ (1 + epsilon) * Real.sqrt (tau - d) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by positivity) hv.le, ?_⟩
    rw [mul_pow, Real.sq_sqrt hsigma.le]
    nlinarith [mul_nonneg heps.le hsigma.le,
      mul_nonneg (sq_nonneg epsilon) hsigma.le]
  obtain ⟨R, hR⟩ := hF.globalScalarBound
  have hnonneg (T lag : ℝ) (hT : T ≤ 0) (hlag : 0 ≤ lag) :
      0 ≤ lCost F.S T p q lag :=
    lCost_nonneg_of_scalar_nonneg F.S T hlag
      (fun s hs x => (hR _ ((sub_le_self T hs.1).trans hT) x).1) p q
  have hnormalized := DifferentialGeometry.Analysis.normalized_cost_comparison
    (hnonneg (-d) (tau - d) (neg_nonpos.mpr hd.le) hsigma.le)
    (hnonneg 0 tau le_rfl htaupos.le) hC hv hvu hsqrtRatio heps.le hepsQuarter hfour
    (hcost tau htau0 p q).1 (hcost tau htau0 p q).2
  simpa only [redLength, mul_div_assoc] using hnormalized

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
