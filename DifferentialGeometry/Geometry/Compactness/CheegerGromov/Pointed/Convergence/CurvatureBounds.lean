module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.CompatibleChainLimits
public import DifferentialGeometry.Geometry.Curvature.Bounds.SectionalNorm
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Pullback
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Restriction
public import DifferentialGeometry.Geometry.Curvature.RiemannPerturbation
public import DifferentialGeometry.Geometry.Metric.Tensor.CompactBounds
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

open _root_.Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Topology ContDiff _root_.Manifold

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq)

local instance limitTopology : TopologicalSpace L.M := L.topology
private local instance curvS18LimitCharted : ChartedSpace H L.M := L.charted
private local instance curvS18LimitSmooth : IsManifold I ∞ L.M := L.smooth
private local instance curvS18LimitT2 : T2Space L.M := L.t2
private local instance curvS18LimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

local instance approxTopology (k : ℕ) :
    TopologicalSpace (X.obj k).M := (X.obj k).topology
local instance approxCharted (k : ℕ) :
    ChartedSpace H (X.obj k).M := (X.obj k).charted
local instance approxSmooth (k : ℕ) :
    IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
local instance approxT2 (k : ℕ) : T2Space (X.obj k).M := (X.obj k).t2
private local instance curvS18ApproxSigma (k : ℕ) :
    SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact

private local instance curvS18SourceTopology (k : ℕ) :
    TopologicalSpace (MetricSourceDomain (I := I) Phi k) := metricSourceDomainTopology Phi k
private local instance curvS18SourceCharted (k : ℕ) :
    ChartedSpace H (MetricSourceDomain (I := I) Phi k) := metricSourceDomainChartedSpace Phi k
private local instance curvS18SourceSmooth (k : ℕ) :
    IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) := metric_source_domain_smooth Phi k
private local instance curvS18SourceT2 (k : ℕ) :
    T2Space (MetricSourceDomain (I := I) Phi k) := metric_source_domain_t2 Phi k
private local instance curvS18SourceSigma (k : ℕ) :
    SigmaCompactSpace (MetricSourceDomain (I := I) Phi k) :=
  metric_source_domain_sigma_compact Phi k (PointedRiemannianConvergenceMaps.isSigmaCompact_source Phi k)

private local instance curvS18TargetTopology (k : ℕ) :
    TopologicalSpace (MetricTargetDomain (I := I) Phi k) := metricTargetDomainTopology Phi k
private local instance curvS18TargetCharted (k : ℕ) :
    ChartedSpace H (MetricTargetDomain (I := I) Phi k) := metricTargetDomainChartedSpace Phi k
private local instance curvS18TargetSmooth (k : ℕ) :
    IsManifold I ∞ (MetricTargetDomain (I := I) Phi k) := metric_target_domain_smooth Phi k
private local instance curvS18TargetT2 (k : ℕ) :
    T2Space (MetricTargetDomain (I := I) Phi k) := metric_target_domain_t2 Phi k
private local instance curvS18TargetSigma (k : ℕ) :
    SigmaCompactSpace (MetricTargetDomain (I := I) Phi k) :=
  metric_target_domain_sigma_compact Phi k (PointedRiemannianConvergenceMaps.isSigmaCompact_target Phi k)

variable {Phi}

omit [I.Boundaryless] in
theorem curvDerivNorm_zero_eq_sqrt {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M) :
    CurvatureOperator.Derivatives.curvDerivNorm 0 g x = Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x 4 (metricRm04At g x)) := by
  change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x 4 (metricRm04 g x)) = _
  rw [metricRm04_apply]

theorem exists_eventually_curvDerivNorm_le_on_compact
    (hconv : ∀ K : Set L.M, IsCompact K →
      metricSourceConvergesOn (I := I) Phi (CanonicalMetricCompactness.canonicalSourceData Phi) K 2)
    {K : Set L.M} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, K ⊆ Phi.source k ∧ ∀ x ∈ K,
      CurvatureOperator.Derivatives.curvDerivNorm 0 (X.obj (subseq k)).metric (Phi.map k x) ≤ B := by
  obtain ⟨Cb, hCb0, hCb⟩ := DifferentialGeometry.Geometry.Metric.Tensor.exists_pos_bound_norm_on_compact L.metric
    (metricRm04 L.metric) hK
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let delta : ℝ := min (1 / 2 : ℝ) (1 / (n ^ 2 * (Cb + 360) + 1))
  have hd : 0 < delta := by dsimp only [delta]; positivity
  have hdhalf : delta ≤ 1 / 2 := min_le_left _ _
  have hdC : n ^ 2 * delta * (Cb + 360) ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < n ^ 2 * (Cb + 360) + 1)).mp
      (min_le_right _ _ : delta ≤ 1 / (n ^ 2 * (Cb + 360) + 1))
    nlinarith
  obtain ⟨k0, hk0⟩ := hconv K hK delta hd
  refine ⟨4 * (Cb + 1), by positivity, Filter.eventually_atTop.2 ⟨k0, fun k hk => ?_⟩⟩
  obtain ⟨hsource, hsup⟩ := hk0 k hk
  refine ⟨hsource, fun x hx => ?_⟩
  let xu : MetricSourceDomain (I := I) Phi k := ⟨x, hsource hx⟩
  let gU := L.metric.restrictOpen (I := I) (metricSourceOpenSubset Phi k)
  let hU := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
    ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
    (metricSourceTargetDiffeomorph Phi k)
  have hcompact : IsCompact (metricSourceCompactSet (I := I) Phi k K) :=
    metric_source_compact_set_is_compact (I := I) Phi k hK hsource
  change DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I)
    (metricSourceCompactSet (I := I) Phi k K) 2 hU gU gU < delta at hsup
  have hjet (a : ℕ) (ha : a ≤ 2) : DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a hU gU gU xu ≤ delta := by
    have ht := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup (I := I) hcompact ha hU gU gU (x := xu) hx
    exact ht.trans hsup.le
  have hh := sqrt_normSq_metricRm04At_le_of_metricDerivNorm_le gU hU xu hdhalf hjet
  have hlim : CurvatureOperator.Derivatives.curvDerivNorm 0 gU xu = CurvatureOperator.Derivatives.curvDerivNorm 0 L.metric x :=
    CurvatureOperator.Derivatives.curvDerivNorm_restrictOpen L.metric (metricSourceOpenSubset Phi k) 0 xu
  have hcurv : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S gU xu 4 (metricRm04At gU xu)) ≤ Cb := by
    rw [← curvDerivNorm_zero_eq_sqrt, hlim, curvDerivNorm_zero_eq_sqrt]
    have := hCb x hx
    rwa [metricRm04_apply] at this
  have hpull : CurvatureOperator.Derivatives.curvDerivNorm 0 hU xu =
      CurvatureOperator.Derivatives.curvDerivNorm 0 (X.obj (subseq k)).metric (Phi.map k x) := by
    calc
      _ = CurvatureOperator.Derivatives.curvDerivNorm 0 ((X.obj (subseq k)).metric.restrictOpen (I := I)
          (metricTargetOpenSubset Phi k)) (metricSourceTargetDiffeomorph Phi k xu) := by
        have e := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric
          ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
          (metricSourceTargetDiffeomorph Phi k)
        calc CurvatureOperator.Derivatives.curvDerivNorm 0 hU xu
            = CurvatureOperator.Derivatives.curvDerivNorm 0 (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
              ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
              (metricSourceTargetDiffeomorph Phi k)) xu := by rw [e]
          _ = _ := curvatureDerivativeNorm_pullbackMetricCross _ _ 0 xu
      _ = _ := by
        have hr := CurvatureOperator.Derivatives.curvDerivNorm_restrictOpen (X.obj (subseq k)).metric
          (metricTargetOpenSubset Phi k) 0 (metricSourceTargetDiffeomorph Phi k xu)
        erw [metric_source_target_diffeomorph_apply] at hr
        exact hr
  rw [← hpull, curvDerivNorm_zero_eq_sqrt]
  apply hh.trans
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hcurv (le_refl 360))
    (mul_nonneg (sq_nonneg n) hd.le)
  change 4 * (Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S gU xu 4 (metricRm04At gU xu)) +
    n ^ 2 * delta * (Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S gU xu 4 (metricRm04At gU xu)) + 360)) ≤ _
  nlinarith [hmul, hdC, hcurv]

theorem exists_eventually_sectional_lower_on_compact
    (hconv : ∀ K : Set L.M, IsCompact K →
      metricSourceConvergesOn (I := I) Phi (CanonicalMetricCompactness.canonicalSourceData Phi) K 2)
    {K : Set L.M} (hK : IsCompact K) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ᶠ k in atTop, K ⊆ Phi.source k ∧ ∀ x ∈ K,
      DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelowAt (X.obj (subseq k)).metric (Phi.map k x) (-Λ) := by
  obtain ⟨B, hB, hev⟩ := exists_eventually_curvDerivNorm_le_on_compact hconv hK
  refine ⟨B, hB, hev.mono fun k hk => ⟨hk.1, fun x hx => ?_⟩⟩
  apply sectionalBoundedBelowAt_neg_of_sqrt_normSq0S_le
  rw [← curvDerivNorm_zero_eq_sqrt]
  exact hk.2 x hx

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
