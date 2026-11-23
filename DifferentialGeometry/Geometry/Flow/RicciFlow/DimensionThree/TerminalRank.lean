module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.CompleteGlobal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.CarrierComparison
public import DifferentialGeometry.Geometry.Metric.TerminalLocalBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Metric.CovariantBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.Tail
public import DifferentialGeometry.Geometry.Metric.Family.UniformComparison
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.TimeRegularity
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Metric.TimeLipschitz
import all Mathlib.Order.MinMax
import all Mathlib.Tactic.NormNum.Abs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.TerminalJetLimits
public import DifferentialGeometry.Analysis.Calculus.UniformCauchy
public import DifferentialGeometry.Analysis.Calculus.UniformConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.Precompactness
public import DifferentialGeometry.Topology.LocalHomeomorphism
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Analysis.Calculus.TimeJet.JetPDE
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartBridge
public import DifferentialGeometry.Geometry.Metric.Family.Descent
public import DifferentialGeometry.Topology.Manifold.ModelWithCorners
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.UniformSpace.Pi
import all Mathlib.Topology.VectorBundle.Constructions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.MetricGauge
public import DifferentialGeometry.Geometry.Metric.Family.Gauge
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedIntervalDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.ClosedIntervalExistence
import all Mathlib.Order.Interval.Set.OrdConnected
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorClosedIntervalRank
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.FrameEquivalence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.CurvatureRank

@[expose] public section

section


noncomputable section
open Filter
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

section Flow

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]

omit [I.Boundaryless] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
private theorem curvature_normSq_timeRestrict
    {D D' : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℕ) (t : ℝ) (x : M) :
    nablaKRm04NormSqIntrinsic (I := I) (S.timeRestrict D') k t x =
      nablaKRm04NormSqIntrinsic (I := I) S k t x := by
  simp only [nablaKRm04NormSqIntrinsic, nablaKRm_eq_iterCov, SolutionOn.timeRestrict]

theorem shi_bound_on_sliding_regular_window
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b tau K R t : ℝ} (hab : a < b) (htau : 0 < tau) (hK : 0 < K) (hR : 0 < R)
    (hslab : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular)
    (ht : t ∈ Set.Ioo (a + tau) b) (p : M)
    (hball : IsCompact {y : M | riemannianEDistOf (I := I)
      (S.base.metric (t - tau)) p y ≤ ENNReal.ofReal (R / Real.sqrt K)})
    (hcurv : ∀ s ∈ Set.Icc (t - tau) t, ∀ y : M,
      riemannianEDistOf (I := I) (S.base.metric (t - tau)) p y ≤
        ENNReal.ofReal (R / Real.sqrt K) →
      nablaKRm04NormSqIntrinsic (I := I) S 0 s y ≤ K ^ 2) :
    ∀ m : ℕ, ∀ x : M,
      riemannianEDistOf (I := I) (S.base.metric (t - tau)) p x ≤
        ENNReal.ofReal (R / (2 * Real.sqrt K)) →
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S m t x) ≤
        shiLocalUniformBound (Module.finrank ℝ E) m (K * tau) R * K / Real.sqrt tau ^ m := by
  let Sco := S.timeRestrict (RealTimeInterval.closedOpen a b hab)
  have hSco : IsSolutionOn Sco := isSolutionOn_timeRestrict hS
    (fun s hs => hslab ⟨hs.1, hs.2.le⟩) hreg
  let F := timeShiftSolution (I := I) Sco (t - tau)
  have hF : IsSolutionOn F := isSolutionOn_timeShiftSolution hSco (t - tau)
  have hleft : a - (t - tau) < 0 := by linarith [ht.1]
  have hright : tau < b - (t - tau) := by linarith [ht.2]
  have h0 : (0 : ℝ) ∈
      (RealTimeInterval.closedOpen (a - (t - tau)) (b - (t - tau))
        (sub_lt_sub_right hab (t - tau))).carrier := ⟨hleft.le, htau.trans hright⟩
  have hmetric : F.base.metric 0 = S.base.metric (t - tau) := by
    change S.base.metric (0 + (t - tau)) = _
    rw [zero_add]
  have hnorm (k : ℕ) (s : ℝ) (x : M) :
      nablaKRm04NormSqIntrinsic (I := I) F k s x =
        nablaKRm04NormSqIntrinsic (I := I) S k (s + (t - tau)) x := by
    dsimp only [F]
    rw [nablaKRm04NormSqIntrinsic_timeShiftSolution, curvature_normSq_timeRestrict]
  have hball' : IsCompact {y : M | riemannianEDistOf (I := I) (F.base.metric 0) p y ≤
      ENNReal.ofReal (R / Real.sqrt K)} := by simpa only [hmetric] using hball
  have hcurv' : ∀ s ∈ Set.Icc (0 : ℝ) tau, ∀ y : M,
      riemannianEDistOf (I := I) (F.base.metric 0) p y ≤
        ENNReal.ofReal (R / Real.sqrt K) →
      nablaKRm04NormSqIntrinsic (I := I) F 0 s y ≤ K ^ 2 := by
    intro s hs y hy
    rw [hnorm]
    exact hcurv _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ y (hmetric ▸ hy)
  intro m x hx
  have hh := (shi_local_all_orders_curvature_scale_of_solution_uniform F hF p
    hleft hK htau hright hR h0 hball' hcurv' m tau ⟨htau, le_rfl⟩ x
      (by simpa only [hmetric] using hx)).2
  simpa only [hnorm, show tau + (t - tau) = t by ring] using hh

end Flow

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section


open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

section Flow

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]

theorem curvature_derivative_bound_on_fixed_inner_ball
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b tau K R L : ℝ} (hab : a < b) (htau : 0 < tau) (hK : 0 < K)
    (hR : 0 < R) (hL : 0 < L)
    (hslab : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular)
    (h : SmoothRiemannianMetric I M) (p : M)
    (hcpt : IsCompact (riemannianClosedBallOf (I := I) h p R))
    (hlower : ∀ s ∈ Set.Icc a b, ∀ y ∈ riemannianClosedBallOf (I := I) h p R,
      ∀ v : TangentSpace I y, h.inner y v v ≤ L ^ 2 * (S.base.metric s).inner y v v)
    (hupper : ∀ s ∈ Set.Icc a b, ∀ y ∈ riemannianClosedBallOf (I := I) h p R,
      ∀ v : TangentSpace I y, (S.base.metric s).inner y v v ≤ L ^ 2 * h.inner y v v)
    (hcurv : ∀ s ∈ Set.Icc a b, ∀ y ∈ riemannianClosedBallOf (I := I) h p R,
      nablaKRm04NormSqIntrinsic (I := I) S 0 s y ≤ K ^ 2) :
    ∀ m : ℕ, ∀ t ∈ Set.Ioo (a + tau) b,
      ∀ x ∈ riemannianClosedBallOf (I := I) h p (R / (8 * L ^ 2)),
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S m t x) ≤
        shiLocalUniformBound (Module.finrank ℝ E) m (K * tau)
          (R * Real.sqrt K / (2 * L)) * K / Real.sqrt tau ^ m := by
  intro m t ht x hx
  have hstart : t - tau ∈ Set.Icc a b := by
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨hball, hcapture, hinner⟩ :=
    DifferentialGeometry.Geometry.Metric.fixed_inner_ball_subset_of_local_metric_bounds
    h (S.base.metric (t - tau)) p hR hL hcpt (hlower _ hstart) (hupper _ hstart)
  have hsk : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
  have hfull : (R * Real.sqrt K / (2 * L)) / Real.sqrt K = R / (2 * L) := by
    field_simp [hsk, hL.ne']
  have hhalf : (R * Real.sqrt K / (2 * L)) / (2 * Real.sqrt K) = R / (4 * L) := by
    field_simp [hsk, hL.ne']
    ring
  apply shi_bound_on_sliding_regular_window S hS hab htau hK (by positivity)
    hslab hreg ht p
    (by simpa only [hfull, riemannianClosedBallOf] using hball) ?_ m x
    (by simpa only [hhalf, riemannianClosedBallOf, Set.mem_ofPred_eq] using hinner hx)
  intro s hs y hy
  apply hcurv s ⟨hstart.1.trans hs.1, hs.2.trans ht.2.le⟩ y
  exact hcapture (by simpa only [hfull, riemannianClosedBallOf, Set.mem_ofPred_eq] using hy)

theorem exists_local_curvature_derivative_bounds_before_terminal
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (p : M) :
    ∃ (U : Set M) (c : ℝ) (C : ℕ → ℝ), IsOpen U ∧ p ∈ U ∧
      IsCompact (closure U) ∧ a < c ∧ c < b ∧
      ∀ m : ℕ, ∀ t ∈ Set.Ioo c b, ∀ x ∈ U,
        Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S m t x) ≤ C m := by
  obtain ⟨h, _V, hcomplete, _hV, _hpV, _heq, _hdom⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact (I := I)
      (S.base.metric b) (K := {p}) isCompact_singleton
  have hcpt : IsCompact (riemannianClosedBallOf (I := I) h p 1) :=
    hcomplete.closedEBall_isCompact p 1
  obtain ⟨L, K, hL, hK, hmetric, hcurv⟩ :=
    solution_compact_carrier_metric_curvature_bounds S hS hslab h hcpt
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let tau := (b - a) / 4
  have htau : 0 < tau := by dsimp [tau]; linarith
  let r := 1 / (8 * L ^ 2)
  have hr : 0 < r := by dsimp [r]; positivity
  let U := riemannianBallOf (I := I) h p r
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist h p) continuous_const
  have hp : p ∈ U := by
    change riemannianEDistOf (I := I) h p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hUclosed : U ⊆ {x : M | riemannianEDistOf (I := I) h p x ≤ ENNReal.ofReal r} := by
    intro x hx
    change riemannianEDistOf (I := I) h p x ≤ ENNReal.ofReal r
    exact le_of_lt hx
  have hclosure : IsCompact (closure U) :=
    (hcomplete.closedEBall_isCompact p r).of_isClosed_subset isClosed_closure
      (closure_minimal hUclosed
        (isClosed_le (continuous_riemannianEDist h p) continuous_const))
  let C : ℕ → ℝ := fun m => shiLocalUniformBound (Module.finrank ℝ E) m (K * tau)
    (1 * Real.sqrt K / (2 * L)) * K / Real.sqrt tau ^ m
  refine ⟨U, a + 2 * tau, C, hU, hp, hclosure, by linarith,
    by dsimp [tau]; linarith, ?_⟩
  intro m t ht x hx
  apply curvature_derivative_bound_on_fixed_inner_ball S hS hab htau hK zero_lt_one
    hLp hslab hreg h p hcpt
    (fun s hs y hy v => (hmetric s hs y hy v).1)
    (fun s hs y hy v => (hmetric s hs y hy v).2)
    (fun s hs y hy => by
      simpa only [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero] using hcurv s hs y hy)
    m t ⟨by linarith [ht.1], ht.2⟩ x
  change riemannianEDistOf (I := I) h p x ≤ ENNReal.ofReal r
  change riemannianEDistOf (I := I) h p x < ENNReal.ofReal r at hx
  exact le_of_lt hx

end Flow

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section


set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Manifold ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

theorem exists_local_metric_covariant_bounds_before_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (p : M) :
    ∃ (U : Set M) (c : ℝ) (C : ℕ → ℝ), IsOpen U ∧ p ∈ U ∧
      IsCompact (closure U) ∧ a < c ∧ c < b ∧ (∀ r, 0 ≤ C r) ∧
      ∀ r : ℕ, ∀ t ∈ Set.Ico c b, ∀ x ∈ closure U,
        metricCovDerivNorm (I := I) r (S.base.metric t) (S.base.metric c) x ≤ C r := by
  classical
  obtain ⟨V, d, C₀, hV, hpV, hVc, had, hdb, hcurv⟩ :=
    exists_local_curvature_derivative_bounds_before_terminal S hS hab hslab hreg p
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K, hK, hpK, hKV⟩ := exists_compact_between isCompact_singleton hV
    (Set.singleton_subset_iff.mpr hpV)
  let c := (d + b) / 2
  have hdc : d < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hbound := _root_.DifferentialGeometry.RicciFlow.Estimates.metric_covariant_bounds_of_local_curvature_bounds S hS
    (a := c) (b := b) (fun t ht => hslab ⟨had.le.trans (hdc.le.trans ht.1), ht.2⟩)
    (fun t ht => hreg ⟨had.trans (hdc.trans_le ht.1), ht.2⟩)
    hV hVc (S.base.metric c) C₀
    (fun m t ht x hx => hcurv m t ⟨hdc.trans_le ht.1, ht.2⟩ x hx) hK hKV
  choose C hC0 hC using hbound
  have hclosure : closure (interior K) ⊆ K :=
    closure_minimal interior_subset hK.isClosed
  exact ⟨interior K, c, C, isOpen_interior, hpK (Set.mem_singleton p),
    hK.of_isClosed_subset isClosed_closure hclosure, had.trans hdc, hcb, hC0,
    fun r t ht x hx => hC r t ht x (hclosure hx)⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section


set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Manifold ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

theorem exists_local_metric_time_lipschitz_before_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (p : M) :
    ∃ (U : Set M) (c : ℝ) (L : ℕ → ℝ), IsOpen U ∧ p ∈ U ∧
      IsCompact (closure U) ∧ a < c ∧ c < b ∧ (∀ q, 0 ≤ L q) ∧
      ∀ q : ℕ, ∀ s ∈ Set.Ico c b, ∀ t ∈ Set.Ico c b, ∀ x ∈ closure U,
        metricDerivNorm (I := I) q (S.base.metric s) (S.base.metric t) (S.base.metric c) x
          ≤ L q * |s - t| := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V, d, C₀, hV, hpV, hVc, had, hdb, hcurv⟩ :=
    exists_local_curvature_derivative_bounds_before_terminal S hS hab hslab hreg p
  obtain ⟨K₁, hK₁, hpK₁, hK₁V⟩ := exists_compact_between isCompact_singleton hV
    (Set.singleton_subset_iff.mpr hpV)
  obtain ⟨K₂, hK₂, hpK₂, hK₂₁⟩ := exists_compact_between isCompact_singleton
    isOpen_interior hpK₁
  let c := (d + b) / 2
  have hdc : d < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hcbslab : Set.Icc c b ⊆ D.carrier :=
    fun t ht => hslab ⟨had.le.trans (hdc.le.trans ht.1), ht.2⟩
  have hcbreg : Set.Ico c b ⊆ D.regular :=
    fun t ht => hreg ⟨had.trans (hdc.trans_le ht.1), ht.2⟩
  have hbound := _root_.DifferentialGeometry.RicciFlow.Estimates.metric_covariant_bounds_of_local_curvature_bounds S hS hcbslab hcbreg
    hV hVc (S.base.metric c) C₀
    (fun m t ht x hx => hcurv m t ⟨hdc.trans_le ht.1, ht.2⟩ x hx) hK₁ hK₁V
  choose C _hC0 hC using hbound
  obtain ⟨B, hB, hmet⟩ := DifferentialGeometry.Geometry.Metric.metricFamily_uniform_comparison_on_compact_carrier
    (fun t => S.base.metric t) hS.smoothMetric isCompact_Icc hcbslab (S.base.metric c) hK₁
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have heq (t : ℝ) (ht : t ∈ Set.Ico c b) :
      MetricUniformEquivalentOn (I := I) (interior K₁) (S.base.metric c)
        (S.base.metric t) (B ^ 2) := by
    refine ⟨hB2, ?_⟩
    intro x hx v
    have hh := hmet t ⟨ht.1, ht.2.le⟩ x (interior_subset hx) v
    exact ⟨(inv_mul_le_iff₀ (zero_lt_one.trans_le hB2)).mpr hh.1, hh.2⟩
  let A : ℕ → ℝ := fun q =>
    Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + q) + 2)) * max (C₀ q) 0
  have hA0 (q : ℕ) : 0 ≤ A q := mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)
  have hric (q : ℕ) (t : ℝ) (ht : t ∈ Set.Ico c b) (x : M) (hx : x ∈ interior K₁) :
      Real.sqrt (normSq0S (I := I) (S.base.metric t) x (2 + q)
        (ricCovTower (I := I) (S.base.metric t) (S.base.metric t) q x)) ≤ A q := by
    calc
      _ ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + q) + 2) *
          normSq0S (I := I) (S.base.metric t) x (4 + q)
            (nablaKRm04Field (I := I) S t q x)) :=
        Real.sqrt_le_sqrt (ricTower_normSq_le S t q x)
      _ = Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + q) + 2)) *
          Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S q t x) := by
        rw [Real.sqrt_mul (by positivity)]
        rfl
      _ ≤ A q := mul_le_mul_of_nonneg_left
        ((hcurv q t ⟨hdc.trans_le ht.1, ht.2⟩ x (hK₁V (interior_subset hx))).trans
          (le_max_left _ _)) (Real.sqrt_nonneg _)
  have hlip (q : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Set.Ico c b, ∀ t ∈ Set.Ico c b,
      ∀ x ∈ K₂, metricDerivNorm (I := I) q (S.base.metric s) (S.base.metric t)
        (S.base.metric c) x ≤ L * |s - t| := by
    let KShi := ∑ r ∈ Finset.range (q + 1), A r
    apply DifferentialGeometry.RicciFlow.Estimates.metric_time_lipschitz_of_local_bounds S hS hcbreg isOpen_interior hK₂ hK₂₁
      (S.base.metric c) hB2 heq q C
      (fun r _ t ht x hx => hC r t ht x (interior_subset hx))
      (KShi := KShi) (Finset.sum_nonneg fun r _ => hA0 r) ?_ q le_rfl
    intro ψ hψ r hr _ t ht x hx
    exact (hric r t ⟨ht.1, ht.2.trans_lt hψ.2⟩ x hx).trans
      (Finset.single_le_sum (fun j _ => hA0 j) (Finset.mem_range.mpr (by omega)))
  choose L hL hLip using hlip
  have hclosure : closure (interior K₂) ⊆ K₂ :=
    closure_minimal interior_subset hK₂.isClosed
  exact ⟨interior K₂, c, L, isOpen_interior, hpK₂ (Set.mem_singleton p),
    hK₂.of_isClosed_subset isClosed_closure hclosure, had.trans hdc, hcb, hL,
    fun q s hs t ht x hx => hLip q s hs t ht x (hclosure hx)⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff BigOperators NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Tensor.Coordinates

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

private theorem chartGram_jets_tendsto_terminal_near_chart_point
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (p x : M) (hxchart : x ∈ (chartAt H p).source) :
    ∃ W : Set E, IsOpen W ∧ extChartAt I p x ∈ W ∧ W ⊆ (extChartAt I p).target ∧
      ∀ r : ℕ, ∀ i j : Fin (Module.finrank ℝ E),
        TendstoUniformlyOn (fun t => iteratedFDeriv ℝ r
          (chartGramOnE (I := I) (S.base.metric t) p i j))
          (iteratedFDeriv ℝ r (chartGramOnE (I := I) (S.base.metric b) p i j)) (𝓝[<] b) W := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V, c, L, hV, hxV, _, _, hcb, hL, hlip⟩ :=
    exists_local_metric_time_lipschitz_before_terminal S hS hab hslab hreg x
  obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_between isCompact_singleton
    (hV.inter (chartAt H p).open_source) (singleton_subset_iff.mpr ⟨hxV, hxchart⟩)
  have hKchart : K ⊆ (chartAt H p).source := fun z hz => (hKV hz).2
  let W : Set E := (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' interior K
  have hW : IsOpen W := (continuousOn_extChartAt_symm (I := I) p).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := I) p) isOpen_interior
  have hxsource : x ∈ (extChartAt I p).source := by simpa only [extChartAt_source] using hxchart
  have hxW : extChartAt I p x ∈ W := by
    refine ⟨(extChartAt I p).map_source hxsource, ?_⟩
    change (extChartAt I p).symm (extChartAt I p x) ∈ interior K
    rw [(extChartAt I p).left_inv hxsource]
    exact hxK (mem_singleton x)
  refine ⟨W, hW, hxW, fun _ hz => hz.1, ?_⟩
  intro r i j
  have hcauchy (q : ℕ) : UniformCauchySeqOn (fun t => iteratedFDeriv ℝ q
      (chartGramOnE (I := I) (S.base.metric t) p i j)) (𝓝[<] b) W := by
    obtain ⟨C, hC, hchart⟩ := chartJet_sub_le (I := I) (S.base.metric c) p hK hKchart q
    let B : ℝ≥0 := ⟨C * ∑ k ∈ Finset.range (q + 1), L k,
      mul_nonneg hC (Finset.sum_nonneg fun k _ => hL k)⟩
    apply DifferentialGeometry.Analysis.uniformCauchySeqOn_nhdsLT_of_lipschitzOnWith hcb _ W B
    intro y hy
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    let z := (extChartAt I p).symm y
    have hzK : z ∈ K := interior_subset hy.2
    have hzy : extChartAt I p z = y := (extChartAt I p).right_inv hy.1
    rw [dist_eq_norm, Real.dist_eq]
    have hsum : (∑ k ∈ Finset.range (q + 1),
        metricDerivNorm (I := I) k (S.base.metric s) (S.base.metric t) (S.base.metric c) z)
        ≤ (∑ k ∈ Finset.range (q + 1), L k) * |s - t| := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => hlip k s ⟨hs.1.le, hs.2⟩
        t ⟨ht.1.le, ht.2⟩ z (subset_closure (hKV hzK).1)
    have hh := (hchart (S.base.metric s) (S.base.metric t) z hzK i j).trans
      (mul_le_mul_of_nonneg_left hsum hC)
    change _ ≤ (C * ∑ k ∈ Finset.range (q + 1), L k) * |s - t|
    simpa only [hzy, mul_assoc] using hh
  apply DifferentialGeometry.Analysis.tendstoUniformlyOn_iteratedFDeriv_of_uniformCauchySeqOn hW
    (fun t => chartGramOnE (I := I) (S.base.metric t) p i j)
    (chartGramOnE (I := I) (S.base.metric b) p i j) r
    (fun t => (chartGramOnE_contDiffOn (I := I) (S.base.metric t) p i j).mono
      (fun _ hy => hy.1)) (fun q _ => hcauchy q) ?_ r le_rfl
  intro y _
  have hnear : ∀ᶠ t in 𝓝[<] b, t ∈ Ioo a b := Ioo_mem_nhdsLT hab
  have htime : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝[D.carrier] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
      hnear.mono fun t ht => hslab ⟨ht.1.le, ht.2.le⟩⟩
  simpa only [chartGramOnE, chartGramMatrix_apply, Function.comp_def, SolutionOn.family] using
    (hS.smoothMetric.coeff_cont ((extChartAt I p).symm y)
      (chartBasisVecFiber (I := I) p i ((extChartAt I p).symm y))
      (chartBasisVecFiber (I := I) p j ((extChartAt I p).symm y))
      b (hslab ⟨hab.le, le_rfl⟩)).tendsto.comp htime

theorem solution_chartGram_jets_continuousOn_closed
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) (p : M) :
    ∀ r : ℕ, ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ r
        (chartGramOnE (I := I) (S.base.metric q.1) p i j) q.2)
        (Icc c b ×ˢ (extChartAt I p).target) := by
  intro r i j
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  by_cases htb : t = b
  · subst t
    have hxchart : (extChartAt I p).symm y ∈ (chartAt H p).source := by
      simpa only [extChartAt_source] using (extChartAt I p).map_target hy
    obtain ⟨W, hW, hyW, _, hlim⟩ := chartGram_jets_tendsto_terminal_near_chart_point
      S hS (hac.trans hcb) hslab hreg p ((extChartAt I p).symm y) hxchart
    rw [(extChartAt I p).right_inv hy] at hyW
    have hspatial : ContinuousAt
        (iteratedFDeriv ℝ r (chartGramOnE (I := I) (S.base.metric b) p i j)) y :=
      ((chartGramOnE_contDiffOn (I := I) (S.base.metric b) p i j).contDiffAt
        ((isOpen_extChartAt_target (I := I) p).mem_nhds hy)).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_top)
    have hlocal := DifferentialGeometry.Analysis.continuousWithinAt_prod_of_tendstoUniformlyOn (hlim r i j)
      hspatial.continuousWithinAt
    have hfull : ContinuousWithinAt (fun q : ℝ × E => iteratedFDeriv ℝ r
        (chartGramOnE (I := I) (S.base.metric q.1) p i j) q.2)
        (Iic b ×ˢ (univ : Set E)) (b, y) := by
      simpa only [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ,
        nhdsWithin_eq_nhds.mpr (hW.mem_nhds hyW)] using hlocal
    exact hfull.mono (fun q hq => ⟨hq.1.2, mem_univ _⟩)
  · have htreg : t ∈ D.regular := hreg ⟨hac.trans_le ht.1, lt_of_le_of_ne ht.2 htb⟩
    have hyint : y ∈ interior (extChartAt I p).target :=
      (isOpen_extChartAt_target (I := I) p).interior_eq.symm ▸ hy
    have hsmooth : ContDiffAt ℝ ∞
        (fun q : ℝ × E => chartGramOnE (I := I) (S.base.metric q.1) p i j q.2) (t, y) :=
      (MetricFamilySmoothOn.chartGramOnE_contDiffOn (I := I) (g_fam := S.family.metric)
        hS.smoothMetric (J := D.regular) (fun _ h => h) p i j).contDiffAt
          ((D.regular_isOpen.prod isOpen_interior).mem_nhds ⟨htreg, hyint⟩)
    exact (DifferentialGeometry.Analysis.spaceJet_contAt hsmooth r
      (by exact_mod_cast le_top)).continuousWithinAt

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section


open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Analysis
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates

section InnerProductModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem solution_metricCLMSection_contMDiffOn_closed_of_innerProductSpace
    [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.base.metric p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc c b ×ˢ (Set.univ : Set M)) := by
  apply metricCLMSection_jointContMDiffOn_of_chartGram_on (I := I) S.base.metric (Icc c b)
  intro x i j
  have hjets := Perelman.CanonicalNeighborhood.solution_chartGram_jets_continuousOn_closed S hS hac hcb hslab hreg x
  have hmetric : ∀ t ∈ Ioo c b, ∀ y : M, ∀ v w : TangentSpace I y,
      HasDerivAt (fun s => (S.base.metric s).inner y v w)
        (-2 * ricciTensor (I := I) (S.base.metric t) y v w) t := by
    intro t ht y v w
    have hd := metricDerivAt S hS ⟨t, hreg ⟨hac.trans ht.1, ht.2⟩⟩ y v w
    have hr := metricRicciAt_apply_eq_ricciTensor (I := I) (S.base.metric t) y v w
    dsimp only [SolutionOn.ricciAt, SolutionFamily.ricciAt] at hd
    erw [hr] at hd
    exact hd
  have hG := DifferentialGeometry.Geometry.Curvature.chartGramPi_contDiffOn_of_spatialJets S.base.metric x hcb
    (isOpen_extChartAt_target x) Subset.rfl hjets hmetric
  have hentry := contDiffOn_pi.mp (contDiffOn_pi.mp hG i) j
  have hsource {y : M} (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
      y ∈ (extChartAt I x).source := by
    rwa [extChartAt_source_eq_chartAt_source, ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
  have harg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ × E)) ∞
      (fun p : ℝ × M => (p.1, extChartAt I x p.2))
      (Icc c b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt (I := I) (x := x)).comp contMDiffOn_snd
      (fun p hp => by
        simpa only [Set.mem_preimage, trivializationAt_baseSet_eq_chartAt_source] using hp.2))
  have hh := hentry.contMDiffOn.comp harg (fun p hp => ⟨hp.1,
    (extChartAt I x).map_source (hsource hp.2)⟩)
  apply hh.congr
  intro p hp
  change chartGramMatrix (S.base.metric p.1) x p.2 i j =
    chartGramMatrix (S.base.metric p.1) x ((extChartAt I x).symm (extChartAt I x p.2)) i j
  rw [(extChartAt I x).left_inv (hsource hp.2)]

end InnerProductModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem solution_metricCLMSection_contMDiffOn_closed
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.base.metric p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc c b ×ˢ (Set.univ : Set M)) := by
  by_cases hdim : Module.finrank ℝ E = 0
  · apply metricCLMSection_jointContMDiffOn_of_chartGram_on
    intro x i
    have hi := i.isLt
    omega
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm
  let J := I.transContinuousLinearEquiv e
  let Phi := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e
  let U : SolutionOn (I := J) (M := M) D := S.pullback Phi.symm
  have hU : IsSolutionOn U := hS.pullback S Phi.symm
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    ⟨by simpa using hdim⟩
  have hjoint := solution_metricCLMSection_contMDiffOn_closed_of_innerProductSpace
    U hU hac hcb hslab hreg
  apply metricCLMSection_jointContMDiffOn_of_surjective_localPullMetric
    U.base.metric (Icc c b) hjoint S.base.metric Phi.symm Phi.symm.isLocalDiffeomorph
    Phi.symm.surjective
  intro t ht
  exact (Diffeomorph.pullbackMetricCross_eq_localPullMetric (S.base.metric t) Phi.symm).symm

theorem solution_chartGram_contDiffOn_closed
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) (p : M) :
    ∃ W : Set E, IsOpen W ∧ extChartAt I p p ∈ W ∧ W ⊆ (extChartAt I p).target ∧
      ∀ i j : Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
        (fun q : ℝ × E => chartGramOnE (I := I) (S.base.metric q.1) p i j q.2)
        (Icc c b ×ˢ W) := by
  refine ⟨(extChartAt I p).target, isOpen_extChartAt_target p,
    (extChartAt I p).map_source (mem_extChartAt_source p), Subset.rfl, ?_⟩
  exact fun i j => chartGramOnE_joint_contDiffOn S.base.metric (Icc c b)
    (solution_metricCLMSection_contMDiffOn_closed S hS hac hcb hslab hreg) p i j

end DifferentialGeometry.RicciFlow

end

end

section


noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set _root_.Bundle _root_.Manifold Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem solution_metric_tensor_contMDiffOn_closed
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.base.metric p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc c b ×ˢ (univ : Set M)) := by
  exact solution_metricCLMSection_contMDiffOn_closed S hS hac hcb hslab hregular

end DifferentialGeometry.RicciFlow

end

end

section


noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [NeZero (Module.finrank ℝ E)] in
theorem ricciSharp_family_contMDiffOn_closed
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : ℝ × M => (⟨p.2, ricciSharp (I := I) (S.base.metric p.1) p.2⟩ :
        TotalSpace (E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      (Icc c b ×ˢ (univ : Set M)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hg := solution_metric_tensor_contMDiffOn_closed S hS hac hcb hslab hregular
  have hv := metricGaugeVelocityWithin_contMDiffOn hg (uniqueDiffOn_Icc hcb)
  apply hv.congr
  intro p hp
  congr 1
  symm
  apply DifferentialGeometry.metricGaugeVelocityWithin_eq_ricciSharp_of_hasDerivWithinAt S.base.metric
    (uniqueDiffOn_Icc hcb p.1 hp.1) p.2 ((hg p hp).of_le (by simp))
  intro v w
  simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
    metric_inner_hasDerivWithinAt_on_closed_interval S hS hcb
      (fun t ht => hslab ⟨hac.le.trans ht.1, ht.2⟩)
      (fun t ht => hregular ⟨hac.trans ht.1, ht.2⟩) hp.1 p.2 v w

end DifferentialGeometry.RicciFlow

end

end

section


noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
  {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

omit [NeZero (Module.finrank ℝ E)] in
theorem uhlenbeckEndomorphism_contMDiffOn_closed
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (basisAt : ∀ x : M, Module.Basis Idx ℝ (TangentSpace I x))
    (ι : MatrixComp M Idx)
    (hι₀ : ∀ x i k, ι c x i k = if i = k then 1 else 0)
    (hframe : ∀ t ∈ Icc c b, ∀ x i k, HasDerivWithinAt (fun s => ι s x i k)
      (∑ l : Idx, uhlenbeckRupOfSolution S (solutionInverseMetricComponents S basisAt)
        (fun j y => basisAt y j) t x l k * ι t x i l) (Icc c b) t) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : ℝ × M => (⟨p.2, uhlenbeckEndomorphismAt (basisAt p.2) ι p.1⟩ :
        TotalSpace (E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      (Icc c b ×ˢ (univ : Set M)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact uhlenbeckEndomorphism_contMDiffOn S (solutionInverseMetricComponents S basisAt)
    basisAt ι (solutionInverseMetricComponents_mul_metric S basisAt)
    (solutionInverseMetricComponents_symm S basisAt) ordConnected_Icc ⟨le_rfl, hcb.le⟩
    (ricciSharp_family_contMDiffOn_closed S hS hac hcb hslab hregular) hι₀ hframe

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_uhlenbeckFrame_contMDiffOn_closed [Nonempty Idx]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (basisAt : ∀ x : M, Module.Basis Idx ℝ (TangentSpace I x)) :
    ∃ ι : MatrixComp M Idx,
      (∀ x i k, ι c x i k = if i = k then 1 else 0) ∧
      (∀ x, ContinuousOn (fun t => ι t x) (Icc c b)) ∧
      (∀ t ∈ Icc c b, ∀ x i k, HasDerivWithinAt (fun s => ι s x i k)
        (∑ l : Idx, uhlenbeckRupOfSolution S (solutionInverseMetricComponents S basisAt)
          (fun j y => basisAt y j) t x l k * ι t x i l) (Icc c b) t) ∧
      (∀ t ∈ Icc c b, ∀ x i j,
        movingFrameGramInFrame (metricCompInFrame S (fun k y => basisAt y k)) ι t x i j =
          (S.family.metric c).inner x (basisAt x i) (basisAt x j)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun p : ℝ × M => (⟨p.2, uhlenbeckEndomorphismAt (basisAt p.2) ι p.1⟩ :
          TotalSpace (E →L[ℝ] E)
            (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
        (Icc c b ×ˢ (univ : Set M)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨ι, hι₀, hcont, hframe, hgram⟩ := exists_uhlenbeckFrame_on_Icc S hS hcb
    (fun t ht => hslab ⟨hac.le.trans ht.1, ht.2⟩)
    (fun t ht => hregular ⟨hac.trans ht.1, ht.2⟩) basisAt
  exact ⟨ι, hι₀, hcont, hframe, hgram,
    uhlenbeckEndomorphism_contMDiffOn_closed S hS hac hcb hslab hregular basisAt ι hι₀ hframe⟩

end DifferentialGeometry.RicciFlow

end

end

section


noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem curvatureOperator_rank_spatially_constant_and_locally_constant_from_left_on_closed_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a T : ℝ} (ha : a < 0) (hT : 0 < T)
    (hcarrier : Icc a T ⊆ D.carrier) (hregular : Ioo a T ⊆ D.regular)
    (hdim : Module.finrank ℝ E = 3)
    (hR : ∀ t ∈ Icc 0 T, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    let rank := fun t x => Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
      ⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩)
    (∀ t ∈ Ioc 0 T, ∀ x y, rank t x = rank t y) ∧
    (∀ x, MonotoneOn (fun t => rank t x) (Ioc 0 T)) ∧
    (∀ t ∈ Ioc 0 T, ∀ x, ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t,
      rank s x = rank t x) ∧
    ∃ δ ∈ Ioc 0 T, ∃ q : ℕ, ∀ t ∈ Ioc 0 δ, ∀ x, rank t x = q := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let basisAt : ∀ x : M, Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    fun _ => Module.finBasis ℝ E
  obtain ⟨ι, hι₀, -, hframe, hgram, hι⟩ :=
    exists_uhlenbeckFrame_contMDiffOn_closed S hS ha hT hcarrier hregular basisAt
  obtain ⟨U, -, -, hU, hode, hmetric⟩ :=
    exists_uhlenbeck_isometry_eq_endomorphism_on_Icc S hT basisAt ι hι₀ hframe hgram hι
  let h := S.family.metric 0
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩
  let sourceNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      y
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := sourceNorm
  let : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
    fun y => (sourceNorm y).toSeminormedAddCommGroup
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    fun y => Bundle.instInnerProductSpaceReal y
  let : ∀ y : M, NormedSpace ℝ (TangentSpace I y) := fun _ => InnerProductSpace.toNormedSpace
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I) :=
    ⟨h.inner, h.contMDiff, fun _ _ _ => rfl⟩
  apply curvatureOperator_rank_spatially_constant_and_locally_constant_from_left_of_uhlenbeck_Icc
    (F := E) (V := TangentSpace I) S hS hdim hT
    (fun t ht => hcarrier ⟨ha.le.trans ht.1, ht.2⟩)
    (fun t ht => hregular ⟨ha.trans ht.1, ht.2⟩)
    (solution_metric_tensor_contMDiffOn_closed S hS ha hT hcarrier hregular) U hU
  · exact hmetric
  · intro x v t ht
    exact (hode t ht x v).hasDerivWithinAt
  · exact hR

end DifferentialGeometry.RicciFlow

end

end

section


noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem exists_curvatureOperatorImageAt_finrank_eq_on_terminal_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hcarrier : Icc a b ⊆ D.carrier)
    (hregular : Ioo a b ⊆ D.regular) (hdim : Module.finrank ℝ E = 3)
    (hR : ∀ t ∈ Icc a b, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∃ c ∈ Ioo a b, ∃ q : ℕ, (q = 0 ∨ q = 1 ∨ q = 3) ∧
      ∀ t ∈ Ioc c b, ∀ x,
        Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
          ⟨metricRm04At (S.family.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) = q := by
  let c := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  let T := b - c
  have hT : 0 < T := sub_pos.mpr hcb
  let rank (t : ℝ) (x : M) : ℕ :=
    Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
      ⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩)
  have hcarrier' : Icc (a - c) T ⊆ (D.timeShift c).carrier := by
    intro s hs
    change s + c ∈ D.carrier
    apply hcarrier
    dsimp [T] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hregular' : Ioo (a - c) T ⊆ (D.timeShift c).regular := by
    intro s hs
    change s + c ∈ D.regular
    apply hregular
    dsimp [T] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hR' : ∀ t ∈ Icc 0 T, ∀ x,
      (⟨metricRm04At ((S.timeShift c).family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule
          ((S.timeShift c).family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
    intro t ht x
    apply hR (t + c)
    dsimp [T] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hclosed :=
    curvatureOperator_rank_spatially_constant_and_locally_constant_from_left_on_closed_interval
      (S.timeShift c) (isSolutionOn_timeShift hS c) (sub_neg.mpr hac) hT
      hcarrier' hregular' hdim hR'
  have hspace : ∀ t ∈ Ioc 0 T, ∀ x y, rank (t + c) x = rank (t + c) y := hclosed.1
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨ε, hε, hstable⟩ := hclosed.2.2.1 T ⟨hT, le_rfl⟩ x₀
  have hstable' : ∀ s ∈ Ioc (T - ε) T, rank (s + c) x₀ = rank (T + c) x₀ :=
    hstable
  have haε : a < b - ε := by dsimp [T] at hε; linarith [hε.2]
  have hbε : b - ε < b := by linarith [hε.1]
  have hleft : ∀ t ∈ Ioc (b - ε) b, ∀ x, rank t x = rank b x₀ := by
    intro t ht x
    have hs : t - c ∈ Ioc 0 T := by
      dsimp [T] at hε ⊢
      constructor <;> linarith [hε.2, ht.1, ht.2]
    have hsε : t - c ∈ Ioc (T - ε) T := by
      dsimp [T]
      constructor <;> linarith [ht.1, ht.2]
    calc
      rank t x = rank (t - c + c) x := by rw [sub_add_cancel]
      _ = rank (t - c + c) x₀ := hspace _ hs x x₀
      _ = rank (T + c) x₀ := hstable' _ hsε
      _ = rank b x₀ := by dsimp [T]; rw [sub_add_cancel]
  refine ⟨b - ε, ⟨haε, hbε⟩, rank b x₀, ?_, hleft⟩
  have hmid : b - ε / 2 ∈ Ioc (b - ε) b := by
    constructor <;> linarith [hε.1]
  have hmidb : b - ε / 2 < b := by linarith [hε.1]
  have htri := curvatureOperatorImageAt_finrank_trichotomy_at_later_time S hS hdim
    hmid.1 (by intro r hr; exact hregular ⟨haε.trans_le hr.1, hr.2.trans_lt hmidb⟩)
    (by intro r hr; exact hR r ⟨haε.le.trans hr.1, hr.2.trans hmid.2⟩) x₀
  change rank (b - ε / 2) x₀ = 0 ∨ rank (b - ε / 2) x₀ = 1 ∨
    rank (b - ε / 2) x₀ = 3 at htri
  rwa [hleft _ hmid x₀] at htri

end DifferentialGeometry.RicciFlow

end

end
