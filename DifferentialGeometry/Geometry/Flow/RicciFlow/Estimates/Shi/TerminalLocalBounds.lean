module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.SlidingRegularWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.CarrierComparison
public import DifferentialGeometry.Geometry.Metric.TerminalLocalBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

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

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
