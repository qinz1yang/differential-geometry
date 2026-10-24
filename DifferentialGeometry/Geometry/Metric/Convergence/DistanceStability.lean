import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.MapDistance

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.CheegerGromovCompactness

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N] {M : ℕ → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]

theorem tendsto_riemannianEDist_of_metric_convergence
    (h : ℕ → SmoothRiemannianMetric I N) (hInf hRef : SmoothRiemannianMetric I N)
    (n : N) {R rho : ℝ} (hrho : 0 < rho) (hroom : 3 * rho < R)
    (hcompact : IsCompact (riemannianClosedBallOf hInf n R))
    (hconv : MetricCPConvergenceOn (riemannianClosedBallOf hInf n R) 0 h hInf hRef)
    {g : (i : ℕ) → SmoothRiemannianMetric I (M i)}
    (j : (i : ℕ) → PartialDiffeomorph I I N (M i) ∞)
    (hsource : ∀ᶠ i in atTop, riemannianClosedBallOf hInf n R ⊆ (j i).source)
    (hmetric : ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf hInf n R,
      ∀ v : TangentSpace I x, (h i).inner x v v =
        (g i).inner (j i x) (mfderiv I I (j i : N → M i) x v)
          (mfderiv I I (j i : N → M i) x v))
    (q : ℕ → N) (qInf : N) (hq : Tendsto q atTop (𝓝 qInf))
    (hqB : qInf ∈ riemannianBallOf hInf n rho) :
    Tendsto (fun i => (riemannianEDistOf (g i) (j i n) (j i (q i))).toReal) atTop
      (𝓝 (riemannianEDistOf hInf n qInf).toReal) := by
  have hcont : Continuous (fun y : N => riemannianEDistOf hInf n y) :=
    Geometry.Riemannian.continuous_riemannianEDist hInf n
  have hopen : IsOpen (riemannianBallOf hInf n rho) :=
    isOpen_lt hcont continuous_const
  have hqmem : ∀ᶠ i in atTop, q i ∈ riemannianBallOf hInf n rho :=
    hq.eventually (hopen.mem_nhds hqB)
  have hqclosed : ∀ᶠ i in atTop, q i ∈ riemannianClosedBallOf hInf n rho := by
    filter_upwards [hqmem] with i hi
    change riemannianEDistOf hInf n (q i) ≤ ENNReal.ofReal rho
    change riemannianEDistOf hInf n (q i) < ENNReal.ofReal rho at hi
    exact hi.le
  have hd : Tendsto (fun i => riemannianEDistOf hInf n (q i)) atTop
      (𝓝 (riemannianEDistOf hInf n qInf)) :=
    (hcont.tendsto qInf).comp hq
  have hreference := (ENNReal.continuousAt_toReal (ne_top_of_lt hqB)).tendsto.comp hd
  rw [Metric.tendsto_nhds] at hreference ⊢
  intro epsilon hepsilon
  have herror := hconv.eventually_uniform_edist_toReal_of_pullback g j n
    (rho := rho) hrho.le hroom hcompact hsource hmetric (half_pos hepsilon)
  have hn : n ∈ riemannianClosedBallOf hInf n rho := by
    change riemannianEDistOf hInf n n ≤ ENNReal.ofReal rho
    rw [riemannianEDistOf_self]
    exact bot_le
  filter_upwards [herror, hqclosed, hreference (epsilon / 2) (half_pos hepsilon)]
    with i hi hqi hri
  have herr := hi n hn (q i) hqi
  rw [Real.dist_eq] at hri ⊢
  change |(riemannianEDistOf hInf n (q i)).toReal -
    (riemannianEDistOf hInf n qInf).toReal| < epsilon / 2 at hri
  exact lt_of_le_of_lt (abs_sub_le _ (riemannianEDistOf hInf n (q i)).toReal _)
    (by linarith)

end DifferentialGeometry.Geometry.Metric
