module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Proper
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.QuadraticBounds
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
public import DifferentialGeometry.Analysis.Calculus.Compactness.DiagonalSubsequence

public section

universe u uE uH

section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric

open Filter
open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth

theorem ProperMetricOn.riemannianClosedBallOf_eq_closedBall
    {Y : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    (P : ProperMetricOn Y) (x : Y.M) {r : ℝ} (hr : 0 ≤ r) :
    riemannianClosedBallOf Y.metric x r =
      (letI : MetricSpace Y.M := P.ms; Metric.closedBall x r) := by
  ext y
  have hreal : riemannianEDistOf Y.metric x y =
      ENNReal.ofReal (letI : MetricSpace Y.M := P.ms; dist x y) :=
    P.realizes x y
  change riemannianEDistOf Y.metric x y ≤ ENNReal.ofReal r ↔
    (letI : MetricSpace Y.M := P.ms; dist y x) ≤ r
  rw [hreal, ENNReal.ofReal_le_ofReal_iff hr]
  let : MetricSpace Y.M := P.ms
  rw [dist_comm]

theorem ProperMetricOn.riemannianBallOf_eq_ball
    {Y : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    (P : ProperMetricOn Y) (x : Y.M) (r : ℝ) :
    riemannianBallOf Y.metric x r =
      (letI : MetricSpace Y.M := P.ms; Metric.ball x r) := by
  ext y
  have hreal : riemannianEDistOf Y.metric x y =
      ENNReal.ofReal (letI : MetricSpace Y.M := P.ms; dist x y) :=
    P.realizes x y
  change riemannianEDistOf Y.metric x y < ENNReal.ofReal r ↔
    (letI : MetricSpace Y.M := P.ms; dist y x) < r
  rw [hreal]
  let : MetricSpace Y.M := P.ms
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg, dist_comm]

theorem exists_strictMono_edist_map_le
    [CompleteSpace E]
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {Pl : PointedRiemannianManifold.{u, uE, uH} (I := I)} {f : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps (I := I) X Pl f)
    (M : Convergence.MetricConvergenceData (I := I) F)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    {rho : ℝ} (hradial : ∀ z : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R))
    (w : ℕ → Pl.M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m k : ℕ, φ m ≤ k →
      riemannianEDistOf (X.obj (f k)).metric (X.obj (f k)).basepoint
        (F.partialDiffeomorph k (w m)) ≤ ENNReal.ofReal (2 * rho) := by
  have hN : ∀ m, ∃ N : ℕ, ∀ k, N ≤ k →
      riemannianEDistOf (X.obj (f k)).metric (X.obj (f k)).basepoint
        (F.partialDiffeomorph k (w m)) ≤ ENNReal.ofReal (2 * rho) := by
    intro m
    have hd := hradial (w m)
    have hfin : riemannianEDistOf Pl.metric Pl.basepoint (w m) ≠ ⊤ := ne_top_of_lt hd
    have hrho : 0 < rho := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hd)
    set d := (riemannianEDistOf Pl.metric Pl.basepoint (w m)).toReal with hdef
    have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
    have hdlt : d < rho := by
      have := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hd
      rwa [ENNReal.toReal_ofReal hrho.le] at this
    set R := (d + rho) / 2 with hR
    have hRpos : 0 < R := by rw [hR]; linarith only [hd0, hrho]
    have hRrho : R < rho := by rw [hR]; linarith only [hdlt]
    have hdR : d < R := by rw [hR]; linarith only [hdlt]
    have hK := hcompact R hRpos.le hRrho
    have hconv : Convergence.metricSourceConvergesOn (I := I) F
        (CanonicalMetricCompactness.canonicalSourceData F)
        (riemannianClosedBallOf Pl.metric Pl.basepoint R) 0 := by
      have heq : M.domain = CanonicalMetricCompactness.canonicalSourceData F := funext hcanonical
      rw [← heq]
      exact M.converges _ hK 0
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Convergence.pointed_metric_eventually_quadratic_bounds (I := I) hK hconv (three_pos : (0 : ℝ) < 3))
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨hsrc, hb⟩ := hN k hk
    have hy : riemannianEDistOf Pl.metric Pl.basepoint (w m) < ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hRpos).mpr hdR
    have hmain := Geometry.Metric.Comparison.edistOf_map_le_of_metric_upper_on_ball
      Pl.metric (X.obj (f k)).metric (F.partialDiffeomorph k) Pl.basepoint (w m) hRpos
      (zero_lt_two : (0 : ℝ) < 2) hsrc (fun z hz v => by
        have h := (hb z hz v).2
        change (X.obj (f k)).metric.inner (F.partialDiffeomorph k z)
          (mfderiv I I (F.partialDiffeomorph k) z v)
          (mfderiv I I (F.partialDiffeomorph k) z v) ≤ (1 + 3) * _ at h
        norm_num
        linarith) hy
    rw [F.basepoint_map k] at hmain
    refine hmain.trans ?_
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  choose N hN using hN
  obtain ⟨φ, hφ, hφN⟩ := Analysis.Calculus.Compactness.exists_strictMono_ge N
  exact ⟨φ, hφ, fun m k hk => hN m k ((hφN m).trans hk)⟩

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric

end
