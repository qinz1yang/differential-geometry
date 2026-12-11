module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Distance

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps

open DifferentialGeometry

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact



theorem eventually_ball_subset_of_limit_ball_subset
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f)
    (M : MetricConvergenceData F)
    (href : ∀ n, (M.domain n).referenceMetric = (M.domain n).limitMetric)
    {rho Rad : ℝ} (hRad : rho + 2 ≤ Rad)
    {U : ∀ n, Set (X.obj (f n)).M}
    (hU : ∀ n, riemannianBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint Rad ⊆ U n)
    {z : P.M} (hz : riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho) :
    ∀ᶠ n in atTop, riemannianBallOf (X.obj (f n)).metric (F.map n z) 1 ⊆ U n := by
  have hrho : 0 < rho := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hz)
  have key : ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
      (g : SmoothRiemannianMetric I N) (a b c : N),
      riemannianEDistOf g a b < ENNReal.ofReal rho →
      riemannianEDistOf g b c < ENNReal.ofReal 1 →
      riemannianEDistOf g a c < ENNReal.ofReal Rad := by
    intro N _ _ _ g a b c hab hbc
    calc
      riemannianEDistOf g a c ≤ riemannianEDistOf g a b + riemannianEDistOf g b c :=
        riemannianEDistOf_triangle g a b c
      _ < ENNReal.ofReal rho + ENNReal.ofReal 1 := ENNReal.add_lt_add hab hbc
      _ = ENNReal.ofReal (rho + 1) := (ENNReal.ofReal_add hrho.le zero_le_one).symm
      _ ≤ ENNReal.ofReal Rad := ENNReal.ofReal_le_ofReal (by linarith)
  filter_upwards [eventually_riemannianEDistOf_map_lt_of_metric_convergence M href
    P.basepoint z hz] with n hn w hw
  have hx0 : F.map n P.basepoint = (X.obj (f n)).basepoint := by
    simpa only [PointedRiemannianConvergenceMaps.map] using F.basepoint_map n
  rw [hx0] at hn
  exact hU n (key (X.obj (f n)).metric (X.obj (f n)).basepoint (F.map n z) w hn hw)



end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps
