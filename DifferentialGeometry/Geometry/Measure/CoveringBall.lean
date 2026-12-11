module

public import DifferentialGeometry.Geometry.Measure.LocalIsometryOn
public import DifferentialGeometry.Geometry.Metric.Covering.BallImage

@[expose] public section

open scoped Manifold ContDiff
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian (riemannianVolumeMeasure)

namespace DifferentialGeometry.Geometry.Measure

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

theorem riemannianVolumeMeasure_ball_eq_of_injOn_coveringMap
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {p : M → N} (hp : IsLocalDiffeomorph I J ∞ p) (hcover : IsCoveringMap p)
    (hpull : localPullMetric h p hp = g) (x : M) (r : ℝ)
    (hinj : Set.InjOn p (riemannianBallOf g x r)) :
    riemannianVolumeMeasure I M g (riemannianBallOf g x r) =
      riemannianVolumeMeasure J N h (riemannianBallOf h (p x) r) := by
  have hopen : IsOpen (riemannianBallOf g x r) :=
    isOpen_lt (Comparison.Distance.continuous_riemannianEDist g x) continuous_const
  let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g x r, hopen⟩
  have hmetric (z : M) (_ : z ∈ U) (v w : TangentSpace I z) :
      g.inner z v w = h.inner (p z) (mfderiv I J p z v) (mfderiv I J p z w) := by
    rw [← hpull, localPullMetric_inner]
  have hvol := riemannianVolumeMeasure_image_eq_of_injOn_local_isometry g h p U
    (hp.isLocalDiffeomorphOn U) hinj hmetric hopen.measurableSet Set.Subset.rfl
  rwa [Metric.image_riemannianBallOf_of_coveringMap_localPullMetric g h hp hcover hpull x r] at hvol

theorem riemannianVolumeMeasure_ball_eq_of_le_deck_displacement
    {G : Type*} [Group G] [MulAction G M]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {p : M → N} (hp : IsLocalDiffeomorph I J ∞ p) (hcover : IsCoveringMap p)
    (hpull : localPullMetric h p hp = g)
    (hfiber : ∀ x y : M, p x = p y ↔ ∃ a : G, a • x = y)
    (hiso : ∀ (a : G) (y z : M),
      riemannianEDistOf g (a • y) (a • z) = riemannianEDistOf g y z)
    (x : M) (r : ℝ)
    (hx : ∀ a : G, a ≠ 1 →
      ENNReal.ofReal (2 * r) ≤ riemannianEDistOf g (a • x) x) :
    Set.InjOn p (riemannianBallOf g x r) ∧
    riemannianVolumeMeasure I M g (riemannianBallOf g x r) =
      riemannianVolumeMeasure J N h (riemannianBallOf h (p x) r) := by
  have hinj : Set.InjOn p (riemannianBallOf g x r) := by
    intro y hy z hz heq
    obtain ⟨a, ha⟩ := (hfiber z y).mp heq.symm
    by_cases ha1 : a = 1
    · rw [ha1, one_smul] at ha
      exact ha.symm
    · have hr : 0 < r := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hy)
      have hdist : riemannianEDistOf g x (a • x) < ENNReal.ofReal (2 * r) := calc
        _ ≤ riemannianEDistOf g x y + riemannianEDistOf g y (a • x) :=
          riemannianEDistOf_triangle g x y (a • x)
        _ = riemannianEDistOf g x y + riemannianEDistOf g z x := by
          rw [← ha, hiso a z x]
        _ = riemannianEDistOf g x y + riemannianEDistOf g x z := by
          rw [riemannianEDistOf_comm g z x]
        _ < ENNReal.ofReal r + ENNReal.ofReal r := ENNReal.add_lt_add hy hz
        _ = ENNReal.ofReal (2 * r) := by rw [two_mul, ENNReal.ofReal_add hr.le hr.le]
      have hdist' : riemannianEDistOf g (a • x) x < ENNReal.ofReal (2 * r) := by
        simpa only [riemannianEDistOf_comm g x (a • x)] using hdist
      exact (not_lt_of_ge (hx a ha1) hdist').elim
  exact ⟨hinj, riemannianVolumeMeasure_ball_eq_of_injOn_coveringMap
    g h hp hcover hpull x r hinj⟩

end DifferentialGeometry.Geometry.Measure
