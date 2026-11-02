import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.InjectivityRadius
import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Local
import DifferentialGeometry.Geometry.Comparison.InjectivityRadius.Volume

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.CheegerGromovCompactness

universe u

section

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

end

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_uniform_injRadius_of_pointed_bounds
    (n : ℕ) (hn : 0 < n) {r v S A : ℝ}
    (hr : 0 < r) (hv : 0 < v) (hS : 0 < S) (hA : 0 < A) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa using (show n ≠ 0 by omega)⟩
    ∃ iota : ℝ, 0 < iota ∧
      ∀ X : PointedRiemannianManifold.{u} (𝓘(ℝ, EuclideanSpace ℝ (Fin n))),
        MetricComplete X →
        ENNReal.ofReal v ≤ riemannianVolumeMeasure _ X.M X.metric
          (riemannianBallOf X.metric X.basepoint r) →
        (∀ y ∈ riemannianBallOf X.metric X.basepoint (2 * S + r + 2),
          Real.sqrt (Tensor0SBundle.normSq0S X.metric y 4
            (metricRm04At X.metric y)) ≤ A) →
        ∀ x ∈ riemannianBallOf X.metric X.basepoint S, HasInjRadiusAt X x iota := by
  exact Geometry.Riemannian.exists_uniform_injectivityRadius_of_base_ball_volume.{u}
    n hn hr hv hS hA

theorem exists_uniform_injRadius_of_base_volume
    (n : ℕ) (hn : 2 ≤ n) {r v S A : ℝ}
    (hr : 0 < r) (hv : 0 < v) (hS : 0 < S) (hA : 0 < A) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa using (show n ≠ 0 by omega)⟩
    ∃ iota : ℝ, 0 < iota ∧
      ∀ X : PointedRiemannianManifold.{u} (𝓘(ℝ, EuclideanSpace ℝ (Fin n))),
        MetricComplete X →
        ENNReal.ofReal v ≤ riemannianVolumeMeasure _ X.M X.metric
          (riemannianBallOf X.metric X.basepoint r) →
        (∀ y ∈ riemannianBallOf X.metric X.basepoint (2 * S + r + 2),
          Real.sqrt (Tensor0SBundle.normSq0S X.metric y 4
            (metricRm04At X.metric y)) ≤ A) →
        ∀ x ∈ riemannianBallOf X.metric X.basepoint S, HasInjRadiusAt X x iota := by
  exact Geometry.Riemannian.exists_uniform_injectivityRadius_of_base_ball_volume.{u}
    n (by omega) hr hv hS hA


end DifferentialGeometry.CheegerGromovCompactness
