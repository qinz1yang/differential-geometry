module

public import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
public import DifferentialGeometry.Geometry.Metric.RestrictionDistance
public import DifferentialGeometry.Geometry.Metric.Completeness

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace Manifold
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem riemannianVolumeMeasure_ball_restrictOpen_eq_of_subset
    (g : SmoothRiemannianMetric I M) (U : Opens M)
    [SigmaCompactSpace U] (p : U) (r : ℝ)
    (hball : riemannianBallOf g p.val r ⊆ U) :
    riemannianVolumeMeasure I U (g.restrictOpen U)
        (riemannianBallOf (g.restrictOpen U) p r) =
      riemannianVolumeMeasure I M g (riemannianBallOf g p.val r) := by
  have hset : riemannianBallOf (g.restrictOpen U) p r =
      (Subtype.val : U → M) ⁻¹' riemannianBallOf g p.val r := by
    ext x
    constructor
    · intro hx
      exact (DifferentialGeometry.riemannianEDistOf_le_restrictOpen g U p x).trans_lt hx
    · intro hx
      exact DifferentialGeometry.Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
        g U p x hball hx
  rw [hset]
  exact DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    g U (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g p.val)
      continuous_const).measurableSet hball

end DifferentialGeometry.Geometry
