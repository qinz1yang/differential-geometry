import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.SectionalLimitReturn
import DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Curvature
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.MetricSmoothing

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [SigmaCompactSpace M] [CompactSpace M]
  [BoundarylessManifold I M] in
theorem sectionalCurvature_nonneg_of_sectionalBoundedBelow_zero
    (g : SmoothRiemannianMetric I M) (hg : SectionalBoundedBelow g 0) (x : M)
    (v w : TangentSpace I x) : 0 ≤ g.sectionalCurvature x v w := by
  rw [Bundle.ContMDiffRiemannianMetric.sectionalCurvature_eq_smooth,
    DifferentialGeometry.Geometry.Riemannian.sectionalCurvature_def,
    DifferentialGeometry.Geometry.Riemannian.sectionalCurvatureNumerator_eq_metricRm04StandardAt,
    DifferentialGeometry.Geometry.Riemannian.sectionalCurvatureDenominator_def]
  have hnum := hg x v w
  rw [zero_mul] at hnum
  refine div_nonneg hnum ?_
  exact DifferentialGeometry.Analysis.bilin_gram_nonneg (B := (g.inner x : E →L[ℝ] E →L[ℝ] ℝ))
    (fun a b => g.symm x a b) (fun u => by
      by_cases hu : u = 0
      · simp [hu]
      · exact (g.pos x u hu).le) v w

def SmoothRiemannianMetric.toMetric2 (g : SmoothRiemannianMetric I M) :
    Bundle.ContMDiffRiemannianMetric I (2 : ℕ∞ω) E (TangentSpace I : M → Type _) where
  inner := g.inner
  symm := g.symm
  pos := g.pos
  isVonNBounded := g.isVonNBounded
  contMDiff := g.contMDiff.of_le (by simp)

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M] in
theorem sectionalCurvature_toMetric2 (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    (SmoothRiemannianMetric.toMetric2 g).sectionalCurvature x v w = g.sectionalCurvature x v w :=
  rfl

end DifferentialGeometry.Geometry.MetricSmoothing

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Geometry.MetricSmoothing

universe v

end DifferentialGeometry.Topology.ThreeManifold
