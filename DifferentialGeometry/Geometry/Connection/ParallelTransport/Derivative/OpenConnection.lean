import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import DifferentialGeometry.Geometry.Geodesic.Naturality.OpenSubtype
import DifferentialGeometry.Geometry.Connection.OpenTarget

noncomputable section
open Bundle Manifold Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem covDerivAlong_restrictOpen (g : SmoothRiemannianMetric I M) (U : Opens M)
    (gamma : ℝ → U) (V : ∀ t, TangentSpace I (gamma t)) (t : ℝ)
    (hgamma : ContinuousAt gamma t) :
    letI : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
    (show TangentSpace I (gamma t : M) from covDerivAlong (g.restrictOpen U) gamma V t) =
      covDerivAlong g (fun s => (gamma s : M))
        (fun s => (show TangentSpace I (gamma s : M) from V s)) t := by
  let : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
  exact DifferentialGeometry.Geometry.covDerivAlong_restrictOpen g U gamma V t hgamma

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
