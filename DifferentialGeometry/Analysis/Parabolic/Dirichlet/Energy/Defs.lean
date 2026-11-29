module

public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletH1Compl

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal
  RealInnerProductSpace InnerProductSpace BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

abbrev Energy.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def dirichletMassVariation
    {q : SmoothRiemannianMetric (Energy.halfSpaceModel n) M}
    (g : ℝ → SmoothRiemannianMetric (Energy.halfSpaceModel n) M) (t : ℝ)
    (u v : SmoothScalarDirichlet q) : ℝ :=
  ∫ x, (1 / 2 : ℝ) * traceTimeDerivMetric (I := Energy.halfSpaceModel n) g t x *
      (u.toFun x * v.toFun x)
    ∂(riemannianVolumeMeasure (I := Energy.halfSpaceModel n) (M := M) (g t))

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end
