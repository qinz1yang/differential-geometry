module

public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletSmoothBasis
public import DifferentialGeometry.Analysis.InnerProductSpace.Separability

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold
  RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

abbrev DirichletSeparability.I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

noncomputable instance instSeparableSpaceH1ComplDirichlet
    (g : SmoothRiemannianMetric (DirichletSeparability.I_half n) M) :
    TopologicalSpace.SeparableSpace (H1ComplDirichlet g) := by
  let _ : TopologicalSpace.SeparableSpace
      (Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletSeparability.I_half n) (M := M) g)) :=
    DifferentialGeometry.Analysis.InnerProductSpace.separableSpace_of_countable_hilbertBasis
      (smoothDirichletHilbertBasis g)
  exact (denseRange_resolventDirichlet g).separableSpace
    (resolventDirichlet g).continuous

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

end
