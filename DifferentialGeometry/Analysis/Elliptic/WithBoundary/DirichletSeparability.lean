module

public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletSmoothBasis
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

section

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem separableSpace_of_countable_hilbertBasis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ E) :
    TopologicalSpace.SeparableSpace E := by
  classical
  let s : Set E := Submodule.span ℝ (Set.range b)
  have hrange : TopologicalSpace.IsSeparable (Set.range b) :=
    (Set.countable_range b).isSeparable
  have hspan : TopologicalSpace.IsSeparable s := hrange.span
  have hclosure : closure s = Set.univ := by
    change closure (Submodule.span ℝ (Set.range b) : Set E) = Set.univ
    change closure (Submodule.span ℝ (Set.range b) : Set E) =
      (↑(⊤ : Submodule ℝ E) : Set E)
    simpa only [Submodule.topologicalClosure_coe] using congrArg SetLike.coe b.dense_span
  exact TopologicalSpace.isSeparable_univ_iff.mp (by
    rw [← hclosure]
    exact hspan.closure)

end DifferentialGeometry.Analysis.InnerProductSpace

end
end

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold
  RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Elliptic.WithBoundary

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

abbrev DirichletSeparability.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

noncomputable instance instSeparableSpaceH1ComplDirichlet
    (g : SmoothRiemannianMetric (DirichletSeparability.halfSpaceModel n) M) :
    TopologicalSpace.SeparableSpace (H1ComplDirichlet g) := by
  let _ : TopologicalSpace.SeparableSpace
      (Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletSeparability.halfSpaceModel n) (M := M) g)) :=
    DifferentialGeometry.Analysis.InnerProductSpace.separableSpace_of_countable_hilbertBasis
      (smoothDirichletHilbertBasis g)
  exact (denseRange_resolventDirichlet g).separableSpace
    (resolventDirichlet g).continuous

end DifferentialGeometry.Analysis.Elliptic.WithBoundary

end
