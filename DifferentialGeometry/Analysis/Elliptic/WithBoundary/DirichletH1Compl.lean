module

public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.InteriorSmoothBridge

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace WithBoundary
namespace Dirichlet

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

abbrev DirichletH1Compl.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

variable [T2Space M] [CompactSpace M]

open DifferentialGeometry.Integral.Measure

abbrev SmoothScalarDirichlet (g : SmoothRiemannianMetric (DirichletH1Compl.halfSpaceModel n) M) :=
  InteriorSmoothScalar g

abbrev H1ComplDirichlet (g : SmoothRiemannianMetric (DirichletH1Compl.halfSpaceModel n) M) :=
  H1ComplInterior g

theorem H1ComplDirichlet_eq_completion (g : SmoothRiemannianMetric (DirichletH1Compl.halfSpaceModel n) M) :
    H1ComplDirichlet g = UniformSpace.Completion (SmoothScalarDirichlet g) := rfl

noncomputable def smoothToH1ComplDirichlet
    (g : SmoothRiemannianMetric (DirichletH1Compl.halfSpaceModel n) M) :
    SmoothScalarDirichlet g →L[ℝ] H1ComplDirichlet g :=
  smoothToH1ComplInterior g

theorem denseRange_smoothToH1ComplDirichlet
    (g : SmoothRiemannianMetric (DirichletH1Compl.halfSpaceModel n) M) :
    DenseRange (smoothToH1ComplDirichlet g) := by
  change DenseRange (UniformSpace.Completion.toComplL :
      SmoothScalarDirichlet g →L[ℝ] H1ComplDirichlet g)
  rw [show (UniformSpace.Completion.toComplL :
      SmoothScalarDirichlet g → H1ComplDirichlet g) =
      ((↑) : SmoothScalarDirichlet g →
        UniformSpace.Completion (SmoothScalarDirichlet g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.denseRange_coe

noncomputable def smoothToLpDirichlet (g : SmoothRiemannianMetric (DirichletH1Compl.halfSpaceModel n) M) :
    SmoothScalarDirichlet g →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletH1Compl.halfSpaceModel n) (M := M) g) :=
  smoothToLpInterior g

noncomputable def H1ComplDirichletToLp (g : SmoothRiemannianMetric (DirichletH1Compl.halfSpaceModel n) M) :
    H1ComplDirichlet g →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletH1Compl.halfSpaceModel n) (M := M) g) :=
  H1ComplInteriorToLp g

@[simp] lemma H1ComplDirichletToLp_smoothToH1ComplDirichlet
    (g : SmoothRiemannianMetric (DirichletH1Compl.halfSpaceModel n) M)
    (f : SmoothScalarDirichlet g) :
    H1ComplDirichletToLp g (smoothToH1ComplDirichlet g f) =
      smoothToLpDirichlet g f :=
  H1ComplInteriorToLp_smoothToH1ComplInterior g f

noncomputable def resolventDirichlet
    (g : SmoothRiemannianMetric (DirichletH1Compl.halfSpaceModel n) M) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletH1Compl.halfSpaceModel n) (M := M) g) →L[ℝ]
      H1ComplDirichlet g :=
  resolventInterior g

theorem resolventDirichlet_inner_eq_lpFunctional
    (g : SmoothRiemannianMetric (DirichletH1Compl.halfSpaceModel n) M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletH1Compl.halfSpaceModel n) (M := M) g))
    (v : H1ComplDirichlet g) :
    ⟪resolventDirichlet g f, v⟫_ℝ = ⟪H1ComplDirichletToLp g v, f⟫_ℝ :=
  resolventInterior_inner_eq_lpFunctional g f v

theorem smoothToH1ComplDirichlet_eq_resolventDirichlet_oneSubLap
    {g : SmoothRiemannianMetric (DirichletH1Compl.halfSpaceModel n) M}
    (u : SmoothScalarDirichlet g) :
    smoothToH1ComplDirichlet g u = resolventDirichlet g u.oneSubLapClassicalLp :=
  smoothToH1ComplInterior_eq_resolventInterior_oneSubLap u

theorem denseRange_resolventDirichlet
    (g : SmoothRiemannianMetric (DirichletH1Compl.halfSpaceModel n) M) :
    DenseRange (resolventDirichlet g) := by
  apply Dense.mono _ (denseRange_smoothToH1ComplDirichlet g)
  rintro _ ⟨u, rfl⟩
  exact ⟨u.oneSubLapClassicalLp,
    smoothToH1ComplDirichlet_eq_resolventDirichlet_oneSubLap u |>.symm⟩

theorem H1ComplDirichletToLp_injective
    (g : SmoothRiemannianMetric (DirichletH1Compl.halfSpaceModel n) M) :
    Function.Injective (H1ComplDirichletToLp g) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  apply (denseRange_resolventDirichlet g).eq_zero_of_inner_right ℝ
  intro f
  have h := resolventDirichlet_inner_eq_lpFunctional g f v
  rw [hv, inner_zero_left] at h
  exact h

end Dirichlet
end WithBoundary
end Laplacian
end Analysis
end DifferentialGeometry

end
