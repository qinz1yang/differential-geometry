module

public import Mathlib.Analysis.Normed.Operator.Extend
public import DifferentialGeometry.Analysis.Sobolev.Manifold.DirectionalDerivative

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

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

abbrev DirichletDirectionalDerivative.I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [T2Space M] [CompactSpace M]

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Operator.WithBoundary
open DifferentialGeometry.Integral.Measure

noncomputable def dirichletDirectionalDerivativeSmooth
    (q : SmoothRiemannianMetric (DirichletDirectionalDerivative.I_half n) M)
    (Y : Cₛ^∞⟮DirichletDirectionalDerivative.I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (DirichletDirectionalDerivative.I_half n) : M → Type _)⟯)
    (v : SmoothScalarDirichlet q) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletDirectionalDerivative.I_half n) (M := M) q) :=
  DifferentialGeometry.Analysis.Sobolev.directionalDerivativeSmooth q Y v

theorem dirichletDirectionalDerivativeSmooth_coeFn
    (q : SmoothRiemannianMetric (DirichletDirectionalDerivative.I_half n) M)
    (Y : Cₛ^∞⟮DirichletDirectionalDerivative.I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (DirichletDirectionalDerivative.I_half n) : M → Type _)⟯)
    (v : SmoothScalarDirichlet q) :
    (dirichletDirectionalDerivativeSmooth q Y v : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := DirichletDirectionalDerivative.I_half n) (M := M) q]
      fun x : M => q.inner x (Y x)
        ((gradGWithBoundarySection (I := DirichletDirectionalDerivative.I_half n) q
          v.smooth v.interior_support :
          Cₛ^∞⟮DirichletDirectionalDerivative.I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (DirichletDirectionalDerivative.I_half n) : M → Type _)⟯) x) :=
  DifferentialGeometry.Analysis.Sobolev.directionalDerivativeSmooth_coeFn q Y v

noncomputable def dirichletDirectionalDerivativeCLM
    (q : SmoothRiemannianMetric (DirichletDirectionalDerivative.I_half n) M)
    (Y : Cₛ^∞⟮DirichletDirectionalDerivative.I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (DirichletDirectionalDerivative.I_half n) : M → Type _)⟯) :
    H1ComplDirichlet q →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletDirectionalDerivative.I_half n) (M := M) q) :=
  DifferentialGeometry.Analysis.Sobolev.directionalDerivativeCLM q Y

theorem dirichletDirectionalDerivativeCLM_smoothToH1ComplDirichlet
    (q : SmoothRiemannianMetric (DirichletDirectionalDerivative.I_half n) M)
    (Y : Cₛ^∞⟮DirichletDirectionalDerivative.I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (DirichletDirectionalDerivative.I_half n) : M → Type _)⟯)
    (v : SmoothScalarDirichlet q) :
    dirichletDirectionalDerivativeCLM q Y
        (smoothToH1ComplDirichlet q v) =
      dirichletDirectionalDerivativeSmooth q Y v :=
  DifferentialGeometry.Analysis.Sobolev.directionalDerivativeCLM_smoothToH1ComplDirichlet q Y v

theorem norm_dirichletDirectionalDerivativeCLM_le
    (q : SmoothRiemannianMetric (DirichletDirectionalDerivative.I_half n) M)
    (Y : Cₛ^∞⟮DirichletDirectionalDerivative.I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (DirichletDirectionalDerivative.I_half n) : M → Type _)⟯)
    {B : ℝ} (hB : 0 ≤ B)
    (hY : ∀ x : M, q.inner x (Y x) (Y x) ≤ B) :
    ‖dirichletDirectionalDerivativeCLM q Y‖ ≤ Real.sqrt B :=
  DifferentialGeometry.Analysis.Sobolev.norm_directionalDerivativeCLM_le q Y hB hY

end Dirichlet
end WithBoundary
end Laplacian
end Analysis
end DifferentialGeometry

end
