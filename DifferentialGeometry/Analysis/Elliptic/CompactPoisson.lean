module

public import DifferentialGeometry.Analysis.Elliptic.Poisson
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.EntropyPoisson
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropy
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Elliptic

open MeasureTheory
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] in
theorem existsUnique_meanZero_smooth_poisson
    (g : SmoothRiemannianMetric I M) (q : C^∞⟮I, M; ℝ⟯)
    (hq : (∫ x, q x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0) :
    ∃! f : C^∞⟮I, M; ℝ⟯,
      (∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0 ∧
        ∀ x : M, ΔG (I := I) g f x = q x :=
  DifferentialGeometry.Analysis.Elliptic.Poisson.existsUnique_meanZero_smooth_poisson
    (I := I) (M := M) g q hq

end DifferentialGeometry.Analysis.Elliptic

end

section SurfaceEntropyPoissonSource

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Elliptic

noncomputable section

open MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
variable [NeZero (Module.finrank ℝ E)]

theorem exists_mean_zero_smooth_poisson_scalar_sub_mean
    (g : SmoothRiemannianMetric I M) :
    ∃ f : C^∞⟮I, M; Real⟯,
      (∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0 ∧
        ∀ x : M, ΔG (I := I) g f x =
          meanScalarCurvature g - metricScalarAt (I := I) g x := by
  let q := fun x : M => meanScalarCurvature g - metricScalarAt (I := I) g x
  have hqSmooth : ContMDiff I 𝓘(Real, Real) ∞ q :=
    contMDiff_const.sub (metricScalar_smooth g)
  have hqMean : (∫ x, q x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0 :=
    surfaceEntropy_poisson_rhs_integral_zero g
  obtain ⟨f, hf, _⟩ := existsUnique_meanZero_smooth_poisson g ⟨q, hqSmooth⟩ hqMean
  exact ⟨f, hf.1, hf.2⟩

end

end DifferentialGeometry.Analysis.Elliptic
end SurfaceEntropyPoissonSource
