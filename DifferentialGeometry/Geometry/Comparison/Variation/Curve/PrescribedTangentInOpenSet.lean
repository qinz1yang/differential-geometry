module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Topology.Manifold.CurveExtension

@[expose] public section

noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem exists_smooth_curve
    (y : M) (V : TangentSpace I y) (U : Set M)
    (hU : IsOpen U) (hy : y ∈ U) :
    ∃ η : Real → M,
      ContMDiff 𝓘(Real, Real) I ∞ η ∧
      (∀ u, η u ∈ U) ∧
      η 0 = y ∧
      mfderiv 𝓘(Real, Real) I η 0 (1 : Real) = V := by
  obtain ⟨η, hη, hηU, hvel⟩ :=
    exists_contMDiff_curve_with_velocity_range_subset (I := I)
      (BoundarylessManifold.isInteriorPoint (I := I) (x := y)) V
      (hU.mem_nhds hy)
  have hbase : η 0 = y := congrArg TotalSpace.proj hvel
  subst y
  refine ⟨η, hη, (fun u => hηU ⟨u, rfl⟩), rfl, ?_⟩
  have hD : (mfderiv 𝓘(ℝ, ℝ) I η 0)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (0 : ℝ)).symm 1) = V :=
    eq_of_heq (TotalSpace.mk.inj hvel).2
  have hone : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (0 : ℝ)).symm (1 : ℝ) =
      (1 : ℝ) := rfl
  simpa [hone] using hD


end Variation
end Riemannian
end Geometry
end DifferentialGeometry
