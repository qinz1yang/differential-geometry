import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import DifferentialGeometry.Geometry.Bundle.TangentSpace
import DifferentialGeometry.Topology.Manifold.CurveExtension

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
