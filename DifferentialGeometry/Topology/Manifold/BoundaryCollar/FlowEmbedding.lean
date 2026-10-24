import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import DifferentialGeometry.Geometry.Boundary.Manifold.Basic
import DifferentialGeometry.Topology.Manifold.BoundaryCollar.CurveUniqueness
import DifferentialGeometry.Geometry.Boundary.Collar.Flow
import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace

open Set Function Manifold
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.BoundaryCollar

theorem boundary_flow_injective
    {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M]
    {V : (y : M) → TangentSpace (𝓡∂ n) y}
    (hV : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ n) M)))
    {U : Set M} (hKU : (𝓡∂ n).boundary M ⊆ U) {ε : ℝ} {F : M × ℝ → M}
    (hzero : ∀ y ∈ U, F (y, 0) = y)
    (hcurve : ∀ y ∈ U, IsMIntegralCurveOn (fun t => F (y, t)) V (Icc (0 : ℝ) ε))
    (hi : ∀ y ∈ U, ∀ t ∈ Ioc (0 : ℝ) ε, (𝓡∂ n).IsInteriorPoint (F (y, t))) :
    Injective (fun q : BoundaryManifold (𝓡∂ n) M × Icc (0 : ℝ) ε =>
      F ((q.1 : M), (q.2 : ℝ))) :=
  DifferentialGeometry.Geometry.Boundary.boundary_flow_injective hV hKU hzero hcurve hi

end DifferentialGeometry.Manifold.BoundaryCollar
