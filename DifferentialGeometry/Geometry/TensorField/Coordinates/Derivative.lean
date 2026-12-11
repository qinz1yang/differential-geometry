module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import DifferentialGeometry.Geometry.TensorField.Coordinates.CoordinateBasis
public import DifferentialGeometry.Analysis.Calculus.Derivative

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.TensorField.Coordinates

open _root_.Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem tensor0S_hasDerivWithinAt_of_components {n r : ℕ} {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    {A : ℝ → Tensor0SSpace r I x} {A' : Tensor0SSpace r I x} {J : Set ℝ} {t : ℝ}
    (hA : ∀ slots, HasDerivWithinAt (fun s => component0S (I := I) basis (A s) slots)
      (component0S (I := I) basis A' slots) J t) : HasDerivWithinAt A A' J t := by
  exact @HasDerivWithinAt.of_components (Tensor0SSpace r I x) _ _
    (tensor0SSpace_finiteDimensional (I := I) r x) (Fin r → Fin n)
    (tensor0SBasis (I := I) basis r) A A' J t
    (fun slots => by
      simpa [Module.Basis.coord_apply, tensor0SBasis_repr] using hA slots)

end DifferentialGeometry.Geometry.TensorField.Coordinates
