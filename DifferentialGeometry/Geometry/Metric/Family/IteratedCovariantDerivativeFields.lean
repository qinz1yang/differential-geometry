module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Basic
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Defs
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.TotalNabla0S
public import DifferentialGeometry.Geometry.Metric.SolutionBasic.Defs
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Defs

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Family

attribute [local instance] Fintype.ofFinite Classical.propDecidable

open _root_.Bundle DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Field

variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

def nablaKRm04Field
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    (k : ℕ) →
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (4 + k)
  | 0 => S.rm04 t
  | (k + 1) =>
      totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (4 + k) (S.connection t) (nablaKRm04Field S t k)
        (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          (4 + k) (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t)
          (nablaKRm04Field S t k))

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKRm04Field_succ
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ) :
    nablaKRm04Field (I := I) S t (k + 1) =
      totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (4 + k) (S.connection t) (nablaKRm04Field (I := I) S t k)
        (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          (4 + k) (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t)
          (nablaKRm04Field (I := I) S t k)) := rfl

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKRm04Field_realizes
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ) :
    TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (4 + k) (S.connection t) (nablaKRm04Field (I := I) S t k)
      (nablaKRm04Field (I := I) S t (k + 1)) := by
  rw [nablaKRm04Field_succ]
  exact totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (4 + k) (S.connection t) (nablaKRm04Field (I := I) S t k)
    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      (4 + k) (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t)
      (nablaKRm04Field (I := I) S t k))

end Field

section Bridge

variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

end Bridge

section RicciIdentity

variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

end RicciIdentity

end DifferentialGeometry.Geometry.Metric.Family

namespace DifferentialGeometry.Geometry.Metric.Family
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

end DifferentialGeometry.Geometry.Metric.Family
