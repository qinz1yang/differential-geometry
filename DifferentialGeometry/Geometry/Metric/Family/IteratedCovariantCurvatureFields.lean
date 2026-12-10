module

public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantDerivativeFields
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import DifferentialGeometry.Analysis.TimeInterval.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.CurvatureAction
public import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Formula
public import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Realization
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Connection.Smooth
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.SolutionBasic.Defs
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Defs
public import DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Family

attribute [local instance] Fintype.ofFinite Classical.propDecidable

open _root_.Bundle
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

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
@[simp] theorem nablaKRm04Field_zero
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    nablaKRm04Field (I := I) S t 0 = S.rm04 t := rfl

end Field

section Bridge

variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

end Bridge

section RicciIdentity

variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKRm04_nabla0SSectionRealizes
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ) :
    DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Nabla0SSectionRealizes (I := I) (4 + k)
      (S.connection t) (nablaKRm04Field (I := I) S t k)
      (nablaKRm04Field (I := I) S t (k + 1)) := by
  intro y X slots
  exact nablaKRm04Field_realizes (I := I) S t k X y slots

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKRm04_nabla20SRealizesAt
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ) (x : M) :
    DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.SecondNablaRealizesAt (I := I) (4 + k)
      (S.connection t) (nablaKRm04Field (I := I) S t k)
      (nablaKRm04Field (I := I) S t (k + 1)) x
      (nablaKRm04Field (I := I) S t (k + 2) x) := by
  refine ⟨nablaKRm04_nabla0SSectionRealizes (I := I) S t k, ?_⟩
  intro X slots
  exact nablaKRm04Field_realizes (I := I) S t (k + 1) X x slots

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKRm04_ricciIdentityAt
    (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (k : ℕ) (x : M) :
    DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Tensor0SRicciIdentityAt (I := I)
      (S.rm13 (t : Real)) (nablaKRm04Field (I := I) S (t : Real) k x)
      (nablaKRm04Field (I := I) S (t : Real) (k + 2) x) := by
  have hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (S.connection (t : Real)) (1 : WithTop ℕ∞) :=
    SolutionBasic.SolutionFamily.contMDiffCovariantDerivativeLocally_one (I := I) S (t : Real)
  have htor : (S.connection (t : Real)).torsion x = 0 := by
    have htf :=
      DifferentialGeometry.Geometry.Connection.torsionFree_of_isLeviCivita
        (I := I) (SolutionBasic.SolutionFamily.isLeviCivita_regular (I := I) S t)
    simpa [DifferentialGeometry.Geometry.Connection.IsTorsionFreeAt] using htf x
  exact DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.tensor0S_ricciIdentity_of_torsionFree
    (I := I) (S.connection (t : Real)) hcov (S.rm13 (t : Real))
    (nablaKRm04Field (I := I) S (t : Real) k)
    (nablaKRm04Field (I := I) S (t : Real) (k + 1))
    (nablaKRm04Field (I := I) S (t : Real) k x)
    (nablaKRm04Field (I := I) S (t : Real) (k + 1) x)
    (nablaKRm04Field (I := I) S (t : Real) (k + 2) x)
    (SolutionBasic.SolutionFamily.rm13RealizesConnection (I := I) S (t : Real)) rfl rfl
    (nablaKRm04_nabla20SRealizesAt (I := I) S (t : Real) k x) htor

end RicciIdentity

end DifferentialGeometry.Geometry.Metric.Family

namespace DifferentialGeometry.Geometry.Metric.Family
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem nablaKRm04Field_eq_of_metric_eq
    {S₁ : SolutionBasic.SolutionFamily (I := I) (M := M)}
    {S₂ : SolutionBasic.SolutionFamily (I := I) (M := M)} {t₁ t₂ : ℝ}
    (hmetric : S₁.metric t₁ = S₂.metric t₂) (k : ℕ) :
    nablaKRm04Field S₁ t₁ k = nablaKRm04Field S₂ t₂ k := by
  induction k with
  | zero =>
      change metricRm04 (S₁.metric t₁) = metricRm04 (S₂.metric t₂)
      rw [hmetric]
  | succ k ih =>
      have hconn : S₁.connection t₁ = S₂.connection t₂ := by
        change Geometry.Connection.leviCivitaConnection (S₁.metric t₁) =
          Geometry.Connection.leviCivitaConnection (S₂.metric t₂)
        rw [hmetric]
      rw [nablaKRm04Field_succ, nablaKRm04Field_succ]
      simp only [hconn, ih]

end DifferentialGeometry.Geometry.Metric.Family
