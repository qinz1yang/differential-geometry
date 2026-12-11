module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Connection.Coordinates.IteratedComponents
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public section

open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence

open _root_.Bundle DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Coordinates.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {u : Set M}

omit [I.Boundaryless] [IsManifold I 2 M] [SigmaCompactSpace M] in
private theorem iterCov_eq_iteratedCovariantDerivative
    (gRef : SmoothRiemannianMetric I M) {r : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r) (a : ℕ) :
    iterCov (I := I) gRef r T a =
      iteratedCovariantDerivative
        (leviCivitaConnection (I := I) gRef)
        (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) gRef)
        r T a := by
  induction a with
  | zero => rfl
  | succ a ih =>
      rw [iterCov_succ, iteratedCovariantDerivative_succ, ih]
      rfl

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem iterCov_realizes
    (gRef : SmoothRiemannianMetric I M) {r : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r) (a : ℕ) :
    TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (r + a) (leviCivitaConnection (I := I) gRef)
      (iterCov (I := I) gRef r T a)
      (iterCov (I := I) gRef r T (a + 1)) := by
  have hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (I := I) (E := E) (M := M) (leviCivitaConnection (I := I) gRef)
        (∞ : WithTop ℕ∞) :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) gRef
  intro X x slots
  rw [iterCov_succ, covStep_apply]
  exact TensorNabla.Iterated.totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (r + a) (leviCivitaConnection (I := I) gRef)
    (iterCov (I := I) gRef r T a)
    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M) (r + a)
      (leviCivitaConnection (I := I) gRef) hcov
      (iterCov (I := I) gRef r T a))
    X x slots

omit [I.Boundaryless] [DecidableEq Idx] in
omit [SigmaCompactSpace M] in
theorem iterCovComp_eq_iterCov
    (gRef : SmoothRiemannianMetric I M) {r : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r)
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u) (hu : IsOpen u) :
    ∀ (a : ℕ) {x : M}, x ∈ u → ∀ n : Fin (r + a) → Idx,
      iterCovComp (I := I) frame
          (fun y : M =>
            christoffelSymbolInFrame
              (leviCivitaConnection (I := I) gRef) frame hframe y)
          (frameComp0S (I := I) T frame) a x n =
        iterCov (I := I) gRef r T a x (frameTuple (I := I) frame x n) := by
  classical
  intro a
  have hbridge := iterCov_eq_iteratedCovariantDerivative gRef T a
  rw [hbridge]
  intro x hx n
  exact iterCovComp_eq_iteratedCovariantDerivative
    (I := I) (leviCivitaConnection (I := I) gRef)
    (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) gRef)
    T frame hframe hu a hx n

end DifferentialGeometry.Geometry.Metric.Convergence
