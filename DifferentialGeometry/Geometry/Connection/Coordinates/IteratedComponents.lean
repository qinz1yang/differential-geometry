module

public import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeRealization
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Telescoping
public import DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.Covariant

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open _root_.Bundle
open scoped BigOperators
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]
variable [CompleteSpace E] [T2Space M]

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {u : Set M}

def iterCovComp {r : ℕ}
    (frame : Idx → (x : M) → TangentSpace I x)
    (chr : M → Idx → Idx → Idx → Real)
    (base : M → (Fin r → Idx) → Real) :
    (a : ℕ) → M → (Fin (r + a) → Idx) → Real
  | 0 => base
  | (a + 1) => fun x =>
      covDerivStepComp
        (frameDirectionalDerivatives (I := I) frame
          (fun y : M => iterCovComp frame chr base a y) x)
        (chr x)
        (iterCovComp frame chr base a x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompleteSpace E] [T2Space M] [DecidableEq Idx] in
@[simp] theorem iterCovComp_zero {r : ℕ}
    (frame : Idx → (x : M) → TangentSpace I x)
    (chr : M → Idx → Idx → Idx → Real)
    (base : M → (Fin r → Idx) → Real) :
    iterCovComp (I := I) frame chr base 0 = base := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompleteSpace E] [T2Space M] [DecidableEq Idx] in
theorem iterCovComp_succ {r : ℕ}
    (frame : Idx → (x : M) → TangentSpace I x)
    (chr : M → Idx → Idx → Idx → Real)
    (base : M → (Fin r → Idx) → Real) (a : ℕ) (x : M) :
    iterCovComp (I := I) frame chr base (a + 1) x =
      covDerivStepComp
        (frameDirectionalDerivatives (I := I) frame
          (fun y : M => iterCovComp (I := I) frame chr base a y) x)
        (chr x)
        (iterCovComp (I := I) frame chr base a x) := rfl

end DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Coordinates.Connection
open scoped BigOperators
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [T2Space M]

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {u : Set M}

omit [CompleteSpace E] [DecidableEq Idx] in
theorem iterCovComp_eq_iteratedCovariantDerivative
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    {r : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r)
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u) (hu : IsOpen u) :
    ∀ (a : ℕ) {x : M}, x ∈ u → ∀ n : Fin (r + a) → Idx,
      iterCovComp (I := I) frame
          (fun y : M =>
            christoffelSymbolInFrame cov frame hframe y)
          (frameComp0S (I := I) T frame) a x n =
        iteratedCovariantDerivative cov hcov r T a x (frameTuple (I := I) frame x n) := by
  classical
  intro a
  induction a with
  | zero =>
      intro x hx n
      rw [iterCovComp_zero]
      rfl
  | succ a ih =>
      intro x hx n
      have hlevela :
          (fun y : M =>
              iterCovComp (I := I) frame
                (fun z : M =>
                  christoffelSymbolInFrame cov frame hframe z)
                (frameComp0S (I := I) T frame) a y) =ᶠ[nhds x]
            fun y : M =>
              frameComp0S (I := I) (iteratedCovariantDerivative cov hcov r T a) frame y := by
        refine Filter.eventually_of_mem (hu.mem_nhds hx) ?_
        intro y hy
        funext m
        simpa [frameComp0S, frameTuple] using ih hy m
      rw [iterCovComp_succ]
      have hext :
          frameDirectionalDerivatives (I := I) frame
              (fun y : M =>
                iterCovComp (I := I) frame
                  (fun z : M =>
                    christoffelSymbolInFrame cov frame hframe z)
                  (frameComp0S (I := I) T frame) a y) x =
            frameDirectionalDerivatives (I := I) frame
              (frameComp0S (I := I) (iteratedCovariantDerivative cov hcov r T a) frame) x := by
        funext m d
        simp only [frameDirectionalDerivatives]
        refine _root_.DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.deriv_congr_nhds (I := I) _ ?_
        exact hlevela.mono fun y hy => congrFun hy m
      have hbase :
          iterCovComp (I := I) frame
              (fun z : M =>
                christoffelSymbolInFrame cov frame hframe z)
              (frameComp0S (I := I) T frame) a x =
            frameComp0S (I := I) (iteratedCovariantDerivative cov hcov r T a) frame x :=
        hlevela.self_of_nhds
      rw [hext, hbase]
      exact covDerivStepComp_frameComp_eq
        (I := I) cov
        (iteratedCovariantDerivative cov hcov r T a)
        (iteratedCovariantDerivative cov hcov r T (a + 1))
        (by
          rw [iteratedCovariantDerivative_succ]
          exact TensorNabla.Iterated.totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (r + a) cov (iteratedCovariantDerivative cov hcov r T a)
            (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
              (r + a) cov hcov (iteratedCovariantDerivative cov hcov r T a)))
        frame hframe hu hx n

end DifferentialGeometry.Geometry.Connection
