module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Expansion

public section


noncomputable section

namespace DifferentialGeometry.Geometry.TensorField


open _root_.Bundle Module
open scoped Manifold BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]

omit [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] in
theorem tensor0S_hasDerivAt_of_components
    {A : Type*} [Finite A]
    {s : Nat} {x : M} {t : Real}
    (basis : Module.Basis A Real (TangentSpace I x))
    (T : Real → Tensor0SSpace s I x) (Tdot : Tensor0SSpace s I x)
    (hT : ∀ slots : Fin s → A,
      HasDerivAt
        (fun r : Real => T r (fun i => basis (slots i)))
        (Tdot (fun i => basis (slots i))) t) :
    ∀ v : Fin s → TangentSpace I x,
      HasDerivAt (fun r : Real => T r v) (Tdot v) t := by
  classical
  let _ := Fintype.ofFinite A
  intro v
  have hfun :
      (fun r : Real => T r v) =
        fun r : Real =>
          ∑ slots : Fin s → A,
            T r (fun i => basis (slots i)) *
              ∏ i : Fin s, basis.coord (slots i) (v i) := by
    funext r
    rw [Coordinates.tensor0S_apply_eq_sum (I := I) basis (T r) v]
    refine Finset.sum_congr rfl fun slots _ => ?_
    rw [Coordinates.component0S_apply]
  rw [hfun]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun slots _ =>
    (hT slots).mul_const (∏ i : Fin s, basis.coord (slots i) (v i))
  refine hsum.congr_deriv ?_
  rw [Coordinates.tensor0S_apply_eq_sum (I := I) basis Tdot v]
  refine Finset.sum_congr rfl fun slots _ => ?_
  rw [Coordinates.component0S_apply]


end DifferentialGeometry.Geometry.TensorField
