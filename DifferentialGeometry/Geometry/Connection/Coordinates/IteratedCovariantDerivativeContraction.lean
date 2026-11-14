module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

@[expose] public section



set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open scoped BigOperators

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def iterDl (D : ∀ {r : ℕ}, ((Fin r → Idx) → Real) → ((Fin (r + 1) → Idx) → Real))
    {r : ℕ} : (m : ℕ) → ((Fin r → Idx) → Real) → ((Fin (r + m) → Idx) → Real)
  | 0, T => T
  | (m + 1), T => D (iterDl D m T)

def iterateCovariantDerivativeUpper (DU : ∀ {r : ℕ}, ((Fin (r + 1) → Idx) → Real) → ((Fin (r + 2) → Idx) → Real))
    {p : ℕ} : (c : ℕ) → ((Fin (p + 1) → Idx) → Real) → ((Fin ((p + c) + 1) → Idx) → Real)
  | 0, A => A
  | (c + 1), A => DU (iterateCovariantDerivativeUpper DU c A)

omit [Fintype Idx] [DecidableEq Idx] in
@[simp] theorem iterDl_zero
    (D : ∀ {r : ℕ}, ((Fin r → Idx) → Real) → ((Fin (r + 1) → Idx) → Real))
    {r : ℕ} (T : (Fin r → Idx) → Real) : iterDl D 0 T = T := rfl

omit [Fintype Idx] [DecidableEq Idx] in
@[simp] theorem iterDl_succ
    (D : ∀ {r : ℕ}, ((Fin r → Idx) → Real) → ((Fin (r + 1) → Idx) → Real))
    {r : ℕ} (m : ℕ) (T : (Fin r → Idx) → Real) :
    iterDl D (m + 1) T = D (iterDl D m T) := rfl

omit [Fintype Idx] [DecidableEq Idx] in
@[simp] theorem iterateCovariantDerivativeUpper_zero
    (DU : ∀ {r : ℕ}, ((Fin (r + 1) → Idx) → Real) → ((Fin (r + 2) → Idx) → Real))
    {p : ℕ} (A : (Fin (p + 1) → Idx) → Real) : iterateCovariantDerivativeUpper DU 0 A = A := rfl

omit [Fintype Idx] [DecidableEq Idx] in
@[simp] theorem iterateCovariantDerivativeUpper_succ
    (DU : ∀ {r : ℕ}, ((Fin (r + 1) → Idx) → Real) → ((Fin (r + 2) → Idx) → Real))
    {p : ℕ} (c : ℕ) (A : (Fin (p + 1) → Idx) → Real) :
    iterateCovariantDerivativeUpper DU (c + 1) A = DU (iterateCovariantDerivativeUpper DU c A) := rfl

end DifferentialGeometry.Geometry.Connection
