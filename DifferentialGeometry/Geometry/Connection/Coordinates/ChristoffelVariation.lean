module

public import DifferentialGeometry.Geometry.Coordinates.Connection.Christoffel

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem hasDerivAt_christoffelSymbol_of_inverseMetric_and_connectionDifference_variation
    {Idx : Type*} [Fintype Idx]
    {cov : Real → CovariantDerivative I E (TangentSpace I)}
    {frame : Idx → (x : M) → TangentSpace I x}
    {u : Set M} (hframe : IsLocalFrameOn I E 1 frame u)
    {x : M} (_hx : x ∈ u) (i j k : Idx)
    {J : Set Real} {t : Real}
    {gInv : Real → M → Idx → Idx → Real}
    {B : Real → M → Idx → Idx → Idx → Real}
    {gInvDt : Idx → Idx → Real}
    {BDot : Idx → Idx → Idx → Real}
    (hInv : ∀ a b,
      HasDerivWithinAt (fun s => gInv s x a b) (gInvDt a b) J t)
    (hB : ∀ a b c,
      HasDerivWithinAt (fun s => B s x a b c) (BDot a b c) J t)
    (hChrist : ∀ s a b c,
      christoffelSymbolInFrame (cov s) frame hframe x a b c -
          christoffelSymbolInFrame (cov t) frame hframe x a b c =
        ∑ l : Idx, gInv s x c l * B s x a b l) :
    HasDerivWithinAt
      (fun s => christoffelSymbolInFrame (cov s) frame hframe x i j k)
      (Finset.univ.sum (fun l : Idx =>
        gInvDt k l * B t x i j l + gInv t x k l * BDot i j l))
      J t := by
  classical
  let gamma : Real → Real := fun s =>
    christoffelSymbolInFrame (cov s) frame hframe x i j k
  let gamma0 : Real := gamma t
  have hEq :
      (fun s => gamma s - gamma0) =
        fun s => Finset.univ.sum (fun l : Idx => gInv s x k l * B s x i j l) := by
    funext s
    exact hChrist s i j k
  have hsub : HasDerivWithinAt (fun s => gamma s - gamma0)
      (Finset.univ.sum (fun l : Idx =>
        gInvDt k l * B t x i j l + gInv t x k l * BDot i j l)) J t := by
    rw [hEq]
    refine (HasDerivWithinAt.fun_sum
      (u := (Finset.univ : Finset Idx))
      (A := fun l s => gInv s x k l * B s x i j l)
      (A' := fun l => gInvDt k l * B t x i j l + gInv t x k l * BDot i j l)
      (s := J) (x := t)
      (fun l _ => (hInv k l).mul (hB i j l))).congr_deriv ?_
    simp [Finset.sum_add_distrib]
  have hplus := hsub.add_const gamma0
  refine hplus.congr ?_ ?_
  · intro s _
    ring
  · ring

end DifferentialGeometry.Geometry.Connection
