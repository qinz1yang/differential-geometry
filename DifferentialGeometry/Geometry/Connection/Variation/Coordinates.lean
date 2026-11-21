module

public import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Basic
public import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelCurvature

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def christoffelVariationCovDerivCoordAtFromData
    (Γ : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real)
    (A : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E →
      CoordinateIdx (𝕜 := Real) E → Real)
    (dA : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E →
      CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real)
    (dir k i j : CoordinateIdx (𝕜 := Real) E) : Real :=
  dA dir i j k +
    (∑ a : CoordinateIdx (𝕜 := Real) E, Γ dir a k * A i j a) -
    (∑ a : CoordinateIdx (𝕜 := Real) E, Γ dir i a * A a j k) -
    (∑ a : CoordinateIdx (𝕜 := Real) E, Γ dir j a * A i a k)

def christoffelVariationCovDerivCoordAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : M → CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real)
    (x : M) (dir k i j : CoordinateIdx (𝕜 := Real) E) : Real :=
  mvfderiv (I := I) (fun y : M => A y i j k) x
      (coordinateFrameAt x dir x) +
    (∑ a : CoordinateIdx (𝕜 := Real) E,
      christoffelCoordAt cov x dir a k * A x i j a) -
    (∑ a : CoordinateIdx (𝕜 := Real) E,
      christoffelCoordAt cov x dir i a * A x a j k) -
    (∑ a : CoordinateIdx (𝕜 := Real) E,
      christoffelCoordAt cov x dir j a * A x i a k)

private theorem christoffel_curv_variation_algebra
    (Γ : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real)
    (A : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E →
      CoordinateIdx (𝕜 := Real) E → Real)
    (dA : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E →
      CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real)
    (hΓsymm : ∀ a b c : CoordinateIdx (𝕜 := Real) E, Γ a b c = Γ b a c)
    (i k j m : CoordinateIdx (𝕜 := Real) E) :
    dA i k j m - dA k i j m +
        (∑ a : CoordinateIdx (𝕜 := Real) E,
          (A k j a * Γ i a m + Γ k j a * A i a m)) -
        (∑ a : CoordinateIdx (𝕜 := Real) E,
          (A i j a * Γ k a m + Γ i j a * A k a m)) =
      christoffelVariationCovDerivCoordAtFromData Γ A dA i m k j -
        christoffelVariationCovDerivCoordAtFromData Γ A dA k m i j := by
  classical
  unfold christoffelVariationCovDerivCoordAtFromData
  have hmid :
      (∑ a : CoordinateIdx (𝕜 := Real) E, Γ i k a * A a j m) =
        ∑ a : CoordinateIdx (𝕜 := Real) E, Γ k i a * A a j m := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hΓsymm i k a]
  have hleft :
      (∑ a : CoordinateIdx (𝕜 := Real) E, A k j a * Γ i a m) =
        ∑ a : CoordinateIdx (𝕜 := Real) E, Γ i a m * A k j a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hright :
      (∑ a : CoordinateIdx (𝕜 := Real) E, A i j a * Γ k a m) =
        ∑ a : CoordinateIdx (𝕜 := Real) E, Γ k a m * A i j a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hleft, hright, hmid]
  ring

theorem hasDerivWithinAt_christoffelCurvCoeff_of_connectionVariation
    {cov : Real → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {A : Real → M → CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E →
      CoordinateIdx (𝕜 := Real) E → Real}
    {J : Set Real} {t : Real} {x : M}
    {i k j m : CoordinateIdx (𝕜 := Real) E}
    (hΓ : ∀ a b c : CoordinateIdx (𝕜 := Real) E,
      HasDerivWithinAt
        (fun s : Real => christoffelCoordAt (cov s) x a b c)
        (A t x a b c) J t)
    (hDΓ : ∀ dir a b c : CoordinateIdx (𝕜 := Real) E,
      HasDerivWithinAt
        (fun s : Real => christoffelCoordDerivAt (cov s) x dir a b c)
        (mvfderiv (I := I) (fun y : M => A t y a b c) x
          (coordinateFrameAt x dir x)) J t)
    (hSymm : ∀ a b c : CoordinateIdx (𝕜 := Real) E,
      christoffelCoordAt (cov t) x a b c =
        christoffelCoordAt (cov t) x b a c) :
    HasDerivWithinAt
      (fun s : Real => christoffelCurvCoeffAt (cov s) x i k j m)
      (christoffelVariationCovDerivCoordAt (cov t) (A t) x i m k j -
        christoffelVariationCovDerivCoordAt (cov t) (A t) x k m i j)
      J t := by
  classical
  let Γ : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real :=
    fun a b c => christoffelCoordAt (cov t) x a b c
  let At : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real :=
    fun a b c => A t x a b c
  let dA : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E →
      CoordinateIdx (𝕜 := Real) E → Real :=
    fun dir a b c =>
      mvfderiv (I := I) (fun y : M => A t y a b c) x
        (coordinateFrameAt x dir x)
  have hD_i :
      HasDerivWithinAt
        (fun s : Real => christoffelCoordDerivAt (cov s) x i k j m)
        (dA i k j m) J t := by
    simpa [dA] using hDΓ i k j m
  have hD_k :
      HasDerivWithinAt
        (fun s : Real => christoffelCoordDerivAt (cov s) x k i j m)
        (dA k i j m) J t := by
    simpa [dA] using hDΓ k i j m
  have hprod_left :
      HasDerivWithinAt
        (fun s : Real =>
          ∑ a : CoordinateIdx (𝕜 := Real) E,
            christoffelCoordAt (cov s) x k j a *
              christoffelCoordAt (cov s) x i a m)
        (∑ a : CoordinateIdx (𝕜 := Real) E,
          (At k j a * Γ i a m + Γ k j a * At i a m))
        J t := by
    simpa [Γ, At, Finset.sum_add_distrib] using
      (HasDerivWithinAt.fun_sum
        (u := (Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)))
        (A := fun a s =>
          christoffelCoordAt (cov s) x k j a *
            christoffelCoordAt (cov s) x i a m)
        (A' := fun a => At k j a * Γ i a m + Γ k j a * At i a m)
        (s := J) (x := t)
        (fun a _ => (hΓ k j a).mul (hΓ i a m)))
  have hprod_right :
      HasDerivWithinAt
        (fun s : Real =>
          ∑ a : CoordinateIdx (𝕜 := Real) E,
            christoffelCoordAt (cov s) x i j a *
              christoffelCoordAt (cov s) x k a m)
        (∑ a : CoordinateIdx (𝕜 := Real) E,
          (At i j a * Γ k a m + Γ i j a * At k a m))
        J t := by
    simpa [Γ, At, Finset.sum_add_distrib] using
      (HasDerivWithinAt.fun_sum
        (u := (Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)))
        (A := fun a s =>
          christoffelCoordAt (cov s) x i j a *
            christoffelCoordAt (cov s) x k a m)
        (A' := fun a => At i j a * Γ k a m + Γ i j a * At k a m)
        (s := J) (x := t)
        (fun a _ => (hΓ i j a).mul (hΓ k a m)))
  have hraw :
      HasDerivWithinAt
        (fun s : Real => christoffelCurvCoeffAt (cov s) x i k j m)
        (dA i k j m - dA k i j m +
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            (At k j a * Γ i a m + Γ k j a * At i a m)) -
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            (At i j a * Γ k a m + Γ i j a * At k a m)))
        J t := by
    have h := ((hD_i.sub hD_k).add hprod_left).sub hprod_right
    change HasDerivWithinAt
      (fun s : Real => christoffelCurvCoeffAt (cov s) x i k j m) _ J t at h
    exact h.congr_deriv (by simp only [Finset.sum_add_distrib])
  refine hraw.congr_deriv ?_
  exact christoffel_curv_variation_algebra Γ At dA hSymm i k j m

end DifferentialGeometry.Geometry.Connection
