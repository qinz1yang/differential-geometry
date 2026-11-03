module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Geometry.Lichnerowicz

variable {Idx : Type*} [Fintype Idx]

def tensorOneUp (gInv h : Idx → Idx → Real) (i k : Idx) : Real :=
  ∑ a : Idx, gInv k a * h i a

def ricciCompositionLeft (gInv ricci h : Idx → Idx → Real) (i j : Idx) : Real :=
  ∑ k : Idx, tensorOneUp gInv ricci i k * h k j

def ricciCompositionRight (gInv ricci h : Idx → Idx → Real) (i j : Idx) : Real :=
  ∑ k : Idx, tensorOneUp gInv ricci j k * h k i

def curvatureContraction (Rm : Idx → Idx → Idx → Idx → Real)
    (hRaised : Idx → Idx → Real) (i j : Idx) : Real :=
  ∑ k : Idx, ∑ l : Idx, Rm i k j l * hRaised k l

def quadraticContraction (gInv h : Idx → Idx → Real) (i j : Idx) : Real :=
  ∑ k : Idx, tensorOneUp gInv h i k * h k j

def lichnerowiczLaplacian (Rm : Idx → Idx → Idx → Idx → Real)
    (gInv ricci h hRaised : Idx → Idx → Real) (roughLap : Idx → Idx → Real) :
    Idx → Idx → Real :=
  fun i j =>
    roughLap i j - 2 * curvatureContraction Rm hRaised i j -
      ricciCompositionLeft gInv ricci h i j -
        ricciCompositionRight gInv ricci h i j

def evolutionComponent (Rm : Idx → Idx → Idx → Idx → Real)
    (gInv h hRaised : Idx → Idx → Real) (roughLap : Idx → Idx → Real) :
    Idx → Idx → Real :=
  fun i j =>
    roughLap i j - 2 * curvatureContraction Rm hRaised i j -
      2 * quadraticContraction gInv h i j

theorem lichnerowiczLaplacian_apply_frame
    (Rm : Idx → Idx → Idx → Idx → Real)
    (gInv ricci h hRaised : Idx → Idx → Real) (roughLap : Idx → Idx → Real)
    (i j : Idx) :
    lichnerowiczLaplacian Rm gInv ricci h hRaised roughLap i j =
      roughLap i j - 2 * (∑ k : Idx, ∑ l : Idx, Rm i k j l * hRaised k l) -
        (∑ k : Idx, (∑ a : Idx, gInv k a * ricci i a) * h k j) -
          (∑ k : Idx, (∑ a : Idx, gInv k a * ricci j a) * h k i) :=
  rfl

theorem lichnerowiczLaplacian_eq_evolution_of_actions
    (Rm : Idx → Idx → Idx → Idx → Real)
    (gInv ricci h hRaised : Idx → Idx → Real) (roughLap : Idx → Idx → Real)
    (i j : Idx)
    (hleft : ricciCompositionLeft gInv ricci h i j = quadraticContraction gInv h i j)
    (hright : ricciCompositionRight gInv ricci h i j = quadraticContraction gInv h i j) :
    lichnerowiczLaplacian Rm gInv ricci h hRaised roughLap i j =
      evolutionComponent Rm gInv h hRaised roughLap i j := by
  simp only [lichnerowiczLaplacian, evolutionComponent, hleft, hright]
  ring

end DifferentialGeometry.Geometry.Lichnerowicz
