module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Defs
public import DifferentialGeometry.Analysis.Spectral.BlockReaction
public import DifferentialGeometry.Geometry.Curvature.Algebraic.Tensor

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Spectral
open scoped _root_.Manifold ContDiff BigOperators

variable {Idx : Type*} [Fintype Idx]

def hamiltonBlockQuadratic
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) : Real :=
  hamiltonBlockPolarized K P M U U W W

def hamiltonBlockPosSemidef
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real) : Prop :=
  ∀ (U : Idx -> Idx -> Real) (W : Idx -> Real),
    0 ≤ hamiltonBlockQuadratic K P M U W

def hamiltonBlockExactEvolution
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) : Real :=
  hamiltonBlockPreSquare K P M U W

def hamiltonShiftedM
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (M Ric : Idx -> Idx -> Real) : Idx -> Idx -> Real :=
  fun a b => M a b + (1 / (2 * clock.elapsed) : Real) * Ric a b

def hamiltonShiftedBlockQuadratic
    (clock : Analysis.Multilinear.Alternating.HarnackClock)
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M Ric : Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) : Real :=
  hamiltonBlockQuadratic K P (hamiltonShiftedM clock M Ric) U W

def hamiltonCoordinateCurvature
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {x : M}
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (a b c d : Idx) : Real :=
  tensor04StandardAt (I := I) (M := M) (A : Tensor04At (I := I) (M := M) x)
    (basis a) (basis b) (basis d) (basis c)

def hamiltonCoordinateTwoForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (U : Analysis.Multilinear.Alternating.HamiltonHarnackTwoForm (TangentSpace I x))
    (a b : Idx) : Real :=
  U (vec2 (I := I) (basis a) (basis b))

end DifferentialGeometry.RicciFlow
