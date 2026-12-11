module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

def IsCovariantlyInvariantSubmoduleFamily
    (cov : CovariantDerivative I F V)
    (S : ∀ x, Submodule ℝ (V x)) : Prop :=
  ∀ (s : Cₛ^∞⟮I; F, V⟯) (U : Set M), IsOpen U →
    (∀ x ∈ U, s x ∈ S x) →
    ∀ x ∈ U, ∀ v : TangentSpace I x, cov s x v ∈ S x

omit [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] in
theorem isCovariantlyInvariantSubmoduleFamily_congr
    (D C : CovariantDerivative I F V)
    (hDC : ∀ (σ : (y : M) → V y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) y → D σ y = C σ y)
    (S : ∀ x, Submodule ℝ (V x)) :
    IsCovariantlyInvariantSubmoduleFamily D S ↔ IsCovariantlyInvariantSubmoduleFamily C S := by
  constructor
  · intro h s U hU hs x hx v
    rw [← hDC s x s.mdifferentiableAt]
    exact h s U hU hs x hx v
  · intro h s U hU hs x hx v
    rw [hDC s x s.mdifferentiableAt]
    exact h s U hU hs x hx v

namespace IsCovariantlyInvariantSubmoduleFamily

omit [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] in
theorem covariantDerivative_mem
    {cov : CovariantDerivative I F V} {S : ∀ x, Submodule ℝ (V x)}
    (h : IsCovariantlyInvariantSubmoduleFamily cov S)
    (s : Cₛ^∞⟮I; F, V⟯) {U : Set M} (hU : IsOpen U)
    (hs : ∀ x ∈ U, s x ∈ S x) {x : M} (hx : x ∈ U)
    (v : TangentSpace I x) :
    cov s x v ∈ S x :=
  h s U hU hs x hx v

end IsCovariantlyInvariantSubmoduleFamily

end DifferentialGeometry.Geometry.Connection
