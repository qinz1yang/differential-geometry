module

public import DifferentialGeometry.Geometry.DifferentialForm.Descent
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners Real F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

namespace Diffeomorph

theorem exists_nonvanishing_differentialForm_iff (e : M ≃ₘ⟮I, J⟯ N) (k : Nat) :
    (∃ α : DifferentialGeometry.DifferentialForm I M k, ∀ x, α x ≠ 0) ↔
    (∃ β : DifferentialGeometry.DifferentialForm J N k, ∀ y, β y ≠ 0) := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨DifferentialGeometry.DifferentialForm.pullback e.symm e.symm.contMDiff α, fun y => ?_⟩
    exact DifferentialGeometry.DifferentialForm.pullback_ne_zero α e.symm e.symm.contMDiff y
      (hα _) (e.symm.mfderivToContinuousLinearEquiv (by simp) y).surjective
  · rintro ⟨β, hβ⟩
    refine ⟨DifferentialGeometry.DifferentialForm.pullback e e.contMDiff β, fun x => ?_⟩
    exact DifferentialGeometry.DifferentialForm.pullback_ne_zero β e e.contMDiff x
      (hβ _) (e.mfderivToContinuousLinearEquiv (by simp) x).surjective

end Diffeomorph
