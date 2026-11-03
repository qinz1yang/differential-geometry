module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace Submodule

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_continuousLinearEquiv_of_addEquiv (D D' : Submodule ℤ E)
    [DiscreteTopology D] [DiscreteTopology D'] [IsZLattice ℝ D] [IsZLattice ℝ D']
    (f : D ≃+ D') :
    ∃ L : E ≃L[ℝ] E, ∀ u : D, L u = (f u : E) := by
  let b := Free.chooseBasis ℤ D
  let b' := b.map f.toIntLinearEquiv
  let e : E ≃ₗ[ℝ] E :=
    (b.ofZLatticeBasis ℝ D).equiv (b'.ofZLatticeBasis ℝ D') (Equiv.refl _)
  have he : (e.toLinearMap.restrictScalars ℤ).comp D.subtype
      = D'.subtype.comp f.toIntLinearEquiv.toLinearMap := by
    apply b.ext
    intro i
    change e (b i : E) = (f (b i) : E)
    have h := Basis.equiv_apply (b.ofZLatticeBasis ℝ D) i (b'.ofZLatticeBasis ℝ D')
      (Equiv.refl _)
    simpa only [Basis.ofZLatticeBasis_apply, Equiv.refl_apply, b',
      Basis.map_apply, AddEquiv.coe_toIntLinearEquiv] using h
  exact ⟨e.toContinuousLinearEquiv, fun u => LinearMap.congr_fun he u⟩

end Submodule
