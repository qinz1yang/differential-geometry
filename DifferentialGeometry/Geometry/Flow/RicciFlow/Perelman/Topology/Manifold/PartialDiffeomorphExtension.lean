module

public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphRange
public import DifferentialGeometry.Topology.Manifold.OpenSubtype
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

theorem exists_partialDiffeomorph_of_injective_localDiffeomorph_on_opens
    (U : TopologicalSpace.Opens N) (f : U → M)
    (hf : IsLocalDiffeomorph J I ∞ f) (hinj : Injective f) (p : U) :
    ∃ Φ : PartialDiffeomorph J I N M ∞, Φ.source = (U : Set N) ∧
      (∀ x : U, Φ x.val = f x) ∧
      ∀ x : U, mfderiv J I f x = mfderiv J I (Φ : N → M) x.val := by
  let V := hf.image
  let e : Diffeomorph J I U V ∞ := diffeomorphRangeOfInjective hf hinj
  let iU := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph J U ⟨p⟩
  let iV := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I V ⟨e p⟩
  let Φ := (iU.symm.trans e.toPartialDiffeomorph).trans iV
  have hsrc : Φ.source = (U : Set N) := by
    ext x
    change ((x ∈ iU.target ∧ iU.symm x ∈ (univ : Set U)) ∧
      e (iU.symm x) ∈ (univ : Set V)) ↔ x ∈ U
    simp only [mem_univ, and_true, iU,
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
    rfl
  have hmap (x : U) : Φ x.val = f x := by
    change (e (iU.symm x.val) : M) = f x
    rw [show iU.symm x.val = x from
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply J U ⟨p⟩ x.property]
    rfl
  have hder (x : U) : mfderiv J I f x = mfderiv J I (Φ : N → M) x.val := by
    have hfun : (fun x : U => Φ x.val) = f := funext hmap
    rw [← hfun]
    exact mfderiv_restrict_open (Φ : N → M) U x
  exact ⟨Φ, hsrc, hmap, hder⟩

end DifferentialGeometry.Topology.Manifold
