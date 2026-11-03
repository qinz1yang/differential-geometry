module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Basis

@[expose] public section

namespace DifferentialGeometry.Geometry.Affine

open Set

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem affineMap_injOn_affineSpan_of_independent {s : Finset E} (hs : s.Nonempty)
    (A : E →ᵃ[ℝ] F) (hA : AffineIndependent ℝ (fun v : s => A v)) :
    Set.InjOn A (affineSpan ℝ (s : Set E)) := by
  classical
  let : Nonempty s := hs.to_subtype
  let p : s → F := fun v => A v
  have himage : AffineIndependent ℝ ((↑) : ↥(s.image A) → F) := by
    have heq : Set.range p = (s.image A : Set F) := by
      ext y
      simp only [p, mem_range, Finset.mem_coe, Finset.mem_image]
      exact ⟨fun ⟨v, hv⟩ => ⟨v.1, v.2, hv⟩, fun ⟨v, hv, h⟩ => ⟨⟨v, hv⟩, h⟩⟩
    have hh := hA.range
    change AffineIndependent ℝ ((↑) : Set.range p → F) at hh
    rwa [heq] at hh
  obtain ⟨t, hst, ht, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top himage
  let b : AffineBasis t ℝ F :=
    { toFun := Subtype.val
      ind' := ht
      tot' := by simpa only [Subtype.range_coe] using htop }
  let j : (s.image A) → t := fun v => ⟨v.1, hst v.2⟩
  have hj : Function.Injective j := fun v u h =>
    Subtype.ext (congrArg (fun z : t => z.1) h)
  let w : F → E := fun y => (Function.invFun p y).1
  let B : F →ᵃ[ℝ] E := ∑ v : s.image A,
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (w v)).toAffineMap.comp (b.coord (j v))
  have heval (y : F) : B y = ∑ v : s.image A, b.coord (j v) y • w v := by
    let ev : (F →ᵃ[ℝ] E) →+ E :=
      { toFun := fun C => C y
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact map_sum ev _ _
  have hB (y : F) (hy : y ∈ s.image A) : B y = w y := by
    rw [heval]
    have hc (u : s.image A) : b.coord (j u) y = if u = ⟨y, hy⟩ then 1 else 0 := by
      conv_lhs => rw [show y = b (j ⟨y, hy⟩) from rfl]
      rw [b.coord_apply]
      simp only [hj.eq_iff]
    simp only [hc, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hBA (x : E) (hx : x ∈ s) : B (A x) = x := by
    rw [hB (A x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)]
    exact congrArg Subtype.val (Function.leftInverse_invFun hA.injective (⟨x, hx⟩ : s))
  have hid : Set.EqOn (B.comp A) (AffineMap.id ℝ E) (affineSpan ℝ (s : Set E)) :=
    AffineMap.eqOn_affineSpan hBA
  intro x hx y hy hxy
  exact (hid hx).symm.trans ((congrArg B hxy).trans (hid hy))

end DifferentialGeometry.Geometry.Affine
