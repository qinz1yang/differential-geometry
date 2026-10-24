import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.TotallyDisconnectedZero
import Mathlib.Topology.Constructions.SumProd

noncomputable section

open Set

namespace DifferentialGeometry.Topology

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private theorem subsingleton_integralSingularHomology_of_isEmpty
    {X : Type u} [TopologicalSpace X] [hXempty : IsEmpty X] (n : ℕ) :
    Subsingleton (integralSingularHomology n X) := by
  cases n with
  | zero =>
      let e := integralTotallyDisconnectedZeroEquiv (X := X)
      exact ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩
  | succ n =>
      exact integralSingularHomology_subsingleton_of_totallyDisconnected (n + 1) (by omega) X

theorem not_subsingleton_homology_compl_singleton_sum
    (n : ℕ) (x : X)
    (hY : ¬ Subsingleton (integralSingularHomology n Y)) :
    ¬ Subsingleton (integralSingularHomology n ({Sum.inl x}ᶜ : Set (X ⊕ Y))) := by
  by_cases hne : Nonempty Y
  · let y : Y := Classical.choice hne
    intro hsub
    let i : C(Y, ↥({Sum.inl x}ᶜ : Set (X ⊕ Y))) :=
      ⟨fun y => ⟨Sum.inr y, Sum.inr_ne_inl⟩, continuous_inr.subtype_mk _⟩
    let r : C(↥({Sum.inl x}ᶜ : Set (X ⊕ Y)), Y) :=
      ⟨fun z => Sum.elim (fun _ => y) (fun y => y) z.1,
        (continuous_const.sumElim continuous_id).comp continuous_subtype_val⟩
    have hri : r.comp i = ContinuousMap.id Y := by
      ext y
      rfl
    have hid : (integralSingularHomologyMap n r).comp (integralSingularHomologyMap n i)
        = LinearMap.id := by
      rw [← integralSingularHomologyMap_comp n i r, hri, integralSingularHomologyMap_id]
    have hinj : Function.Injective (integralSingularHomologyMap n i) := by
      intro a b hab
      have ha : integralSingularHomologyMap n r (integralSingularHomologyMap n i a) = a := by
        simpa only [LinearMap.comp_apply, LinearMap.id_apply] using congrArg (fun f => f a) hid
      have hb : integralSingularHomologyMap n r (integralSingularHomologyMap n i b) = b := by
        simpa only [LinearMap.comp_apply, LinearMap.id_apply] using congrArg (fun f => f b) hid
      rw [hab] at ha
      exact ha.symm.trans hb
    obtain ⟨a, b, hab⟩ := (not_subsingleton_iff_nontrivial.mp hY).exists_pair_ne
    have hzero : integralSingularHomologyMap n i (a - b) = 0 := hsub.allEq _ _
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    exact hne (hinj (hzero.trans (map_zero _).symm))
  · exact (hY (subsingleton_integralSingularHomology_of_isEmpty (X := Y)
      (hXempty := not_nonempty_iff.mp hne) n)).elim
end DifferentialGeometry.Topology
