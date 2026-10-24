import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainMaps
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral
import Mathlib.Topology.Constructions.SumProd

noncomputable section

namespace DifferentialGeometry.Topology

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem not_subsingleton_integralSingularHomology_prod_of_section [hYne : Nonempty Y] {n : ℕ}
    (hX : ¬ Subsingleton (integralSingularHomology n X)) :
    ¬ Subsingleton (integralSingularHomology n (X × Y)) := by
  intro hsub
  let y : Y := Classical.choice hYne
  let i : C(X, X × Y) :=
    ⟨fun x => (x, y), continuous_id.prodMk continuous_const⟩
  have hpi : ContinuousMap.fst.comp i = ContinuousMap.id X := by
    ext x
    rfl
  have hid : (integralSingularHomologyMap n ContinuousMap.fst).comp
      (integralSingularHomologyMap n i) = LinearMap.id := by
    rw [← integralSingularHomologyMap_comp n i ContinuousMap.fst, hpi,
      integralSingularHomologyMap_id]
  have hinj : Function.Injective (integralSingularHomologyMap n i) := by
    intro a b hab
    have ha : integralSingularHomologyMap n ContinuousMap.fst
        (integralSingularHomologyMap n i a) = a := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using congrArg (fun f => f a) hid
    have hb : integralSingularHomologyMap n ContinuousMap.fst
        (integralSingularHomologyMap n i b) = b := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using congrArg (fun f => f b) hid
    rw [hab] at ha
    exact ha.symm.trans hb
  obtain ⟨a, b, hab⟩ := (not_subsingleton_iff_nontrivial.mp hX).exists_pair_ne
  have hzero : integralSingularHomologyMap n i (a - b) = 0 := hsub.allEq _ _
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  exact hne (hinj (hzero.trans (map_zero _).symm))

theorem not_subsingleton_integralSingularCohomology_prod_of_section [hXne : Nonempty X] {n : ℕ}
    (hY : ¬ Subsingleton (integralSingularCohomology n Y)) :
    ¬ Subsingleton (integralSingularCohomology n (X × Y)) := by
  intro hsub
  let x : X := Classical.choice hXne
  let i : C(Y, X × Y) :=
    ⟨fun y => (x, y), continuous_const.prodMk continuous_id⟩
  have hpi : ContinuousMap.snd.comp i = ContinuousMap.id Y := by
    ext y
    rfl
  have hid : (integralSingularCohomologyMap n i).comp
      (integralSingularCohomologyMap n ContinuousMap.snd) = LinearMap.id := by
    rw [← integralSingularCohomologyMap_comp n i ContinuousMap.snd, hpi,
      integralSingularCohomologyMap_id]
  obtain ⟨a, b, hab⟩ := (not_subsingleton_iff_nontrivial.mp hY).exists_pair_ne
  have hzero : integralSingularCohomologyMap n ContinuousMap.snd (a - b) = 0 :=
    hsub.allEq _ _
  have hcomp : integralSingularCohomologyMap n i
      (integralSingularCohomologyMap n ContinuousMap.snd (a - b)) = a - b := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
      congrArg (fun f => f (a - b)) hid
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  exact hne (by rw [hzero, map_zero] at hcomp; exact hcomp.symm)

end DifferentialGeometry.Topology
