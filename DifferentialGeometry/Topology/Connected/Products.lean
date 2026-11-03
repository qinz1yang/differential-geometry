module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Data.Set.Prod

@[expose] public section

open Set Function

namespace DifferentialGeometry.Topology

theorem connectedComponentIn_prod_of_preconnected {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {s : Set B} [DiscreteTopology s]
    (hA : IsPreconnected (Set.univ : Set A)) {a : A} {b : B} (hb : b ∈ s) :
    connectedComponentIn ((Set.univ : Set A) ×ˢ s) (a, b) =
      (Set.univ : Set A) ×ˢ ({b} : Set B) := by
  have hcc : connectedComponentIn s b = ({b} : Set B) := by
    have hsub : Subsingleton (connectedComponent (⟨b, hb⟩ : s)) :=
      @PreconnectedSpace.trivial_of_discrete (connectedComponent (⟨b, hb⟩ : s)) _
        (Subtype.preconnectedSpace isPreconnected_connectedComponent) inferInstance
    have hcomp : connectedComponent (⟨b, hb⟩ : s) = {⟨b, hb⟩} := by
      apply Subset.antisymm
      · intro y hy
        have hy' : (⟨y, hy⟩ : connectedComponent (⟨b, hb⟩ : s)) =
            ⟨⟨b, hb⟩, mem_connectedComponent⟩ := hsub.elim _ _
        have : y = ⟨b, hb⟩ := congrArg Subtype.val hy'
        simp [this]
      · intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact mem_connectedComponent
    rw [connectedComponentIn_eq_image hb, hcomp]
    simp
  apply Subset.antisymm
  · intro p hp
    have hpS : p ∈ (Set.univ : Set A) ×ˢ s := connectedComponentIn_subset _ _ hp
    have hsrc : Prod.snd '' ((Set.univ : Set A) ×ˢ s) = s := by
      simpa using Set.snd_image_prod (s := (Set.univ : Set A)) (t := s) ⟨a, mem_univ a⟩
    have hmaps : MapsTo Prod.snd (connectedComponentIn ((Set.univ : Set A) ×ˢ s) (a, b))
        (connectedComponentIn s b) := by
      simpa [hsrc] using
        continuous_snd.continuousOn.mapsTo_connectedComponentIn
          (Set.mk_mem_prod (mem_univ a) hb)
    exact mem_prod.mpr ⟨mem_univ _, by simpa [hcc] using hmaps hp⟩
  · have hpre : IsPreconnected ((Set.univ : Set A) ×ˢ ({b} : Set B)) :=
      hA.prod isPreconnected_singleton
    exact hpre.subset_connectedComponentIn (Set.mk_mem_prod (mem_univ a) rfl)
      (Set.prod_mono subset_rfl (Set.singleton_subset_iff.mpr hb))

end DifferentialGeometry.Topology
