import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.OpenPartialHomeomorph.Basic

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Geometry.Fibration

theorem image_interior_of_subset_source {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y) {A : Set X} (hA : A ⊆ e.source) :
    e '' interior A = interior (e '' A) := by
  apply Set.Subset.antisymm
  · exact interior_maximal (image_mono interior_subset)
      (e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hA))
  · intro y hy
    have hyT : interior (e '' A) ⊆ e.target := fun z hz => by
      obtain ⟨x, hx, rfl⟩ := interior_subset hz
      exact e.map_source (hA hx)
    have hopen : IsOpen (e.symm '' interior (e '' A)) :=
      e.symm.isOpen_image_of_subset_source isOpen_interior hyT
    have hsub : e.symm '' interior (e '' A) ⊆ A := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := interior_subset hz
      rw [e.left_inv (hA hx)]
      exact hx
    refine ⟨e.symm y, interior_maximal hsub hopen ⟨y, hy, rfl⟩, e.right_inv (hyT hy)⟩

theorem isConnected_compl_openTube {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {T : Set X} (hfront : IsConnected (frontier T)) :
    IsConnected (interior T)ᶜ := by
  have hZ : (interior T)ᶜ = Tᶜ ∪ frontier T := by
    rw [← closure_compl, closure_eq_self_union_frontier, frontier_compl]
  have hfrZ : frontier T ⊆ (interior T)ᶜ := fun x hx hxi => hx.2 hxi
  refine ⟨hfront.nonempty.mono hfrZ, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv hZuv hZdis
  have hkey : ∀ u v : Set X, IsClosed u → IsClosed v → (interior T)ᶜ ⊆ u ∪ v →
      (interior T)ᶜ ∩ (u ∩ v) = ∅ → frontier T ⊆ u → (interior T)ᶜ ⊆ u := by
    intro u v hu hv hZuv hZdis hfru
    have hQ : IsClopen ((interior T)ᶜ ∩ v) := by
      refine ⟨isOpen_interior.isClosed_compl.inter hv, ?_⟩
      rw [isOpen_iff_forall_mem_open]
      rintro y ⟨hyZ, hyv⟩
      have hyu : y ∉ u := fun hyu =>
        (Set.eq_empty_iff_forall_notMem.mp hZdis) y ⟨hyZ, hyu, hyv⟩
      have hyfr : y ∉ frontier T := fun hyfr => hyu (hfru hyfr)
      have hycl : y ∉ closure T := by
        intro hycl
        rw [hZ] at hyZ
        rcases hyZ with hyT | hyT
        · exact hyfr ⟨hycl, fun hyi => hyT (interior_subset hyi)⟩
        · exact hyfr hyT
      refine ⟨(closure T)ᶜ ∩ uᶜ, fun z hz => ?_, isClosed_closure.isOpen_compl.inter
        hu.isOpen_compl, hycl, hyu⟩
      have hzZ : z ∈ (interior T)ᶜ := fun hzi => hz.1 (subset_closure (interior_subset hzi))
      exact ⟨hzZ, (hZuv hzZ).resolve_left hz.2⟩
    rcases isClopen_iff.mp hQ with hQe | hQu
    · intro z hz
      by_contra hzu
      have hzv : z ∈ v := (hZuv hz).resolve_left hzu
      have hmem : z ∈ (interior T)ᶜ ∩ v := ⟨hz, hzv⟩
      rw [hQe] at hmem
      exact hmem
    · exfalso
      obtain ⟨y, hy⟩ := hfront.nonempty
      have hyQ : y ∈ (interior T)ᶜ ∩ v := by
        rw [hQu]
        exact mem_univ y
      exact (Set.eq_empty_iff_forall_notMem.mp hZdis) y ⟨hfrZ hy, hfru hy, hyQ.2⟩
  have hfr := isPreconnected_iff_subset_of_disjoint_closed.mp hfront.isPreconnected u v hu hv
    (hfrZ.trans hZuv) (by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro y ⟨hy, hyuv⟩
      exact (Set.eq_empty_iff_forall_notMem.mp hZdis) y ⟨hfrZ hy, hyuv⟩)
  rcases hfr with hfru | hfrv
  · exact Or.inl (hkey u v hu hv hZuv hZdis hfru)
  · refine Or.inr (hkey v u hv hu (fun z hz => (hZuv hz).symm) ?_ hfrv)
    rw [inter_comm v u]
    exact hZdis

end DifferentialGeometry.Geometry.Fibration
