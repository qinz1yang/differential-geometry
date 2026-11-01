import DifferentialGeometry.Topology.Maps.CoincidentGermPairs
import DifferentialGeometry.Topology.Maps.TwoMapLocalCoincidentGerms

set_option autoImplicit false

open Set Filter Topology

namespace DifferentialGeometry.Topology

theorem isOpen_fst_image_coincidentGermPairs_of_locallyCompact
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (hloc : IsLocallyInjective f) :
    IsOpen (Prod.fst '' coincidentGermPairs f) := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨⟨a, b⟩, hab, rfl⟩
  obtain ⟨O, P, hO, hP, haO, hbP, hOP⟩ := t2_separation hab.1
  obtain ⟨U, hU, haU, hUO, hembU⟩ :=
    exists_isOpen_isEmbedding_of_isLocallyInjective hf hloc hO haO
  obtain ⟨V, hV, hbV, hVP, hembV⟩ :=
    exists_isOpen_isEmbedding_of_isLocallyInjective hf hloc hP hbP
  have hdisj : Disjoint U V := hOP.mono hUO hVP
  have hmapA : Filter.map f (𝓝 a) = 𝓝[f '' U] (f a) :=
    map_nhds_eq_nhdsWithin_of_isOpen_of_isEmbedding hU hembU haU
  have hmapB : Filter.map f (𝓝 b) = 𝓝[f '' V] (f b) :=
    map_nhds_eq_nhdsWithin_of_isOpen_of_isEmbedding hV hembV hbV
  have hrelative : 𝓝[f '' U] (f a) = 𝓝[f '' V] (f a) := by
    have hh := hmapA.symm.trans (hab.2.2.trans hmapB)
    rwa [← hab.2.1] at hh
  have hsets : f '' U =ᶠ[𝓝 (f a)] f '' V :=
    nhdsWithin_eq_iff_eventuallyEqSet.mp hrelative
  obtain ⟨W, hWsub, hWopen, haW⟩ :=
    mem_nhds_iff.mp (eventuallyEqSet_iff.mp hsets)
  apply Filter.mem_of_superset
    (inter_mem (hU.mem_nhds haU) ((hWopen.preimage hf).mem_nhds haW))
  rintro z ⟨hzU, hzW⟩
  have hzV : f z ∈ f '' V := (hWsub hzW).mp ⟨z, hzU, rfl⟩
  obtain ⟨w, hwV, hfw⟩ := hzV
  have hzw : z ≠ w := by
    intro h
    subst w
    exact Set.disjoint_left.mp hdisj hzU hwV
  refine ⟨(z, w), ⟨hzw, hfw.symm, ?_⟩, rfl⟩
  rw [map_nhds_eq_nhdsWithin_of_isOpen_of_isEmbedding hU hembU hzU,
    map_nhds_eq_nhdsWithin_of_isOpen_of_isEmbedding hV hembV hwV, hfw]
  apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
  apply eventuallyEqSet_iff.mpr
  exact Filter.mem_of_superset (hWopen.mem_nhds hzW) hWsub

end DifferentialGeometry.Topology
