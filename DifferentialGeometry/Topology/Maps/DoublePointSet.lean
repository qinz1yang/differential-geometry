module

public import Mathlib.Topology.SeparatedMap

@[expose] public section

open Set Topology

namespace DoublePointSet

variable {X Y Z : Type*}

def doublePointSet (f : X → Y) (P : Set X) : Set Y :=
  {y | ∃ x ∈ P, ∃ z ∈ P, x ≠ z ∧ f x = y ∧ f z = y}

theorem doublePointSet_comp_of_bijOn {P : Set X} {Q : Set Y} {f : X → Y} {g : Y → Z}
    (hf : BijOn f P Q) :
    doublePointSet (g ∘ f) P = doublePointSet g Q := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, z, hz, hxz, hxy, hzy⟩
    exact ⟨f x, hf.mapsTo hx, f z, hf.mapsTo hz,
      fun h => hxz (hf.injOn hx hz h), hxy, hzy⟩
  · rintro y ⟨a, ha, b, hb, hab, hay, hby⟩
    obtain ⟨x, hx, rfl⟩ := hf.surjOn ha
    obtain ⟨z, hz, rfl⟩ := hf.surjOn hb
    exact ⟨x, hx, z, hz, fun h => hab (congrArg f h), hay, hby⟩

theorem isCompact [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {P : Set X} (hP : IsCompact P) {f : X → Y} (hf : ContinuousOn f P)
    (hloc : IsLocallyInjective (P.domRestrict f)) : IsCompact (doublePointSet f P) := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP
  have hcont : Continuous (P.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
  let R : Set (P × P) := {p | f p.1 = f p.2 ∧ p.1 ≠ p.2}
  have hR : IsClosed R := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, z⟩ hxz
    by_cases hfxz : f x = f z
    · have heq : x = z := by
        by_contra hne
        exact hxz ⟨hfxz, hne⟩
      subst z
      obtain ⟨U, hU, hxU, hinj⟩ := hloc x
      apply Filter.mem_of_superset ((hU.prod hU).mem_nhds ⟨hxU, hxU⟩)
      intro p hp hbad
      exact hbad.2 (hinj hp.1 hp.2 hbad.1)
    · apply Filter.mem_of_superset
        ((isClosed_eq (hcont.comp continuous_fst) (hcont.comp
          continuous_snd)).isOpen_compl.mem_nhds hfxz)
      intro p hp hbad
      exact hp hbad.1
  have himage : (fun p : P × P => f p.1) '' R = doublePointSet f P := by
    ext y
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hab, hne⟩, hfy⟩
      exact ⟨a, a.property, b, b.property, fun h => hne (Subtype.ext h), hfy, hab.symm.trans hfy⟩
    · rintro ⟨a, ha, b, hb, hab, hfa, hfb⟩
      refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ⟨hfa.trans hfb.symm, ?_⟩, hfa⟩
      exact fun h => hab (congrArg Subtype.val h)
  exact himage ▸ hR.isCompact.image (hcont.comp continuous_fst)

end DoublePointSet

open DoublePointSet

theorem doublePointSet_eq_of_union {X Y : Type*} {P Q R : Set X}
    (hPQ : P ∪ Q = R) {f : X → Y} (hQ : InjOn f Q)
    (hdisj : Disjoint (f '' P) (f '' (Q \ P))) :
    doublePointSet f R = doublePointSet f P := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hxR, z, hzR, hxz, hxy, hzy⟩
    have hxPQ : x ∈ P ∪ Q := by rwa [← hPQ] at hxR
    have hzPQ : z ∈ P ∪ Q := by rwa [← hPQ] at hzR
    by_cases hxP : x ∈ P
    · refine ⟨x, hxP, z, ?_, hxz, hxy, hzy⟩
      by_contra hzP
      have hzQ : z ∈ Q := ((Set.mem_union z P Q).mp hzPQ).resolve_left hzP
      exact Set.disjoint_left.mp hdisj ⟨x, hxP, hxy⟩ ⟨z, ⟨hzQ, hzP⟩, hzy⟩
    · have hxQ : x ∈ Q := ((Set.mem_union x P Q).mp hxPQ).resolve_left hxP
      by_cases hzP : z ∈ P
      · exact False.elim (Set.disjoint_left.mp hdisj ⟨z, hzP, hzy⟩ ⟨x, ⟨hxQ, hxP⟩, hxy⟩)
      · have hzQ : z ∈ Q := ((Set.mem_union z P Q).mp hzPQ).resolve_left hzP
        exact False.elim (hxz (hQ hxQ hzQ (hxy.trans hzy.symm)))
  · rintro y ⟨x, hxP, z, hzP, hxz, hxy, hzy⟩
    refine ⟨x, ?_, z, ?_, hxz, hxy, hzy⟩
    · rw [← hPQ]
      exact Or.inl hxP
    · rw [← hPQ]
      exact Or.inl hzP
