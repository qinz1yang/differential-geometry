module

public import Mathlib.Topology.Connected.Clopen
public import DifferentialGeometry.Topology.Frontier
public import DifferentialGeometry.Topology.Connected.InteriorUnion

@[expose] public section

namespace DifferentialGeometry.Topology

open Set

theorem subset_interior_of_isPreconnected_of_disjoint_frontier
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsPreconnected A) (hdisj : Disjoint A (frontier B))
    (hmeet : (A ∩ interior B).Nonempty) : A ⊆ interior B := by
  apply hA.subset_of_closure_inter_subset isOpen_interior hmeet
  intro x hx
  by_contra hxi
  exact (Set.disjoint_left.mp hdisj hx.2)
    ⟨closure_mono interior_subset hx.1, hxi⟩

theorem eq_of_closure_interior_eq_of_disjoint_interior_frontier
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : closure (interior A) = A) (hB : closure (interior B) = B)
    (hcA : IsPreconnected (interior A)) (hcB : IsPreconnected (interior B))
    (hdAB : Disjoint (interior A) (frontier B))
    (hdBA : Disjoint (interior B) (frontier A))
    (hmeet : (interior A ∩ interior B).Nonempty) : A = B := by
  have hAB := subset_interior_of_isPreconnected_of_disjoint_frontier hcA hdAB hmeet
  have hBA := subset_interior_of_isPreconnected_of_disjoint_frontier hcB hdBA
    (inter_comm (interior A) (interior B) ▸ hmeet)
  rw [← hA, ← hB, subset_antisymm hAB hBA]

theorem eq_of_frontier_eq_of_closure_interior_eq
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : closure (interior A) = A) (hB : closure (interior B) = B)
    (hcA : IsPreconnected (interior A)) (hcB : IsPreconnected (interior B))
    (hfrontier : frontier A = frontier B)
    (hmeet : (interior A ∩ interior B).Nonempty) : A = B := by
  have hAB : interior A ⊆ interior B :=
    subset_interior_of_isPreconnected_of_disjoint_frontier hcA
      (hfrontier ▸ disjoint_interior_frontier) hmeet
  have hBA : interior B ⊆ interior A :=
    subset_interior_of_isPreconnected_of_disjoint_frontier hcB
      (hfrontier.symm ▸ disjoint_interior_frontier)
      (inter_comm (interior A) (interior B) ▸ hmeet)
  rw [← hA, ← hB, subset_antisymm hAB hBA]

theorem inter_union_frontier_nonempty_of_subset_union_interior
    {X : Type*} [TopologicalSpace X] {P S T U : Set X}
    (hP : IsPreconnected P) (hout : (P \ U).Nonempty)
    (hmeet : (P ∩ S).Nonempty) (hS : S ⊆ T ∪ interior U) :
    (P ∩ (T ∪ frontier U)).Nonempty := by
  obtain ⟨x, hxP, hxS⟩ := hmeet
  rcases hS hxS with hxT | hxU
  · exact ⟨x, hxP, Or.inl hxT⟩
  · by_contra h
    have hdisj : Disjoint P (frontier U) := Set.disjoint_left.mpr
      (fun y hyP hyU => h ⟨y, hyP, Or.inr hyU⟩)
    have hsub := subset_interior_of_isPreconnected_of_disjoint_frontier hP hdisj
      ⟨x, hxP, hxU⟩
    obtain ⟨y, hyP, hyU⟩ := hout
    exact hyU (interior_subset (hsub hyP))

theorem frontier_union_eq_iUnion_of_isPreconnected
    {X ι : Type*} [TopologicalSpace X] {A B : Set X} (F : ι → Set X)
    (hF : ∀ i, IsPreconnected (F i)) (hfront : frontier A = ⋃ i, F i)
    (hB : frontier B ⊆ interior A) :
    frontier (A ∪ B) = ⋃ i ∈ {i | Disjoint (F i) (closure B)}, F i := by
  rw [frontier_union_eq_sdiff_closure_of_frontier_subset_interior hB]
  have hsub (i : ι) : F i ⊆ frontier A := by
    rw [hfront]
    exact subset_iUnion F i
  have havoid (i : ι) : Disjoint (F i) (frontier B) :=
    Set.disjoint_left.mpr (fun x hxi hxB ↦ (hsub i hxi).2 (hB hxB))
  ext x
  constructor
  · rintro ⟨hxA, hxB⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hfront ▸ hxA)
    have hdisjoint : Disjoint (F i) (closure B) := by
      apply Set.disjoint_left.mpr
      intro y hyi hyB
      have hyint : y ∈ interior B := by
        by_contra hy
        exact Set.disjoint_left.mp (havoid i) hyi ⟨hyB, hy⟩
      have hin := subset_interior_of_isPreconnected_of_disjoint_frontier
        (hF i) (havoid i) ⟨y, hyi, hyint⟩
      exact hxB (interior_subset_closure (hin hxi))
    exact mem_iUnion₂.mpr ⟨i, hdisjoint, hxi⟩
  · intro hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact ⟨hsub i hxi, fun hxB ↦ Set.disjoint_left.mp hi hxi hxB⟩

theorem frontier_union_eq_iUnion_of_isClosed_of_isPreconnected
    {X ι : Type*} [TopologicalSpace X] {A B : Set X} (F : ι → Set X)
    (hF : ∀ i, IsPreconnected (F i)) (hfront : frontier A = ⋃ i, F i)
    (hclosed : IsClosed B) (hB : frontier B ⊆ interior A) :
    frontier (A ∪ B) = ⋃ i ∈ {i | Disjoint (F i) B}, F i := by
  rw [frontier_union_eq_iUnion_of_isPreconnected F hF hfront hB, hclosed.closure_eq]

theorem eq_of_isOpen_isPreconnected_of_frontier_eq
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hcA : IsPreconnected A) (hcB : IsPreconnected B)
    (hF : frontier A = frontier B) (hAB : (A ∩ B).Nonempty) : A = B := by
  have hdisA : Disjoint A (frontier B) := by
    rw [← hF]
    simpa only [hA.interior_eq] using (disjoint_interior_frontier (s := A))
  have hdisB : Disjoint B (frontier A) := by
    rw [hF]
    simpa only [hB.interior_eq] using (disjoint_interior_frontier (s := B))
  have hAB' : (A ∩ interior B).Nonempty := by
    simpa only [hB.interior_eq] using hAB
  have hBA' : (B ∩ interior A).Nonempty := by
    simpa only [inter_comm, hA.interior_eq] using hAB
  have hsubA : A ⊆ B := by
    simpa only [hB.interior_eq] using
      subset_interior_of_isPreconnected_of_disjoint_frontier hcA hdisA hAB'
  have hsubB : B ⊆ A := by
    simpa only [hA.interior_eq] using
      subset_interior_of_isPreconnected_of_disjoint_frontier hcB hdisB hBA'
  exact subset_antisymm hsubA hsubB

theorem isCompact_closure_of_incident_compact_filling
    {X : Type*} [TopologicalSpace X] [T2Space X] {W K C : Set X}
    (hK : IsCompact K) (hC : IsPreconnected C) (hCW : C ⊆ Wᶜ)
    (hfront : frontier K ⊆ W)
    (hmeet : (closure C ∩ interior (W ∪ K)).Nonempty) : IsCompact (closure C) := by
  obtain ⟨x, hxC, hxU⟩ := hmeet
  obtain ⟨z, hzU, hzC⟩ := mem_closure_iff.mp hxC _ isOpen_interior hxU
  have hzK : z ∈ K := (interior_subset hzU).resolve_left (hCW hzC)
  have havoid : Disjoint C (frontier K) := Set.disjoint_left.mpr
    (fun y hyC hyK => hCW hyC (hfront hyK))
  have hzint : z ∈ interior K := by
    by_contra h
    exact Set.disjoint_left.mp havoid hzC ⟨subset_closure hzK, h⟩
  have hsub := subset_interior_of_isPreconnected_of_disjoint_frontier
    hC havoid ⟨z, hzC, hzint⟩
  exact hK.of_isClosed_subset isClosed_closure
    ((closure_mono (hsub.trans interior_subset)).trans_eq hK.isClosed.closure_eq)

variable {X : Type*} [TopologicalSpace X]

theorem isClopen_preimage_of_frontier_union_subset
    {K W C S : Set X} (hK : IsClosed K) (hS : IsClosed S)
    (hKS : Disjoint K S) (hfront : frontier (W ∪ K) ⊆ S)
    (hcore : W ∩ C ⊆ K ∪ S) :
    IsClopen ((Subtype.val : C → X) ⁻¹' K) := by
  refine ⟨hK.preimage continuous_subtype_val, ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxnot : x.val ∉ S := disjoint_left.mp hKS hx
  have hxfront : x.val ∉ frontier (W ∪ K) := fun h => hxnot (hfront h)
  have hxint : x.val ∈ interior (W ∪ K) :=
    (mem_interior_iff_notMem_frontier (show x.val ∈ W ∪ K from Or.inr hx)).mpr hxfront
  have hU : IsOpen (interior (W ∪ K) \ S) := isOpen_interior.sdiff hS
  apply Filter.mem_of_superset
    ((hU.preimage continuous_subtype_val).mem_nhds (show x.val ∈ interior (W ∪ K) \ S from
      ⟨hxint,hxnot⟩))
  intro y hy
  rcases interior_subset hy.1 with hyW | hyK
  · exact (hcore ⟨hyW,y.property⟩).resolve_right hy.2
  · exact hyK

theorem connectedComponent_eq_preimage_of_frontier_union_subset
    {K W C S : Set X} (hK : IsClosed K) (hconn : IsPreconnected K)
    (hKC : K ⊆ C) (hS : IsClosed S) (hKS : Disjoint K S)
    (hfront : frontier (W ∪ K) ⊆ S) (hcore : W ∩ C ⊆ K ∪ S)
    (x : C) (hx : x.val ∈ K) :
    connectedComponent x = (Subtype.val : C → X) ⁻¹' K := by
  have hcl := isClopen_preimage_of_frontier_union_subset hK hS hKS hfront hcore
  have hpre : IsPreconnected ((Subtype.val : C → X) ⁻¹' K) := by
    apply _root_.Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rwa [Subtype.image_preimage_coe, inter_eq_right.mpr hKC]
  exact Subset.antisymm (hcl.connectedComponent_subset hx) (hpre.subset_connectedComponent hx)

end DifferentialGeometry.Topology

open Set

theorem IsPreconnected.subset_interior_or_disjoint
    {X : Type*} [TopologicalSpace X] {A F : Set X}
    (hA : IsPreconnected A) (hfr : Disjoint A (frontier F)) :
    A ⊆ interior F ∨ Disjoint A F := by
  by_cases hne : (A ∩ F).Nonempty
  · left
    have hmeet : (A ∩ interior F).Nonempty := by
      obtain ⟨x, hxA, hxF⟩ := hne
      exact ⟨x, hxA, (mem_interior_iff_notMem_frontier hxF).mpr
        (fun hxfr => Set.disjoint_left.mp hfr hxA hxfr)⟩
    exact DifferentialGeometry.Topology.subset_interior_of_isPreconnected_of_disjoint_frontier
      hA hfr hmeet
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)

theorem IsPreconnected.exists_mem_interior_inter_of_frontier_subset
    {X : Type*} [TopologicalSpace X] {N P T : Set X}
    (hN : IsPreconnected N) (hP : IsClosed P) (hT : IsOpen T)
    (htrace : N ∩ frontier P ⊆ T) (hin : (N ∩ interior P).Nonempty)
    (hout : (N \ P).Nonempty) : (N ∩ T ∩ interior P).Nonempty := by
  by_contra hne
  have hcover : N ⊆ interior P ∪ (Pᶜ ∪ T) := by
    intro x hxN
    by_cases hxP : x ∈ P
    · by_cases hxI : x ∈ interior P
      · exact Or.inl hxI
      · exact Or.inr (Or.inr (htrace ⟨hxN, by rw [hP.frontier_eq]; exact ⟨hxP, hxI⟩⟩))
    · exact Or.inr (Or.inl hxP)
  obtain ⟨y, hyN, hyP⟩ := hout
  obtain ⟨x, hxN, hxP, hx⟩ := hN (interior P) (Pᶜ ∪ T) isOpen_interior
    (hP.isOpen_compl.union hT) hcover hin ⟨y, hyN, Or.inl hyP⟩
  rcases hx with hx | hx
  · exact hx (interior_subset hxP)
  · exact hne ⟨x, ⟨hxN, hx⟩, hxP⟩

namespace DifferentialGeometry.Topology

open Function

variable {X : Type*} [TopologicalSpace X]

theorem disjoint_iUnion_frontier_interior {ι : Type*} [Finite ι] (P : ι → Set X)
    (hcl : ∀ i, IsClosed (P i)) (hd : Pairwise (Disjoint on P)) :
    Disjoint (⋃ i, frontier (P i)) (interior (⋃ i, P i)) := by
  rw [Set.disjoint_left]
  intro x hx hxA
  obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
  have hxPj : x ∈ P j := (hcl j).frontier_subset hxj
  set U : Set X := interior (⋃ i, P i) ∩ (⋃ i ∈ ({j}ᶜ : Set ι), P i)ᶜ with hU
  have hcl' : IsClosed (⋃ i ∈ ({j}ᶜ : Set ι), P i) :=
    (Set.toFinite _).isClosed_biUnion fun i _ => hcl i
  have hUo : IsOpen U := isOpen_interior.inter hcl'.isOpen_compl
  have hxU : x ∈ U := by
    refine ⟨hxA, ?_⟩
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    intro i hi hxi
    exact Set.disjoint_left.mp (hd (Ne.symm hi)) hxPj hxi
  have hUP : U ⊆ P j := by
    intro y ⟨hyA, hyo⟩
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (interior_subset hyA)
    by_contra hyj
    have hij : i ≠ j := fun h => hyj (h ▸ hyi)
    exact hyo (mem_biUnion (show i ∈ ({j}ᶜ : Set ι) from hij) hyi)
  exact hxj.2 (interior_maximal hUP hUo hxU)

theorem frontier_iUnion_subset_of_finite {ι : Type*} [Finite ι] (P : ι → Set X) :
    frontier (⋃ i, P i) ⊆ ⋃ i, frontier (P i) := by
  intro x ⟨hxc, hxi⟩
  rw [closure_iUnion_of_finite] at hxc
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxc
  refine mem_iUnion.mpr ⟨i, hi, fun hint => hxi ?_⟩
  exact interior_mono (subset_iUnion P i) hint

theorem mem_interior_of_isPreconnected {A F Z : Set X} (hZ : IsPreconnected Z)
    (hfr : frontier A ⊆ F) (hFA : Disjoint F (interior A))
    (hsat : (Z ∩ F).Nonempty → Z ⊆ F) {p q : X} (hp : p ∈ Z) (hq : q ∈ Z)
    (hqA : q ∈ interior A) : p ∈ interior A := by
  have hZF : ¬ (Z ∩ F).Nonempty := fun h => Set.disjoint_left.mp hFA (hsat h hq) hqA
  have hcover : Z ⊆ interior A ∪ (closure A)ᶜ := by
    intro x hx
    by_cases hxi : x ∈ interior A
    · exact Or.inl hxi
    · refine Or.inr fun hxc => hZF ⟨x, hx, hfr ⟨hxc, hxi⟩⟩
  have hdisj : Disjoint (interior A) (closure A)ᶜ :=
    Set.disjoint_left.mpr fun x hx hxc => hxc (interior_subset.trans subset_closure hx)
  exact hZ.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl hdisj hcover
    ⟨q, hq, hqA⟩ hp

theorem frontier_compl_interior_iUnion {ι : Type*} [Finite ι] {P : ι → Set X}
    {F : ι → Set X} (hc : ∀ i, IsClosed (P i))
    (hd : Pairwise (Disjoint on P)) (hF : ∀ i, frontier (P i) = F i)
    (hreg : ∀ i, F i ⊆ closure (interior (P i))) :
    frontier (interior (⋃ i, P i))ᶜ = ⋃ i, F i := by
  have hcl : ∀ i, closure (interior (P i)) = P i := fun i =>
    Subset.antisymm (closure_minimal interior_subset (hc i)) (by
      intro x hx
      by_cases hxi : x ∈ interior (P i)
      · exact subset_closure hxi
      · exact hreg i (hF i ▸ ((hc i).frontier_eq ▸ ⟨hx, hxi⟩)))
  rw [frontier_compl, isOpen_interior.frontier_eq, interior_iUnion_of_disjoint_closed hc hd,
    closure_iUnion_of_finite]
  simp_rw [hcl]
  ext x
  simp only [Set.mem_sdiff, mem_iUnion, not_exists]
  constructor
  · rintro ⟨⟨i, hi⟩, hn⟩
    exact ⟨i, hF i ▸ (hc i).frontier_eq ▸ ⟨hi, hn i⟩⟩
  · rintro ⟨i, hi⟩
    rw [← hF i, (hc i).frontier_eq] at hi
    refine ⟨⟨i, hi.1⟩, fun j hj => ?_⟩
    by_cases hji : j = i
    · exact hi.2 (hji ▸ hj)
    · exact Set.disjoint_left.mp (hd hji) (interior_subset hj) hi.1

theorem preconnected_meets_frontier {S C : Set X}
    (hS : IsPreconnected S) {a b : X} (haS : a ∈ S) (hbS : b ∈ S) (ha : a ∈ interior C)
    (hb : b ∉ closure C) : ∃ x ∈ S, x ∈ frontier C := by
  by_contra h
  push Not at h
  have hsub : S ⊆ interior C ∪ (closure C)ᶜ := fun x hx => by
    by_cases hxi : x ∈ interior C
    · exact Or.inl hxi
    · exact Or.inr fun hxc => h x hx ⟨hxc, hxi⟩
  obtain ⟨x, -, hx1, hx2⟩ := hS _ _ isOpen_interior isClosed_closure.isOpen_compl hsub
    ⟨a, haS, ha⟩ ⟨b, hbS, hb⟩
  exact hx2 (interior_subset.trans subset_closure hx1)

end DifferentialGeometry.Topology
