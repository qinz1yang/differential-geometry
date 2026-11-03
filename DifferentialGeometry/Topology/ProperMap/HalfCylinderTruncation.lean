module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

set_option autoImplicit false

open Set Function Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem isCompact_union_halfCylinderTruncations {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i, TopologicalSpace (S i)]
    [∀ i, CompactSpace (S i)] {K : Set X} (hK : IsCompact K)
    {h : ∀ i, S i × ℝ → X}
    (hproper : ∀ i, IsProperMap (fun p : {q : S i × ℝ // 0 ≤ q.2} => h i p.1))
    (t : ι → ℝ) :
    IsCompact (K ∪ ⋃ i, h i '' (univ ×ˢ Icc (0 : ℝ) (t i))) := by
  let A : ∀ i, Set X := fun i => h i '' (univ ×ˢ Icc (0 : ℝ) (t i))
  have hAcompact : ∀ i, IsCompact (A i) := by
    intro i
    let c : S i × Icc (0 : ℝ) (t i) → {q : S i × ℝ // 0 ≤ q.2} :=
      fun p => ⟨(p.1, p.2.1), p.2.2.1⟩
    have hc : Continuous c := by
      exact Continuous.subtype_mk
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        (fun p => p.2.2.1)
    let g : S i × Icc (0 : ℝ) (t i) → X := fun p => h i (c p).1
    have hg : Continuous g := (hproper i).continuous.comp hc
    have hrange : range g = A i := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨(p.1, p.2.1), ⟨mem_univ p.1, p.2.2⟩, rfl⟩
      · rintro ⟨⟨s, u⟩, hu, rfl⟩
        exact ⟨(s, ⟨u, hu.2⟩), rfl⟩
    rw [← hrange]
    exact isCompact_range hg
  exact hK.union (isCompact_iUnion hAcompact)

theorem isCompact_union_halfCylinderTruncation {X : Type*} [TopologicalSpace X] [T2Space X]
    {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i, TopologicalSpace (S i)]
    [∀ i, CompactSpace (S i)] {C K : Set X} (hC : IsClopen C) (hK : IsCompact K)
    {h : ∀ i, S i × ℝ → X}
    (hproper : ∀ i, IsProperMap (fun p : {q : S i × ℝ // 0 ≤ q.2} => h i p.1))
    (hinj : ∀ i, Set.InjOn (h i) (univ ×ˢ Ici (0 : ℝ)))
    (hdisj : Pairwise fun i j =>
      Disjoint (range fun p : {q : S i × ℝ // 0 ≤ q.2} => h i p.1)
        (range fun p : {q : S j × ℝ // 0 ≤ q.2} => h j p.1))
    (hmeet : ∀ i, (range fun p : {q : S i × ℝ // 0 ≤ q.2} => h i p.1) ∩ K =
      range fun s : S i => h i (s, 0))
    (hcover : C = K ∪ ⋃ i, range fun p : {q : S i × ℝ // 0 ≤ q.2} => h i p.1)
    (t : ι → ℝ) (ht : ∀ i, 0 < t i) :
    IsCompact (K ∪ ⋃ i, h i '' (univ ×ˢ Icc (0 : ℝ) (t i))) ∧
      frontier (K ∪ ⋃ i, h i '' (univ ×ˢ Icc (0 : ℝ) (t i))) ⊆
        ⋃ i, h i '' (univ ×ˢ ({t i} : Set ℝ)) := by
  let H : ∀ i, Set X := fun i => range fun p : {q : S i × ℝ // 0 ≤ q.2} => h i p.1
  let A : ∀ i, Set X := fun i => h i '' (univ ×ˢ Icc (0 : ℝ) (t i))
  let B : ∀ i, Set X := fun i => h i '' (univ ×ˢ Ici (t i))
  let D : ∀ i, Set X := fun i => h i '' (univ ×ˢ ({t i} : Set ℝ))
  let T : Set X := K ∪ ⋃ i, A i
  have hTcompact : IsCompact T := isCompact_union_halfCylinderTruncations hK hproper t
  have hAsubH : ∀ i, A i ⊆ H i := by
    intro i x hx
    rcases hx with ⟨⟨s, u⟩, hu, rfl⟩
    exact ⟨⟨(s, u), hu.2.1⟩, rfl⟩
  have hTsubC : T ⊆ C := by
    intro x hx
    rw [hcover]
    rcases hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨i, hAsubH i hxi⟩)
  have hBsubH : ∀ i, B i ⊆ H i := by
    intro i x hx
    rcases hx with ⟨⟨s, u⟩, hu, rfl⟩
    exact ⟨⟨(s, u), (ht i).le.trans hu.2⟩, rfl⟩
  have hBclosed : ∀ i, IsClosed (B i) := by
    intro i
    have heq : B i = (fun p : {q : S i × ℝ // 0 ≤ q.2} => h i p.1) ''
        {p | t i ≤ p.1.2} := by
      ext x
      constructor
      · rintro ⟨⟨s, u⟩, hu, rfl⟩
        exact ⟨⟨(s, u), (ht i).le.trans hu.2⟩, hu.2, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.1, ⟨mem_univ p.1.1, hp⟩, rfl⟩
    rw [heq]
    exact (hproper i).isClosedMap _
      (isClosed_le continuous_const continuous_subtype_val.snd)
  refine ⟨hTcompact, ?_⟩
  intro x hx
  by_contra hxS
  have hnotB : x ∉ ⋃ i, B i := by
    intro hxB
    have hxT : x ∈ T := hTcompact.isClosed.frontier_subset hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxB
    rcases hxT with hxK | hxA
    · have hxH : x ∈ H i := hBsubH i hxi
      have hxbase : x ∈ range fun s : S i => h i (s, 0) := by
        rw [← hmeet i]
        exact ⟨hxH, hxK⟩
      obtain ⟨s, hs⟩ := hxbase
      obtain ⟨⟨q, u⟩, hu, hqu⟩ := hxi
      have hp : (s, (0 : ℝ)) ∈ univ ×ˢ Ici (0 : ℝ) := ⟨mem_univ s, by norm_num⟩
      have hq : (q, u) ∈ univ ×ˢ Ici (0 : ℝ) :=
        ⟨mem_univ q, (ht i).le.trans hu.2⟩
      have hEq : (s, (0 : ℝ)) = (q, u) := hinj i hp hq (hs.trans hqu.symm)
      have h0u : (0 : ℝ) = u := by simpa using congrArg Prod.snd hEq
      have htu : t i ≤ 0 := by simpa [h0u] using hu.2
      linarith [ht i]
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp hxA
      by_cases hji : j = i
      · subst j
        obtain ⟨⟨s, u⟩, hu, hsu⟩ := hxj
        obtain ⟨⟨q, v⟩, hv, hqv⟩ := hxi
        have hp : (s, u) ∈ univ ×ˢ Ici (0 : ℝ) := ⟨mem_univ s, hu.2.1⟩
        have hq : (q, v) ∈ univ ×ˢ Ici (0 : ℝ) :=
          ⟨mem_univ q, (ht i).le.trans hv.2⟩
        have hEq : (s, u) = (q, v) := hinj i hp hq (hsu.trans hqv.symm)
        have huv : u = v := congrArg Prod.snd hEq
        have hut : u = t i := le_antisymm (by simpa [huv] using hu.2.2)
          (by simpa [huv] using hv.2)
        have huD : u ∈ ({t i} : Set ℝ) := by simp [hut]
        have hD : x ∈ D i := ⟨(s, u), ⟨mem_univ s, huD⟩, hsu⟩
        exact hxS (mem_iUnion.mpr ⟨i, hD⟩)
      · exact (Set.disjoint_left.mp (hdisj hji) (hAsubH j hxj) (hBsubH i hxi)).elim
  have hxnotB := hnotB
  have hxT : x ∈ T := hTcompact.isClosed.frontier_subset hx
  have hxC : x ∈ C := hTsubC hxT
  let W : Set X := C ∩ (⋃ i, B i)ᶜ
  have hWopen : IsOpen W := hC.isOpen.inter (isClosed_iUnion_of_finite hBclosed).isOpen_compl
  have hxW : x ∈ W := ⟨hxC, hxnotB⟩
  have hWsubT : W ⊆ T := by
    intro y hy
    have hyC : y ∈ C := hy.1
    have hyNotB : y ∉ ⋃ i, B i := hy.2
    rw [hcover] at hyC
    rcases hyC with hyK | hyA
    · exact Or.inl hyK
    · obtain ⟨i, hyi⟩ := mem_iUnion.mp hyA
      obtain ⟨p, rfl⟩ := hyi
      have hp0 : 0 ≤ p.1.2 := p.2
      have hut : p.1.2 ≤ t i := by
        by_contra hle
        exact hyNotB (mem_iUnion.mpr ⟨i,
          ⟨p.1, ⟨mem_univ p.1.1, le_of_lt (lt_of_not_ge hle)⟩, rfl⟩⟩)
      exact Or.inr (mem_iUnion.mpr ⟨i,
        ⟨p.1, ⟨mem_univ p.1.1, hp0, hut⟩, rfl⟩⟩)
  have hxint : x ∈ interior T := mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hWopen.mem_nhds hxW) hWsubT)
  exact hx.2 hxint

end DifferentialGeometry.Topology
