module

public import DifferentialGeometry.Topology.Connected.FiniteClosedCover

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem existsUnique_subset_of_isConnected_of_finite_closed_partition
    {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsConnected S)
    {C : Set (Set X)} (hC : C.Finite) (hclosed : ∀ T ∈ C, IsClosed T)
    (hdisjoint : C.PairwiseDisjoint id) (hcover : S ⊆ ⋃₀ C) :
    ∃! T, T ∈ C ∧ S ⊆ T := by
  let _ : Finite C := hC.to_subtype
  have hdisj : Pairwise (fun T U : C => Disjoint (T : Set X) U) := by
    intro T U hTU
    exact hdisjoint T.property U.property (fun h => hTU (Subtype.ext h))
  have hcover' : S ⊆ ⋃ T : C, (T : Set X) := by
    intro x hx
    obtain ⟨T, hTC, hxT⟩ := mem_sUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨⟨T, hTC⟩, hxT⟩
  obtain ⟨T, hST, hunique⟩ := hS.exists_unique_subset_of_iUnion_disjoint_closed
    (fun T : C => hclosed T T.property) hdisj hcover'
  refine ⟨T, ⟨T.property, hST⟩, ?_⟩
  intro U hU
  exact congrArg Subtype.val (hunique ⟨U, hU.1⟩ hU.2)

theorem IsPreconnected.subset_piece_or_subset_compl_iUnion {Y : Type*} [TopologicalSpace Y]
    {ι : Type*} [Finite ι] (U Cl : ι → Set Y) (hUo : ∀ i, IsOpen (U i))
    (hUd : Pairwise fun i j => Disjoint (U i) (U j))
    (hCc : ∀ i, IsClosed (Cl i)) (hUC : ∀ i, U i ⊆ Cl i) (X : Set Y)
    (hX : IsPreconnected X) (hne : X.Nonempty)
    (hB : ∀ i, Disjoint X (Cl i \ U i)) :
    (∃ i, X ⊆ U i) ∨ X ⊆ (⋃ i, Cl i)ᶜ := by
  have hV : IsOpen (⋃ i, Cl i)ᶜ := (isClosed_iUnion_of_finite hCc).isOpen_compl
  have hUU : IsOpen (⋃ i, U i) := isOpen_iUnion hUo
  have hdisj : Disjoint (⋃ i, U i) (⋃ i, Cl i)ᶜ := by
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact hx' (Set.mem_iUnion.mpr ⟨i, hUC i hi⟩)
  have hsub : X ⊆ (⋃ i, U i) ∪ (⋃ i, Cl i)ᶜ := by
    intro x hx
    by_cases h : x ∈ ⋃ i, Cl i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      left
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      by_contra hn
      exact Set.disjoint_left.mp (hB i) hx ⟨hi, hn⟩
    · right
      exact h
  rcases hX.subset_or_subset hUU hV hdisj hsub with h | h
  · left
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨i0, hi0⟩ := Set.mem_iUnion.mp (h hx0)
    have hW : IsOpen (⋃ k ∈ {k | k ≠ i0}, U k) := isOpen_biUnion fun k _ => hUo k
    have hd : Disjoint (U i0) (⋃ k ∈ {k | k ≠ i0}, U k) := by
      rw [Set.disjoint_iUnion₂_right]
      intro k hk
      exact hUd (Ne.symm hk)
    have hs2 : X ⊆ U i0 ∪ (⋃ k ∈ {k | k ≠ i0}, U k) := by
      intro x hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (h hx)
      by_cases hk0 : k = i0
      · left
        exact hk0 ▸ hk
      · right
        exact Set.mem_biUnion hk0 hk
    rcases hX.subset_or_subset (hUo i0) hW hd hs2 with h2 | h2
    · exact ⟨i0, h2⟩
    · exact absurd (Set.mem_iUnion₂.mpr (by simpa using h2 hx0))
        (Set.disjoint_left.mp hd hi0)
  · right
    exact h

theorem connectedComponentIn_eq_of_finite_closed_partition
    {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    {S : Set X} {P : ι → Set X}
    (hcover : S = ⋃ i, P i ∩ S)
    (hclosed : ∀ i, IsClosed (P i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i ∩ S) (P j ∩ S))
    (hconn : ∀ i, IsConnected (P i ∩ S))
    (i : ι) {x : X} (hx : x ∈ P i ∩ S) :
    connectedComponentIn S x = P i ∩ S := by
  let T : Set S := (Subtype.val : S → X) ⁻¹' P i
  have hTclosed : IsClosed T := (hclosed i).preimage continuous_subtype_val
  have hother : IsClosed (⋃ j, ⋃ (_ : j ≠ i), P j) :=
    isClosed_iUnion_of_finite fun j =>
      isClosed_iUnion_of_finite fun _ => hclosed j
  have hcomp : Tᶜ = (Subtype.val : S → X) ⁻¹'
      (⋃ j, ⋃ (_ : j ≠ i), P j) := by
    ext q
    constructor
    · intro hqi
      have hqcover : (q : X) ∈ ⋃ j, P j ∩ S := hcover ▸ q.property
      obtain ⟨j, hqj⟩ := mem_iUnion.mp hqcover
      have hji : j ≠ i := by
        intro h
        subst j
        exact hqi hqj.1
      exact mem_iUnion₂.mpr ⟨j, hji, hqj.1⟩
    · intro hq
      obtain ⟨j, hji, hqj⟩ := mem_iUnion₂.mp hq
      intro hqi
      exact disjoint_left.mp (hdisj i j hji.symm)
        ⟨hqi, q.property⟩ ⟨hqj, q.property⟩
  have hTopen : IsOpen T := by
    have hTc : IsClosed Tᶜ := hcomp ▸ hother.preimage continuous_subtype_val
    simpa only [compl_compl] using hTc.isOpen_compl
  have hTclopen : IsClopen T := ⟨hTclosed, hTopen⟩
  have hxS : x ∈ S := hx.2
  have hxT : (⟨x, hxS⟩ : S) ∈ T := hx.1
  have hsubset : connectedComponentIn S x ⊆ P i ∩ S := by
    rw [connectedComponentIn_eq_image hxS]
    rintro y ⟨q, hq, rfl⟩
    exact ⟨hTclopen.connectedComponent_subset hxT hq, q.property⟩
  exact Subset.antisymm hsubset
    ((hconn i).isPreconnected.subset_connectedComponentIn hx inter_subset_right)

end DifferentialGeometry.Topology
