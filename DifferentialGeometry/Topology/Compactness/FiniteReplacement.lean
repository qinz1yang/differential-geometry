module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

namespace Set

theorem eq_iUnion_replacement_of_local_eq {X ι : Type*}
    (D E : Set X) (N K U A : ι → Set X)
    (hNK : ∀ i, N i ⊆ K i) (hKU : ∀ i, K i ⊆ U i)
    (hlocal : ∀ i, ∀ p ∈ U i, p ∈ E ↔ p ∈ A i)
    (hraw : ∀ i, ∀ p ∈ U i \ N i, p ∈ A i ↔ p ∈ D)
    (houtside : ∀ p ∉ ⋃ i, U i, p ∈ E ↔ p ∈ D) :
    E = (D \ ⋃ i, N i) ∪ ⋃ i, K i ∩ A i := by
  have haway (p : X) (hp : p ∉ ⋃ i, N i) : p ∈ E ↔ p ∈ D := by
    by_cases hpU : p ∈ ⋃ i, U i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hpU
      exact (hlocal i p hi).trans (hraw i p ⟨hi, fun h => hp (mem_iUnion.mpr ⟨i, h⟩)⟩)
    · exact houtside p hpU
  ext p
  constructor
  · intro hp
    by_cases hpN : p ∈ ⋃ i, N i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hpN
      exact Or.inr (mem_iUnion.mpr ⟨i, hNK i hi, (hlocal i p (hKU i (hNK i hi))).mp hp⟩)
    · exact Or.inl ⟨(haway p hpN).mp hp, hpN⟩
  · rintro (hp | hp)
    · exact (haway p hp.2).mpr hp.1
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact (hlocal i p (hKU i hi.1)).mpr hi.2

theorem isCompact_finite_disjoint_replacement
    {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {D : Set X} {U N K A : ι → Set X} (hD : IsCompact D)
    (hN : ∀ i, IsOpen (N i)) (hK : ∀ i, IsCompact (K i))
    (hA : ∀ i, IsClosed (A i)) (hNK : ∀ i, N i ⊆ K i)
    (hKU : ∀ i, K i ⊆ U i) (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    (heq : ∀ i, ∀ p ∈ U i \ N i, p ∈ A i ↔ p ∈ D) :
    let D' := (D \ ⋃ i, N i) ∪ ⋃ i, K i ∩ A i
    IsCompact D' ∧
      (∀ i, ∀ p ∈ U i, p ∈ D' ↔ p ∈ A i) ∧
      (∀ p ∉ ⋃ i, K i, p ∈ D' ↔ p ∈ D) := by
  have houtside (i : ι) {p : X} (hp : p ∈ U i) :
      ∀ j, j ≠ i → p ∉ U j := by
    intro j hji hpj
    exact Set.disjoint_left.mp (hdisj hji) hpj hp
  refine ⟨(hD.diff (isOpen_iUnion hN)).union
    (isCompact_iUnion fun i => (hK i).inter_right (hA i)), ?_, ?_⟩
  · intro i p hp
    constructor
    · rintro (⟨hpD, hpN⟩ | hpK)
      · exact (heq i p ⟨hp, fun h => hpN (Set.mem_iUnion.mpr ⟨i, h⟩)⟩).mpr hpD
      · obtain ⟨j, hpj, hpa⟩ := Set.mem_iUnion.mp hpK
        by_cases hji : j = i
        · exact hji ▸ hpa
        · exact False.elim (houtside i hp j hji (hKU j hpj))
    · intro hpA
      by_cases hpN : p ∈ N i
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hNK i hpN, hpA⟩)
      · refine Or.inl ⟨(heq i p ⟨hp, hpN⟩).mp hpA, ?_⟩
        intro hpall
        obtain ⟨j, hpj⟩ := Set.mem_iUnion.mp hpall
        by_cases hji : j = i
        · exact hpN (hji ▸ hpj)
        · exact houtside i hp j hji (hKU j (hNK j hpj))
  · intro p hp
    constructor
    · rintro (⟨hpD, _⟩ | hpK)
      · exact hpD
      · obtain ⟨i, hpi, _⟩ := Set.mem_iUnion.mp hpK
        exact False.elim (hp (Set.mem_iUnion.mpr ⟨i, hpi⟩))
    · intro hpD
      refine Or.inl ⟨hpD, ?_⟩
      intro hpN
      obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hpN
      exact hp (Set.mem_iUnion.mpr ⟨i, hNK i hpi⟩)

theorem exists_pairwise_disjoint_open_neighborhoods
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    (f : ι → X) (hf : Function.Injective f) (O : ι → Set X)
    (hO : ∀ i, IsOpen (O i)) (hfO : ∀ i, f i ∈ O i) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ f i ∈ U i ∧ U i ⊆ O i) ∧
      Pairwise fun i j => Disjoint (U i) (U j) := by
  obtain ⟨V, hV, hdisj⟩ := (Set.finite_range f).t2_separation
  refine ⟨fun i => V (f i) ∩ O i, fun i =>
    ⟨(hV (f i)).2.inter (hO i), ⟨(hV (f i)).1, hfO i⟩, Set.inter_subset_right⟩, ?_⟩
  intro i j hij
  exact (hdisj (Set.mem_range_self i) (Set.mem_range_self j)
    (fun he => hij (hf he))).mono Set.inter_subset_left Set.inter_subset_left

theorem indexed_replacement_eq_subtype_of_inactive
    {X ι : Type*} (D : Set X) (N K A : ι → Set X) (active : ι → Prop)
    (hNK : ∀ i, N i ⊆ K i) (hdisj : Pairwise fun i j => Disjoint (K i) (K j))
    (hinactive : ∀ i, ¬active i → ∀ x ∈ K i, x ∈ A i ↔ x ∈ D) :
    (D \ ⋃ i, N i) ∪ ⋃ i, K i ∩ A i =
      (D \ ⋃ i : {i // active i}, N i) ∪ ⋃ i : {i // active i}, K i ∩ A i := by
  classical
  ext x
  have hdisjoint (i j : ι) (hij : i ≠ j) (hi : x ∈ K i) (hj : x ∈ K j) : False :=
    Set.disjoint_left.mp (hdisj hij) hi hj
  constructor
  · rintro (⟨hxD, hxN⟩ | hxA)
    · refine Or.inl ⟨hxD, ?_⟩
      intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hxN (mem_iUnion.mpr ⟨i, hi⟩)
    · obtain ⟨i, hiK, hiA⟩ := mem_iUnion.mp hxA
      by_cases hi : active i
      · exact Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hiK, hiA⟩)
      · refine Or.inl ⟨(hinactive i hi x hiK).mp hiA, ?_⟩
        intro hx
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact hdisjoint i j (fun h => hi (h.symm ▸ j.property)) hiK (hNK j hj)
  · rintro (⟨hxD, hxN⟩ | hxA)
    · by_cases hx : x ∈ ⋃ i, N i
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        have hnactive : ¬active i := fun h => hxN (mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩)
        exact Or.inr (mem_iUnion.mpr
          ⟨i, hNK i hi, (hinactive i hnactive x (hNK i hi)).mpr hxD⟩)
      · exact Or.inl ⟨hxD, hx⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxA
      exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)

theorem isCompact_replacement_of_local_eq {X : Type*} [TopologicalSpace X]
    {D N K R : Set X} (hD : IsCompact D) (hN : IsOpen N) (hK : IsCompact K)
    (hR : IsClosed R) (hNK : N ⊆ K)
    (heq : ∀ p, p ∈ K → p ∉ N → (p ∈ R ↔ p ∈ D)) :
    IsCompact ((D \ N) ∪ (K ∩ R)) ∧
      (∀ p, p ∈ N → (p ∈ (D \ N) ∪ (K ∩ R) ↔ p ∈ R)) ∧
      (∀ p, p ∉ N → (p ∈ (D \ N) ∪ (K ∩ R) ↔ p ∈ D)) := by
  refine ⟨(hD.diff hN).union (hK.inter_right hR), ?_, ?_⟩
  · intro p hp
    constructor
    · rintro (⟨_, hn⟩ | ⟨_, hr⟩)
      · exact False.elim (hn hp)
      · exact hr
    · intro hr
      exact Or.inr ⟨hNK hp, hr⟩
  · intro p hp
    constructor
    · rintro (⟨hd, _⟩ | ⟨hk, hr⟩)
      · exact hd
      · exact (heq p hk hp).mp hr
    · intro hd
      exact Or.inl ⟨hd, hp⟩

theorem exists_pairwise_disjoint_open_neighborhoods_avoiding_compacts
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    (x : ι → X) (hx : Function.Injective x) (K O : ι → Set X)
    (hK : ∀ i, IsCompact (K i)) (hxK : ∀ i j, i ≠ j → x i ∉ K j)
    (hO : ∀ i, IsOpen (O i)) (hxO : ∀ i, x i ∈ O i) :
    ∃ U : ι → Set X,
      (∀ i, IsOpen (U i) ∧ x i ∈ U i ∧ U i ⊆ O i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      ∀ i j, i ≠ j → Disjoint (U i) (K j) := by
  classical
  obtain ⟨A, hA, hAdisj⟩ := (Set.finite_range x).t2_separation
  have hsep (i : ι) : ∃ W : Set X, IsOpen W ∧ x i ∈ W ∧
      Disjoint W (⋃ j : {j : ι // j ≠ i}, K j) := by
    have hC : IsCompact (⋃ j : {j : ι // j ≠ i}, K j) :=
      isCompact_iUnion fun j => hK j
    have hxi : x i ∉ ⋃ j : {j : ι // j ≠ i}, K j := by
      intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact hxK i j j.property.symm hj
    obtain ⟨W, V, hW, hV, hxW, hCV, hWV⟩ :=
      SeparatedNhds.of_isCompact_isCompact isCompact_singleton hC
        (Set.disjoint_singleton_left.mpr hxi)
    exact ⟨W, hW, hxW (mem_singleton _), hWV.mono_right hCV⟩
  let W : ι → Set X := fun i => Classical.choose (hsep i)
  have hW (i) : IsOpen (W i) := (Classical.choose_spec (hsep i)).1
  have hxW (i) : x i ∈ W i := (Classical.choose_spec (hsep i)).2.1
  have hWK (i) : Disjoint (W i) (⋃ j : {j : ι // j ≠ i}, K j) :=
    (Classical.choose_spec (hsep i)).2.2
  refine ⟨fun i => A (x i) ∩ W i ∩ O i, ?_, ?_, ?_⟩
  · intro i
    refine ⟨((hA (x i)).2.inter (hW i)).inter (hO i), ?_, inter_subset_right⟩
    exact ⟨⟨(hA (x i)).1, by simpa using hxW i⟩, hxO i⟩
  · intro i j hij
    exact (hAdisj (mem_range_self i) (mem_range_self j)
      (fun he => hij (hx he))).mono
      (inter_subset_left.trans inter_subset_left)
      (inter_subset_left.trans inter_subset_left)
  · intro i j hij
    have hsub : A (x i) ∩ W i ∩ O i ⊆ W i :=
      inter_subset_left.trans inter_subset_right
    exact ((hWK i).mono_left hsub).mono_right
      (subset_iUnion (fun l : {j : ι // j ≠ i} => K l) ⟨j, hij.symm⟩)

end Set
