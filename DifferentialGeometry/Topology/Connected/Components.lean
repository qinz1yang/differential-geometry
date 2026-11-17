module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

open Set Function

theorem IsClopen.injective_connectedComponentsMap_subtype_val
    {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsClopen s) :
    Function.Injective (continuous_subtype_val.connectedComponentsMap :
      ConnectedComponents s → ConnectedComponents X) := by
  intro C D hCD
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe D
  change ConnectedComponents.mk x.val = ConnectedComponents.mk y.val at hCD
  rw [ConnectedComponents.coe_eq_coe] at hCD ⊢
  rw [← Set.image_val_inj, ← connectedComponentIn_eq_image x.property,
    ← connectedComponentIn_eq_image y.property, hs.connectedComponentIn_eq x.property,
    hs.connectedComponentIn_eq y.property]
  exact hCD

theorem IsClopen.natCard_connectedComponents_lt
    {X : Type*} [TopologicalSpace X] [Finite (ConnectedComponents X)]
    {s : Set X} (hs : IsClopen s) (hne : sᶜ.Nonempty) :
    Nat.card (ConnectedComponents s) < Nat.card (ConnectedComponents X) := by
  classical
  let f : ConnectedComponents s → ConnectedComponents X :=
    continuous_subtype_val.connectedComponentsMap
  have hf : Function.Injective f := hs.injective_connectedComponentsMap_subtype_val
  let : Finite (ConnectedComponents s) := Finite.of_injective f hf
  let : Fintype (ConnectedComponents s) := Fintype.ofFinite _
  let : Fintype (ConnectedComponents X) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  obtain ⟨x, hx⟩ := hne
  apply Fintype.card_lt_of_injective_of_notMem f hf (b := ConnectedComponents.mk x)
  rintro ⟨C, hC⟩
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
  change ConnectedComponents.mk y.val = ConnectedComponents.mk x at hC
  exact hx (hs.connectedComponent_subset y.property
    (ConnectedComponents.coe_eq_coe'.mp hC.symm))

theorem Topology.IsEmbedding.natCard_connectedComponents_preimage_lt_of_range_inter_eq
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {e : X → Z} {g : Y → Z}
    (he : Topology.IsEmbedding e) (hg : Topology.IsEmbedding g)
    {C : Set Z} (hclosed : IsClosed (range g ∩ C)) {D : Set X} (hD : IsClosed D)
    [Finite (ConnectedComponents (e ⁻¹' C))]
    (hne : (D ∩ e ⁻¹' C).Nonempty)
    (hlevel : range g ∩ C = e '' Dᶜ ∩ C) :
    Nat.card (ConnectedComponents (g ⁻¹' C)) <
      Nat.card (ConnectedComponents (e ⁻¹' C)) := by
  let L := e ⁻¹' C
  let V : Set L := {x | x.val ∉ D}
  let q : V → Z := fun x => e x.val.val
  let r : (g ⁻¹' C) → Z := fun x => g x.val
  have hq : Topology.IsEmbedding q :=
    he.comp (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
  have hr : Topology.IsEmbedding r := hg.comp Topology.IsEmbedding.subtypeVal
  have hrangeq : range q = e '' Dᶜ ∩ C := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x.val.val, x.property, rfl⟩, x.val.property⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxc⟩
      exact ⟨⟨⟨x, hxc⟩, hx⟩, rfl⟩
  have hranger : range r = range g ∩ C := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨mem_range_self x.val, x.property⟩
    · rintro ⟨⟨x, rfl⟩, hxc⟩
      exact ⟨⟨x, hxc⟩, rfl⟩
  have hVeq : V = (fun x : L => e x.val) ⁻¹' (range g ∩ C) := by
    ext x
    constructor
    · intro hx
      exact hlevel.symm.subset ⟨⟨x.val, hx, rfl⟩, x.property⟩
    · intro hx
      obtain ⟨⟨y, hy, hyx⟩, _⟩ := hlevel.subset hx
      change x.val ∉ D
      rw [← he.injective hyx]
      exact hy
  have hV : IsClopen V := by
    refine ⟨?_, hD.isOpen_compl.preimage continuous_subtype_val⟩
    rw [hVeq]
    exact hclosed.preimage (he.continuous.comp continuous_subtype_val)
  have hVne : Vᶜ.Nonempty := by
    obtain ⟨x, hxD, hxC⟩ := hne
    exact ⟨⟨x, hxC⟩, fun hx => hx hxD⟩
  let A : (g ⁻¹' C) ≃ₜ V := hr.toHomeomorph.trans
    ((Homeomorph.setCongr (hranger.trans (hlevel.trans hrangeq.symm))).trans
      hq.toHomeomorph.symm)
  let B : ConnectedComponents (g ⁻¹' C) ≃ₜ ConnectedComponents V :=
    A.isQuotientMap.isCoinducing.connectedComponentsHomeomorph (fun y => by
      have hfiber : A ⁻¹' {y} = {A.symm y} := by
        ext x
        change A x = y ↔ x = A.symm y
        constructor
        · intro h
          exact (A.symm_apply_apply x).symm.trans (congrArg A.symm h)
        · rintro rfl
          exact A.apply_symm_apply y
      rw [hfiber]
      exact isConnected_singleton)
  rw [Nat.card_congr B.toEquiv]
  exact hV.natCard_connectedComponents_lt hVne

namespace DifferentialGeometry.Topology

theorem connectedComponentIn_range_family {ι T E : Type*} [TopologicalSpace ι]
    [DiscreteTopology ι] [Finite ι] [TopologicalSpace T] [CompactSpace T]
    [ConnectedSpace T] [TopologicalSpace E] [T2Space E] (g : ι × T → E)
    (hg : Continuous g) (hinj : Function.Injective g) (j : ι) (z₀ : T) :
    connectedComponentIn (range g) (g (j, z₀)) = range (fun z : T => g (j, z)) := by
  have hcj : Continuous fun z : T => g (j, z) :=
    hg.comp (continuous_const.prodMk continuous_id)
  have hT : IsConnected (range fun z : T => g (j, z)) := isConnected_range hcj
  have hAc : IsCompact {p : ι × T | p.1 = j} :=
    (isClosed_discrete {j}).preimage continuous_fst |>.isCompact
  have hBc : IsCompact {p : ι × T | p.1 ≠ j} :=
    (isClosed_discrete {j}ᶜ).preimage continuous_fst |>.isCompact
  have hTeq : range (fun z : T => g (j, z)) = g '' {p | p.1 = j} := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(j, z), rfl, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, by rw [← hp]⟩
  have hTcl : IsClosed (range fun z : T => g (j, z)) := by
    rw [hTeq]
    exact (hAc.image hg).isClosed
  have hUcl : IsClosed (g '' {p | p.1 ≠ j}) := (hBc.image hg).isClosed
  have hdisj : Disjoint (range fun z : T => g (j, z)) (g '' {p | p.1 ≠ j}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨p, hp, hpe⟩
    exact hp (by simpa using (congrArg Prod.fst (hinj hpe)))
  have hrange : range g = (range fun z : T => g (j, z)) ∪ g '' {p | p.1 ≠ j} := by
    ext y
    constructor
    · rintro ⟨⟨i, z⟩, rfl⟩
      by_cases hi : i = j
      · subst hi
        exact Or.inl ⟨z, rfl⟩
      · exact Or.inr ⟨(i, z), hi, rfl⟩
    · rintro (⟨z, rfl⟩ | ⟨p, -, rfl⟩) <;> exact mem_range_self _
  have hxT : g (j, z₀) ∈ range fun z : T => g (j, z) := ⟨z₀, rfl⟩
  apply Subset.antisymm
  · set C := connectedComponentIn (range g) (g (j, z₀))
    have hCpre : IsPreconnected C := isPreconnected_connectedComponentIn
    have hCsub : C ⊆ range g := connectedComponentIn_subset _ _
    have hx : g (j, z₀) ∈ C := mem_connectedComponentIn (mem_range_self _)
    intro y hy
    by_contra hyT
    have hyU : y ∈ g '' {p | p.1 ≠ j} := by
      rcases hrange ▸ hCsub hy with h | h
      · exact absurd h hyT
      · exact h
    obtain ⟨w, hw⟩ := isPreconnected_closed_iff.mp hCpre _ _ hTcl hUcl
      (hCsub.trans hrange.subset) ⟨_, hx, hxT⟩ ⟨y, hy, hyU⟩
    exact Set.disjoint_left.mp hdisj hw.2.1 hw.2.2
  · exact hT.isPreconnected.subset_connectedComponentIn hxT (hrange ▸ subset_union_left)

theorem connectedComponentIn_eq_of_finite_disjoint_closed_cover {X ι : Type*}
    [TopologicalSpace X] [Finite ι] {C : Set X} {s : ι → Set X}
    (hcover : C = ⋃ i, s i) (hdisj : Pairwise (Disjoint on s))
    (hclosed : ∀ i, IsClosed (s i)) (hconn : ∀ i, IsPreconnected (s i))
    {i : ι} {x : X} (hx : x ∈ s i) :
    connectedComponentIn C x = s i := by
  classical
  have hsub : s i ⊆ C := by
    rw [hcover]
    exact subset_iUnion s i
  have hothers : IsClosed (⋃ i' ∈ ({i}ᶜ : Set ι), s i') :=
    (Set.toFinite _).isClosed_biUnion fun i' _ => hclosed i'
  have hcover' : C ⊆ s i ∪ ⋃ i' ∈ ({i}ᶜ : Set ι), s i' := by
    intro y hy
    rw [hcover] at hy
    obtain ⟨i', hi'⟩ := mem_iUnion.mp hy
    by_cases hii : i' = i
    · exact Or.inl (hii ▸ hi')
    · exact Or.inr (mem_biUnion (show i' ∈ ({i}ᶜ : Set ι) from hii) hi')
  refine Subset.antisymm ?_ ((hconn i).subset_connectedComponentIn hx hsub)
  intro y hy
  by_contra hys
  have hyt : y ∈ ⋃ i' ∈ ({i}ᶜ : Set ι), s i' :=
    (hcover' (connectedComponentIn_subset C x hy)).resolve_left hys
  have hcoverK : connectedComponentIn C x ⊆ s i ∪ ⋃ i' ∈ ({i}ᶜ : Set ι), s i' :=
    (connectedComponentIn_subset C x).trans hcover'
  obtain ⟨w, hw⟩ :=
    (isPreconnected_closed_iff.mp (isPreconnected_connectedComponentIn (F := C) (x := x)))
      (s i) (⋃ i' ∈ ({i}ᶜ : Set ι), s i') (hclosed i) hothers hcoverK
      ⟨x, mem_connectedComponentIn (hsub hx), hx⟩ ⟨y, hy, hyt⟩
  obtain ⟨-, hwi, hwo⟩ := hw
  obtain ⟨i', hmem, hwi'⟩ := mem_iUnion₂.mp hwo
  have hii : i = i' := hdisj.eq (by
    rw [Set.not_disjoint_iff]
    exact ⟨w, hwi, hwi'⟩)
  exact hmem hii.symm

noncomputable def sigma_connected_components_homeomorph (X : Type*)
    [TopologicalSpace X] [CompactSpace X] [LocallyConnectedSpace X] [T2Space X] :
    (Σ C : ConnectedComponents X, {x : X // ConnectedComponents.mk x = C}) ≃ₜ X := by
  classical
  let f : (Σ C : ConnectedComponents X, {x : X // ConnectedComponents.mk x = C}) → X :=
    fun p => p.2.val
  have hclosed : ∀ C : ConnectedComponents X,
      IsClosed {x : X | ConnectedComponents.mk x = C} := by
    intro C
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    rw [show {y : X | ConnectedComponents.mk y = ConnectedComponents.mk x} =
        connectedComponent x by
      ext y
      exact ConnectedComponents.coe_eq_coe']
    exact isClosed_connectedComponent
  letI : ∀ C : ConnectedComponents X,
      CompactSpace {x : X // ConnectedComponents.mk x = C} :=
    fun C => isCompact_iff_compactSpace.mp (hclosed C).isCompact
  haveI : CompactSpace (Σ C : ConnectedComponents X,
      {x : X // ConnectedComponents.mk x = C}) := inferInstance
  have hf : Continuous f := continuous_sigma fun _ => continuous_subtype_val
  have hi : Function.Injective f := by
    rintro ⟨C, x⟩ ⟨D, y⟩ h
    have hCD : C = D := x.property.symm.trans ((congrArg ConnectedComponents.mk h).trans y.property)
    subst D
    have hxy : x = y := Subtype.ext h
    subst y
    rfl
  have hs : Function.Surjective f := fun x =>
    ⟨⟨ConnectedComponents.mk x, ⟨x, rfl⟩⟩, rfl⟩
  exact IsHomeomorph.homeomorph f (isHomeomorph_iff_continuous_bijective.mpr ⟨hf, hi, hs⟩)


theorem connectedComponents_mk_eq_of_mem_preconnected {α : Type*} [TopologicalSpace α] {s : Set α}
    (h : IsPreconnected s) {p q : α} (hp : p ∈ s) (hq : q ∈ s) :
    ConnectedComponents.mk p = ConnectedComponents.mk q :=
  ConnectedComponents.coe_eq_coe'.mpr ((h.subset_connectedComponent hq) hp)

end DifferentialGeometry.Topology
