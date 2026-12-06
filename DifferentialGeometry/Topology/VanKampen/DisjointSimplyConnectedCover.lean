module

public import DifferentialGeometry.Topology.Algebra.Group.FiniteTorsionFree
public import DifferentialGeometry.Topology.VanKampen.SimplyConnectedStarCover
public import DifferentialGeometry.Topology.VanKampen.SimplyConnectedUnion
public import DifferentialGeometry.Topology.VanKampen.TorsionFreeCover

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Topology.VanKampen

private theorem path_range_subset_cover_member
    {X ι : Type*} [TopologicalSpace X] (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hd : Pairwise fun i j ↦ Disjoint (U i) (U j))
    {x y : X} (p : Path x y) (hp : range p ⊆ ⋃ i, U i)
    (i : ι) (hx : x ∈ U i) : range p ⊆ U i := by
  classical
  let V := ⋃ j, ⋃ (_ : j ≠ i), U j
  have hV : IsOpen V := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hU j
  have hdV : Disjoint (U i) V := by
    simp only [V, disjoint_iUnion_right]
    intro j hji
    exact hd hji.symm
  have hc : range p ⊆ U i ∪ V := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hp hz)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hji, hj⟩⟩)
  exact (isPreconnected_range p.continuous).subset_left_of_subset_union
    (hU i) hV hdV hc ⟨x, ⟨0, p.source⟩, hx⟩

theorem subsingleton_pathHomotopicQuotient_iUnion_of_pairwise_disjoint
    {X ι : Type*} [TopologicalSpace X] (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hd : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hsc : ∀ i, SimplyConnectedSpace (U i)) (x y : ↑(⋃ i, U i)) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  classical
  constructor
  intro p q
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q =>
      obtain ⟨i, hxi⟩ := mem_iUnion.mp x.property
      let p' : Path x.val y.val := p.map continuous_subtype_val
      let q' : Path x.val y.val := q.map continuous_subtype_val
      have hp : range p' ⊆ U i := path_range_subset_cover_member U hU hd p'
        (by rintro z ⟨t, rfl⟩; exact (p t).property) i hxi
      have hq : range q' ⊆ U i := path_range_subset_cover_member U hU hd q'
        (by rintro z ⟨t, rfl⟩; exact (q t).property) i hxi
      let _ : SimplyConnectedSpace (U i) := hsc i
      let j : C(U i, ↑(⋃ i, U i)) :=
        ⟨fun z ↦ ⟨z.val, mem_iUnion.mpr ⟨i, z.property⟩⟩,
          continuous_subtype_val.subtype_mk _⟩
      have hh := (SimplyConnectedSpace.paths_homotopic
        (pathIn (U i) p' hp) (pathIn (U i) q' hq)).map j
      have he₁ : (pathIn (U i) p' hp).map j.continuous = p := by ext t; rfl
      have he₂ : (pathIn (U i) q' hq).map j.continuous = q := by ext t; rfl
      rw [he₁, he₂] at hh
      exact Path.Homotopic.Quotient.eq.mpr hh

theorem isMulTorsionFree_fundamentalGroup_of_two_disjoint_families
    {X ι κ : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (U : ι → Set X) (V : κ → Set X)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ j, IsOpen (V j))
    (hdU : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hdV : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (hscU : ∀ i, SimplyConnectedSpace (U i)) (hscV : ∀ j, SimplyConnectedSpace (V j))
    (hcover : (⋃ i, U i) ∪ (⋃ j, V j) = univ) (x₀ : X) :
    HasUniqueRoots (FundamentalGroup X x₀) :=
  isMulTorsionFree_fundamentalGroup_of_open_cover
    (⋃ i, U i) (⋃ j, V j) (isOpen_iUnion hU) (isOpen_iUnion hV) hcover
    (subsingleton_pathHomotopicQuotient_iUnion_of_pairwise_disjoint U hU hdU hscU)
    (subsingleton_pathHomotopicQuotient_iUnion_of_pairwise_disjoint V hV hdV hscV) x₀

theorem isMulTorsionFree_fundamentalGroup_of_open_chain
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {n : ℕ}
    (U : Fin n → Set X) (hU : ∀ i, IsOpen (U i))
    (hsc : ∀ i, SimplyConnectedSpace (U i))
    (hd : ∀ i j, i.val + 1 < j.val → Disjoint (U i) (U j))
    (hcover : ⋃ i, U i = univ) (x₀ : X) :
    HasUniqueRoots (FundamentalGroup X x₀) := by
  classical
  let A := {i : Fin n // i.val % 2 = 0}
  let B := {i : Fin n // i.val % 2 ≠ 0}
  have hdisj {i j : Fin n} (hne : i ≠ j) (hpar : i.val % 2 = j.val % 2) :
      Disjoint (U i) (U j) := by
    have hv : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hv with hij | hji
    · exact hd i j (by omega)
    · exact (hd j i (by omega)).symm
  apply isMulTorsionFree_fundamentalGroup_of_two_disjoint_families
    (fun i : A ↦ U i.val) (fun j : B ↦ U j.val)
    (fun i ↦ hU i.val) (fun j ↦ hU j.val)
    (fun i j hij ↦ hdisj (fun h ↦ hij (Subtype.ext h))
      (i.property.trans j.property.symm))
    (fun i j hij ↦ hdisj (fun h ↦ hij (Subtype.ext h)) (by
      have hi := i.property
      have hj := j.property
      omega))
    (fun i ↦ hsc i.val) (fun j ↦ hsc j.val) ?_ x₀
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ ⋃ i, U i := by rw [hcover]; trivial
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  by_cases hp : i.val % 2 = 0
  · exact Or.inl (mem_iUnion.mpr ⟨⟨i, hp⟩, hi⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨⟨i, hp⟩, hi⟩)

theorem isMulTorsionFree_fundamentalGroup_iUnion_of_open_chain
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (U : Fin n → Set X) (hU : ∀ i, IsOpen (U i))
    (hsc : ∀ i, SimplyConnectedSpace (U i))
    (hd : ∀ i j, i.val + 1 < j.val → Disjoint (U i) (U j))
    [PathConnectedSpace (↑(⋃ i, U i))] (x₀ : ↑(⋃ i, U i)) :
    HasUniqueRoots (FundamentalGroup (↑(⋃ i, U i)) x₀) := by
  let V (i : Fin n) : Set (↑(⋃ i, U i)) := Subtype.val ⁻¹' U i
  have hVsc (i : Fin n) : SimplyConnectedSpace (V i) := by
    let _ : SimplyConnectedSpace (U i) := hsc i
    let e : V i ≃ₜ U i := _root_.Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (by intro x hx; exact ⟨⟨x, mem_iUnion.mpr ⟨i, hx⟩⟩, rfl⟩)
    exact e.toHomotopyEquiv.simplyConnectedSpace
  apply isMulTorsionFree_fundamentalGroup_of_open_chain V
    (fun i ↦ (hU i).preimage continuous_subtype_val) hVsc
    (fun i j hij ↦ (hd i j hij).preimage Subtype.val) ?_ x₀
  apply eq_univ_of_forall
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
  exact mem_iUnion.mpr ⟨i, hi⟩

theorem simplyConnectedSpace_of_injective_comp_through_torsion_free
    {W N M : Type*} [TopologicalSpace W] [TopologicalSpace N] [TopologicalSpace M]
    [PathConnectedSpace W] (f : C(W, N)) (g : C(N, M)) (w₀ : W)
    [Finite (FundamentalGroup M (g (f w₀)))]
    [IsMulTorsionFree (FundamentalGroup N (f w₀))]
    (hinj : Function.Injective
      ((FundamentalGroup.map g (f w₀)).comp (FundamentalGroup.map f w₀))) :
    SimplyConnectedSpace W := by
  apply (simplyConnectedSpace_iff_fundamentalGroup_subsingleton W w₀).2
  exact DifferentialGeometry.Algebra.Group.subsingleton_of_injective_comp_through_torsion_free
    (FundamentalGroup.map f w₀) (FundamentalGroup.map g (f w₀)) hinj

private noncomputable def subtypePreimageHomeomorph_aux {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B) : {x : ↥B // x.1 ∈ A} ≃ₜ ↥A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun a := ⟨⟨a.1, hAB a.2⟩, a.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

private theorem simplyConnectedSpace_of_set_eq_aux {X : Type*} [TopologicalSpace X]
    {A B : Set X} (h : A = B) (hB : SimplyConnectedSpace ↥B) : SimplyConnectedSpace ↥A :=
  ((Homeomorph.setCongr h).toHomotopyEquiv.simplyConnectedSpace_iff).mpr hB

private theorem pathConnectedSpace_union_iUnion_of_meets {X : Type*} [TopologicalSpace X]
    {ι : Type*} (U : Set X) (W : ι → Set X) (hU : PathConnectedSpace ↥U)
    (hW : ∀ i, PathConnectedSpace ↥(W i)) (hmeet : ∀ i, (U ∩ W i).Nonempty) :
    PathConnectedSpace ↥(U ∪ ⋃ i, W i) := by
  have hUsub : U ⊆ U ∪ ⋃ i, W i := fun x hx => Or.inl hx
  have hWsub : ∀ i, W i ⊆ U ∪ ⋃ i, W i := fun i x hx =>
    Or.inr (Set.mem_iUnion.mpr ⟨i, hx⟩)
  choose b hbU hbW using hmeet
  have key₁ : ∀ a : X, a ∈ U → ∀ c : X, c ∈ U ∪ ⋃ i, W i →
      JoinedIn (U ∪ ⋃ i, W i) a c := by
    intro a ha c hc
    rcases hc with hc | hc
    · exact JoinedIn.mono ((joinedIn_iff_joined ha hc).mpr
        (hU.joined ⟨a, ha⟩ ⟨c, hc⟩)) hUsub
    · obtain ⟨i, hci⟩ := Set.mem_iUnion.mp hc
      exact (JoinedIn.mono ((joinedIn_iff_joined ha (hbU i)).mpr
          (hU.joined ⟨a, ha⟩ ⟨b i, hbU i⟩)) hUsub).trans
        (JoinedIn.mono ((joinedIn_iff_joined (hbW i) hci).mpr
          ((hW i).joined ⟨b i, hbW i⟩ ⟨c, hci⟩)) (hWsub i))
  have key₂ : ∀ a : X, a ∈ U ∪ ⋃ i, W i → ∀ c : X, c ∈ U ∪ ⋃ i, W i →
      JoinedIn (U ∪ ⋃ i, W i) a c := by
    intro a ha c hc
    rcases ha with ha | ha
    · exact key₁ a ha c hc
    · obtain ⟨i, hai⟩ := Set.mem_iUnion.mp ha
      exact (JoinedIn.mono ((joinedIn_iff_joined hai (hbW i)).mpr
        ((hW i).joined ⟨a, hai⟩ ⟨b i, hbW i⟩)) (hWsub i)).trans (key₁ (b i) (hbU i) c hc)
  refine ⟨hU.nonempty.map (Subtype.map id hUsub), ?_⟩
  rintro ⟨a, ha⟩ ⟨c, hc⟩
  exact (key₂ a ha c hc).joined_subtype

private theorem simplyConnected_coverMembers_aux {X : Type*} [TopologicalSpace X] (n : ℕ)
    (U : Set X) (V : Fin n → Set X)
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (hdisj : Pairwise fun i j => Disjoint (V i) (V j))
    (hUpc : PathConnectedSpace ↥U) (hVpc : ∀ i, PathConnectedSpace ↥(V i))
    (hunion : SimplyConnectedSpace ↥(U ∪ ⋃ i, V i))
    (hinter : ∀ i, SimplyConnectedSpace ↥(U ∩ V i)) :
    SimplyConnectedSpace ↥U ∧ ∀ i, SimplyConnectedSpace ↥(V i) := by
  classical
  induction n with
  | zero =>
    have hUeq : U ∪ ⋃ i : Fin 0, V i = U := by simp
    exact ⟨simplyConnectedSpace_of_set_eq_aux hUeq.symm hunion, fun i => i.elim0⟩
  | succ n ih =>
    let W : Fin n → Set X := fun i => V i.castSucc
    let Y : Set X := V (Fin.last n)
    have hWopen : ∀ i, IsOpen (W i) := fun i => hV i.castSucc
    have hWpc : ∀ i, PathConnectedSpace ↥(W i) := fun i => hVpc i.castSucc
    have hYpc : PathConnectedSpace ↥Y := hVpc (Fin.last n)
    have hWdisj : Pairwise fun i j => Disjoint (W i) (W j) :=
      fun i j hij => hdisj fun h => hij (Fin.castSucc_inj.mp h)
    have hWint : ∀ i, SimplyConnectedSpace ↥(U ∩ W i) := fun i => hinter i.castSucc
    have hYint : SimplyConnectedSpace ↥(U ∩ Y) := hinter (Fin.last n)
    have hdisjY : ∀ i : Fin n, Disjoint (W i) Y := fun i =>
      hdisj (Fin.castSucc_ne_last i)
    have hunion' : SimplyConnectedSpace ↥((U ∪ ⋃ i : Fin n, W i) ∪ Y) := by
      have h : U ∪ ⋃ i : Fin (n + 1), V i = (U ∪ ⋃ i : Fin n, W i) ∪ Y := by
        rw [Set.iUnion_fin_add_one_eq_iUnion_castSucc]
        ext x
        simp only [Set.mem_union, Set.mem_iUnion]
        tauto
      rwa [h] at hunion
    let B : Set X := (U ∪ ⋃ i : Fin n, W i) ∪ Y
    have hAZ : (U ∪ ⋃ i : Fin n, W i) ⊆ B := Set.subset_union_left
    have hYZ : Y ⊆ B := Set.subset_union_right
    have hIntEq : (U ∪ ⋃ i : Fin n, W i) ∩ Y = U ∩ Y := by
      ext x
      constructor
      · rintro ⟨hx, hxY⟩
        rcases hx with hx | hx
        · exact ⟨hx, hxY⟩
        · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
          exact absurd hxY (Set.disjoint_left.mp (hdisjY i) hxi)
      · rintro ⟨hx, hxY⟩
        exact ⟨Or.inl hx, hxY⟩
    have hApc : PathConnectedSpace ↥(U ∪ ⋃ i : Fin n, W i) :=
      pathConnectedSpace_union_iUnion_of_meets U W hUpc hWpc
        (fun i => show (U ∩ W i).Nonempty from Set.nonempty_coe_sort.mp
          ((inferInstance : PathConnectedSpace ↥(U ∩ W i))).nonempty)
    let A' : Set ↥B := {x | x.1 ∈ U ∪ ⋃ i : Fin n, W i}
    let Y' : Set ↥B := {x | x.1 ∈ Y}
    have hA'pc : PathConnectedSpace ↥A' := pathConnectedSpace_of_subtype_preimage hAZ hApc
    have hY'pc : PathConnectedSpace ↥Y' := pathConnectedSpace_of_subtype_preimage hYZ hYpc
    have hIntSC : SimplyConnectedSpace ↥{x : ↥B | x.1 ∈ U ∩ Y} :=
      simplyConnectedSpace_of_subtype_preimage (fun x hx => by exact Or.inl (Or.inl hx.1)) hYint
    have hIntSC' : SimplyConnectedSpace ↥(A' ∩ Y') := by
      have hset : A' ∩ Y' = {x : ↥B | x.1 ∈ U ∩ Y} := by
        rw [show A' ∩ Y' = {x : ↥B | x.1 ∈ (U ∪ ⋃ i : Fin n, W i) ∩ Y} from rfl,
          hIntEq]
      exact simplyConnectedSpace_of_set_eq_aux hset hIntSC
    obtain ⟨z⟩ := (inferInstance : PathConnectedSpace ↥(U ∩ Y)).nonempty
    have hzA : z.1 ∈ U ∪ ⋃ i : Fin n, W i := Or.inl z.2.1
    have hzY : z.1 ∈ Y := z.2.2
    let x₀ : ↥B := ⟨z.1, hYZ hzY⟩
    have hx₀ : x₀ ∈ A' ∩ Y' := ⟨hzA, hzY⟩
    have hmain : SimplyConnectedSpace ↥A' ∧ SimplyConnectedSpace ↥Y' := by
      let _ : PathConnectedSpace ↥A' := hA'pc
      let _ : PathConnectedSpace ↥Y' := hY'pc
      let _ : SimplyConnectedSpace ↥B := hunion'
      let _ : SimplyConnectedSpace ↥(A' ∩ Y') := hIntSC'
      exact DifferentialGeometry.Topology.VanKampen.simplyConnected_coverMembers_of_union
        A' Y'
        (IsOpen.preimage continuous_subtype_val (hU.union (isOpen_iUnion hWopen)))
        (IsOpen.preimage continuous_subtype_val (hV (Fin.last n)))
        (by
          refine Set.eq_univ_of_forall fun x => ?_
          rcases x.2 with h | h
          · exact Or.inl h
          · exact Or.inr h)
        x₀ hx₀
    have hAsc : SimplyConnectedSpace ↥(U ∪ ⋃ i : Fin n, W i) :=
      ((subtypePreimageHomeomorph_aux hAZ).toHomotopyEquiv.simplyConnectedSpace_iff).mp hmain.1
    have hYsc : SimplyConnectedSpace ↥Y :=
      ((subtypePreimageHomeomorph_aux hYZ).toHomotopyEquiv.simplyConnectedSpace_iff).mp hmain.2
    obtain ⟨hUsc, hWsc⟩ := ih W hWopen hWdisj hWpc hAsc hWint
    refine ⟨hUsc, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => exact hYsc
    | cast j => exact hWsc j

theorem simplyConnected_coverMembers_of_open_cover_of_pairwise_disjoint
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (U : Set X) (V : Fin n → Set X) (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (hdisj : Pairwise fun i j => Disjoint (V i) (V j))
    (hUpc : PathConnectedSpace ↥U) (hVpc : ∀ i, PathConnectedSpace ↥(V i))
    (hunion : SimplyConnectedSpace ↥(U ∪ ⋃ i, V i))
    (hinter : ∀ i, SimplyConnectedSpace ↥(U ∩ V i)) :
    SimplyConnectedSpace ↥U ∧ ∀ i, SimplyConnectedSpace ↥(V i) :=
  simplyConnected_coverMembers_aux n U V hU hV hdisj hUpc hVpc hunion hinter

theorem simplyConnected_coverMembers_of_open_cover_of_pairwise_disjoint_of_fintype
    {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    (U : Set X) (V : ι → Set X) (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (hdisj : Pairwise fun i j => Disjoint (V i) (V j))
    (hUpc : PathConnectedSpace ↥U) (hVpc : ∀ i, PathConnectedSpace ↥(V i))
    (hunion : SimplyConnectedSpace ↥(U ∪ ⋃ i, V i))
    (hinter : ∀ i, SimplyConnectedSpace ↥(U ∩ V i)) :
    SimplyConnectedSpace ↥U ∧ ∀ i, SimplyConnectedSpace ↥(V i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let V' : Fin (Fintype.card ι) → Set X := fun i => V (e.symm i)
  have hV' : ∀ i, IsOpen (V' i) := fun i => hV _
  have hdisj' : Pairwise fun i j => Disjoint (V' i) (V' j) :=
    fun i j hij => hdisj fun h => hij (e.symm.injective h)
  have hVpc' : ∀ i : Fin (Fintype.card ι), PathConnectedSpace ↥(V' i) :=
    fun i => hVpc (e.symm i)
  have hinter' : ∀ i : Fin (Fintype.card ι), SimplyConnectedSpace ↥(U ∩ V' i) :=
    fun i => hinter (e.symm i)
  have hunion' : SimplyConnectedSpace ↥(U ∪ ⋃ i : Fin (Fintype.card ι), V' i) := by
    have h : (⋃ i : Fin (Fintype.card ι), V' i) = ⋃ i : ι, V i := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨e.symm i, hxi⟩
      · intro hx
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨e i, by simpa [V', e.symm_apply_apply] using hxi⟩
    rw [h]
    exact hunion
  obtain ⟨h1, h2⟩ := simplyConnected_coverMembers_of_open_cover_of_pairwise_disjoint
    U V' hU hV' hdisj' hUpc hVpc' hunion' hinter'
  exact ⟨h1, fun i => e.symm_apply_apply i ▸ h2 (e i)⟩

end DifferentialGeometry.Topology.VanKampen
