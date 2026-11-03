module

public import DifferentialGeometry.Topology.InvarianceOfDomainManifold
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactImageNeighborhood

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_open_neighborhood_of_compact_PLCell
    {M₁ M₂ ι : Type*}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
    [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
    {U : Set M₁} {h : M₁ → M₂} {C : Set M₁} {S : ι → Set M₁} {I : Set ι}
    (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hSU : ∀ s, S s ⊆ U)
    (hSclosed : ∀ s, IsClosed (S s))
    (hSlf : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {s | (S s ∩ V).Nonempty}.Finite)
    (hCinc : ∀ s, (C ∩ S s).Nonempty ↔ s ∈ I)
    {V : Set M₂} (hV : IsOpen V) (hCV : h '' C ⊆ V)
    (ψ : M₁ → ℝ) (hψ : ContinuousOn ψ U)
    (hsmall : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, dist (h y) (h z) < ψ x) :
    ∃ Q : Set M₂, IsOpen Q ∧ h '' C ⊆ Q ∧ Q ⊆ V ∧
      (∀ s, (Q ∩ h '' S s).Nonempty ↔ s ∈ I) ∧
      (∀ x ∈ C, ∀ y ∈ Q, ∀ z ∈ Q, dist y z < ψ x) := by
  classical
  have hhc : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hhi : InjOn h U := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hh.injective (show U.domRestrict h ⟨x, hx⟩ =
      U.domRestrict h ⟨y, hy⟩ from hxy))
  have hcover : ∀ x ∈ C, ∃ O : Set M₁, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧
      ∀ s, s ∉ I → Disjoint O (S s) := by
    intro x hx
    obtain ⟨V₀, hV₀, hfin⟩ := hSlf x (hCU hx)
    obtain ⟨W₀, hW₀V, hW₀open, hxW₀⟩ := mem_nhds_iff.mp hV₀
    have hfinW : {s | (S s ∩ W₀).Nonempty}.Finite :=
      hfin.subset fun s hs => hs.mono (inter_subset_inter_right _ hW₀V)
    have hxF : ∀ s, s ∉ I → x ∉ S s := by
      intro s hsI hxS
      exact hsI ((hCinc s).mp ⟨x, hx, hxS⟩)
    let Gset : Set ι := {s | s ∈ {s | (S s ∩ W₀).Nonempty} ∧ s ∉ I}
    have hGfin : Gset.Finite := hfinW.subset fun s hs => hs.1
    let G := {s : ι // s ∈ Gset}
    let _ : Finite G := hGfin.to_subtype
    let W : G → Set M₁ := fun s => (S s.1)ᶜ
    have hWmem : ∀ s : G, W s ∈ 𝓝 x := fun s =>
      (hSclosed s.1).isOpen_compl.mem_nhds (hxF s.1 s.2.2)
    let O : Set M₁ := W₀ ∩ (⋂ s : G, W s) ∩ U
    have hO : IsOpen O := by
      refine (hW₀open.inter (isOpen_iInter_of_finite fun s => ?_)).inter hU
      exact (hSclosed s.1).isOpen_compl
    refine ⟨O, hO, ⟨⟨hxW₀, mem_iInter.mpr fun s => mem_of_mem_nhds (hWmem s)⟩,
      hCU hx⟩, inter_subset_right, ?_⟩
    intro s hns
    rw [Set.disjoint_left]
    intro y hyO hyS
    by_cases hmem : s ∈ {s | (S s ∩ W₀).Nonempty}
    · exact (Set.disjoint_left.mp (disjoint_compl_left : Disjoint (W ⟨s, ⟨hmem, hns⟩⟩) (S s)))
        (mem_iInter.mp hyO.1.2 ⟨s, ⟨hmem, hns⟩⟩) hyS
    · have hempty : S s ∩ W₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp hmem
      have hy : y ∈ S s ∩ W₀ := ⟨hyS, hyO.1.1⟩
      rw [hempty] at hy
      exact hy
  choose O hOopen hxO hOU hOdisj using hcover
  let Oall : Set M₁ := ⋃ x : C, O x.1 x.2
  have hOall_open : IsOpen Oall := isOpen_iUnion fun x => hOopen x.1 x.2
  have hC_Oall : C ⊆ Oall := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxO x hx⟩
  have hOall_U : Oall ⊆ U := iUnion_subset fun x => hOU x.1 x.2
  have hOall_disj : ∀ s, s ∉ I → Disjoint Oall (S s) := by
    intro s hns
    rw [Set.disjoint_left]
    intro y hyO hyS
    obtain ⟨x, hxy⟩ := mem_iUnion.mp hyO
    exact (Set.disjoint_left.mp (hOdisj x.1 x.2 s hns)) hxy hyS
  have hV' : IsOpen (V ∩ h '' Oall) :=
    hV.inter (isOpen_image_of_continuousOn_injOn (E := EuclideanSpace ℝ (Fin 3))
      (M₁ := M₁) (M₂ := M₂) hOall_open
      (hhc.mono hOall_U) (hhi.mono hOall_U))
  have hCV' : h '' C ⊆ V ∩ h '' Oall := subset_inter hCV (image_mono hC_Oall)
  obtain ⟨Q, hQ, hCQ, hQV, hQsmall⟩ :=
    hC.exists_isOpen_image_neighborhood_dist_lt (hhc.mono hCU) (hψ.mono hCU) hsmall hV' hCV'
  refine ⟨Q, hQ, hCQ, hQV.trans inter_subset_left, ?_, hQsmall⟩
  intro s
  constructor
  · rintro ⟨y, hyQ, x, hxS, rfl⟩
    by_contra hns
    have hxnotO : x ∉ Oall := fun hxO => (Set.disjoint_left.mp (hOall_disj s hns)) hxO hxS
    obtain ⟨x', hx'O, hx'eq⟩ := (hQV hyQ).2
    have hx'x : x' = x := hhi (hOall_U hx'O) (hSU s hxS) hx'eq
    exact hxnotO (hx'x ▸ hx'O)
  · intro hsI
    obtain ⟨x, hxC, hxS⟩ := (hCinc s).mpr hsI
    exact ⟨h x, hCQ (mem_image_of_mem h hxC), mem_image_of_mem h hxS⟩

end DifferentialGeometry.Topology.PiecewiseLinear
