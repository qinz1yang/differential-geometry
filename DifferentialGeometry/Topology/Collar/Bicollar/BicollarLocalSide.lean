/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.Collar.Bicollar.BicollaredComplement
public import DifferentialGeometry.Topology.Connected.Frontier

public section

open Set Topology

namespace DifferentialGeometry.Topology

variable {M : Type*} [TopologicalSpace M]

theorem subset_interior_or_subset_compl_of_disjoint_frontier {A X : Set M} (hX : IsClosed X)
    (hA : IsPreconnected A) (hAX : Disjoint A (frontier X)) : A ⊆ interior X ∨ A ⊆ Xᶜ := by
  by_cases hne : (A ∩ interior X).Nonempty
  · exact Or.inl (subset_interior_of_isPreconnected_of_disjoint_frontier hA hAX hne)
  · refine Or.inr fun z hz hzX => hne ⟨z, hz, ?_⟩
    by_contra hzi
    exact Set.disjoint_left.mp hAX hz ⟨hX.closure_eq.symm ▸ hzX, hzi⟩

theorem IsBicollared.locallyConnectedSpace [LocallyConnectedSpace M] {S : Set M}
    (hS : IsBicollared S) : LocallyConnectedSpace S := by
  obtain ⟨Φ, hΦ, -⟩ := (isBicollared_iff_exists_isOpenEmbedding S).mp hS
  have : LocallyConnectedSpace (S × ℝ) := hΦ.locallyConnectedSpace
  exact (isOpenMap_fst.isQuotientMap continuous_fst
    (Prod.fst_surjective : Function.Surjective (Prod.fst : S × ℝ → S))).locallyConnectedSpace

theorem IsBicollared.exists_mem_nhds_of_inter_frontier_subset {V R O : Set M}
    (hV : IsBicollared (frontier V)) [LocallyConnectedSpace (frontier V)]
    (hVc : IsClosed V) (hRc : IsClosed R) (hVreg : V ⊆ closure (interior V))
    (hO : IsOpen O) (hRO : O ∩ frontier R ⊆ V)
    (hint : Disjoint (interior R) (interior V)) {y : M} (hyO : y ∈ O)
    (hyR : y ∈ closure (interior R)) (hyV : y ∈ frontier V) :
    ∃ U ∈ 𝓝 y, U ∩ frontier V ⊆ R ∧ U \ V ⊆ interior R := by
  set S := frontier V
  have hSV : S ⊆ V := hVc.frontier_subset
  obtain ⟨Φ, hΦ, hΦ0⟩ :=
    (isBicollared_iff_exists_isOpenEmbedding S).mp hV
  set y' : S := ⟨y, hyV⟩
  have hmem : Φ ⁻¹' O ∈ 𝓝 (y', (0 : ℝ)) := by
    apply hΦ.continuous.continuousAt.preimage_mem_nhds
    rw [hΦ0 y']
    exact hO.mem_nhds hyO
  rw [nhds_prod_eq] at hmem
  obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp hmem
  obtain ⟨δ, hδ, hδv⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨N, ⟨hNo, hyN, hNc⟩, hNu⟩ :=
    (LocallyConnectedSpace.open_connected_basis y').mem_iff.mp hu
  have hoff : ∀ (n : S) (t : ℝ), Φ (n, t) ∈ S → t = 0 := by
    intro n t h
    have h2 : Φ (n, t) = Φ (⟨Φ (n, t), h⟩, 0) := (hΦ0 ⟨Φ (n, t), h⟩).symm
    exact congrArg Prod.snd (hΦ.injective h2)
  have hbox : ∀ n ∈ N, ∀ t : ℝ, t ∈ Ioo (-δ) δ → Φ (n, t) ∈ O := by
    intro n hn t ht
    refine huv ⟨hNu hn, hδv ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ht
  set Ap := Φ '' (N ×ˢ Ioo 0 δ)
  set Am := Φ '' (N ×ˢ Ioo (-δ) 0)
  set Nb := Φ '' (N ×ˢ Ioo (-δ) δ)
  have hNb : IsOpen Nb := hΦ.isOpenMap _ (hNo.prod isOpen_Ioo)
  have hyNb : y ∈ Nb := ⟨(y', 0), ⟨hyN, neg_lt_zero.mpr hδ, hδ⟩, hΦ0 y'⟩
  have hsplit : Nb ⊆ Ap ∪ Am ∪ S := by
    rintro _ ⟨⟨n, t⟩, ⟨hn, ht⟩, rfl⟩
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact Or.inl (Or.inr ⟨(n, t), ⟨hn, ht.1, h⟩, rfl⟩)
    · refine Or.inr ?_
      rw [hΦ0 n]
      exact n.2
    · exact Or.inl (Or.inl ⟨(n, t), ⟨hn, h, ht.2⟩, rfl⟩)
  have hApO : Ap ⊆ O := by
    rintro _ ⟨⟨n, t⟩, ⟨hn, ht⟩, rfl⟩
    exact hbox n hn t ⟨by linarith [ht.1], ht.2⟩
  have hAmO : Am ⊆ O := by
    rintro _ ⟨⟨n, t⟩, ⟨hn, ht⟩, rfl⟩
    exact hbox n hn t ⟨ht.1, by linarith [ht.2]⟩
  have hApc : IsPreconnected Ap :=
    (hNc.isPreconnected.prod isPreconnected_Ioo).image _ hΦ.continuous.continuousOn
  have hAmc : IsPreconnected Am :=
    (hNc.isPreconnected.prod isPreconnected_Ioo).image _ hΦ.continuous.continuousOn
  have hApS : Disjoint Ap S := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨n, t⟩, ⟨-, ht⟩, rfl⟩ hfr
    exact (ne_of_gt ht.1) (hoff n t hfr)
  have hAmS : Disjoint Am S := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨n, t⟩, ⟨-, ht⟩, rfl⟩ hfr
    exact (ne_of_lt ht.2) (hoff n t hfr)
  have hclAp : Nb ∩ S ⊆ closure Ap := by
    rintro _ ⟨⟨⟨n, t⟩, ⟨hn, -⟩, rfl⟩, hS⟩
    have ht0 := hoff n t hS
    subst ht0
    have htend : Filter.Tendsto (fun s : ℝ => Φ (n, s)) (𝓝[>] 0) (𝓝 (Φ (n, 0))) :=
      ((hΦ.continuous.comp (Continuous.prodMk_right n)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    exact ⟨(n, s), ⟨hn, hs⟩, rfl⟩
  have hclAm : Nb ∩ S ⊆ closure Am := by
    rintro _ ⟨⟨⟨n, t⟩, ⟨hn, -⟩, rfl⟩, hS⟩
    have ht0 := hoff n t hS
    subst ht0
    have htend : Filter.Tendsto (fun s : ℝ => Φ (n, s)) (𝓝[<] 0) (𝓝 (Φ (n, 0))) :=
      ((hΦ.continuous.comp (Continuous.prodMk_right n)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ)] with s hs
    exact ⟨(n, s), ⟨hn, hs⟩, rfl⟩
  have hintR : ∀ z ∈ interior R, z ∉ V := by
    intro z hz hzV
    have hzc : z ∈ closure (interior V) := hVreg hzV
    obtain ⟨w, hwR, hwV⟩ := mem_closure_iff.mp hzc (interior R) isOpen_interior hz
    exact Set.disjoint_left.mp hint hwR hwV
  have key : ∀ A B : Set M, A ⊆ Vᶜ → B ⊆ V → IsPreconnected A → A ⊆ O →
      Nb ⊆ A ∪ B ∪ S → Nb ∩ S ⊆ closure A →
      ∃ U ∈ 𝓝 y, U ∩ frontier V ⊆ R ∧ U \ V ⊆ interior R := by
    intro A B hAV hBV hAc hAO hNbAB hclA
    have hAR : Disjoint A (frontier R) := by
      refine Set.disjoint_left.mpr fun z hzA hzR => hAV hzA ?_
      exact hRO ⟨hAO hzA, hzR⟩
    have hAint : A ⊆ interior R := by
      rcases subset_interior_or_subset_compl_of_disjoint_frontier hRc hAc hAR with h | h
      · exact h
      · have hyc : y ∈ closure (interior R) := hyR
        obtain ⟨z, hzNb, hzi⟩ := mem_closure_iff.mp hyc Nb hNb hyNb
        exfalso
        rcases hNbAB hzNb with (hz | hz) | hz
        · exact h hz (interior_subset hzi)
        · exact hintR z hzi (hBV hz)
        · exact hintR z hzi (hSV hz)
    refine ⟨Nb, hNb.mem_nhds hyNb, fun z hz => ?_, fun z hz => ?_⟩
    · have hzA := hclA hz
      exact closure_minimal (hAint.trans interior_subset) hRc hzA
    · rcases hNbAB hz.1 with (h | h) | h
      · exact hAint h
      · exact absurd (hBV h) hz.2
      · exact absurd (hSV h) hz.2
  have hnotboth : ¬ (Ap ⊆ interior V ∧ Am ⊆ interior V) := by
    rintro ⟨h1, h2⟩
    have hsub : Nb ⊆ V := by
      intro z hz
      rcases hsplit hz with (h | h) | h
      · exact interior_subset (h1 h)
      · exact interior_subset (h2 h)
      · exact hSV h
    exact hyV.2 (mem_interior.mpr ⟨Nb, hsub, hNb, hyNb⟩)
  have hnotnone : ¬ (Ap ⊆ Vᶜ ∧ Am ⊆ Vᶜ) := by
    rintro ⟨h1, h2⟩
    have hyc : y ∈ closure (interior V) := hVreg (hVc.frontier_subset hyV)
    obtain ⟨z, hzNb, hzi⟩ := mem_closure_iff.mp hyc Nb hNb hyNb
    rcases hsplit hzNb with (h | h) | h
    · exact h1 h (interior_subset hzi)
    · exact h2 h (interior_subset hzi)
    · exact h.2 hzi
  rcases subset_interior_or_subset_compl_of_disjoint_frontier hVc hApc hApS with hAp | hAp <;>
    rcases subset_interior_or_subset_compl_of_disjoint_frontier hVc hAmc hAmS with hAm | hAm
  · exact absurd ⟨hAp, hAm⟩ hnotboth
  · refine key Am Ap hAm (hAp.trans interior_subset) hAmc hAmO ?_ hclAm
    intro z hz
    rcases hsplit hz with (h | h) | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  · exact key Ap Am hAp (hAm.trans interior_subset) hApc hApO hsplit hclAp
  · exact absurd ⟨hAp, hAm⟩ hnotnone


theorem mem_interior_union_of_inter_frontier_eq {P Y O : Set M}
    (hP : IsBicollared (frontier P)) [LocallyConnectedSpace (frontier P)]
    (hPc : IsClosed P) (hYc : IsClosed Y) (hPreg : P ⊆ closure (interior P))
    (hYreg : Y ⊆ closure (interior Y)) (hO : IsOpen O)
    (hPY : O ∩ frontier P = O ∩ frontier Y)
    (hint : Disjoint (interior P) (interior Y)) {y : M} (hyO : y ∈ O)
    (hy : y ∈ frontier P) : y ∈ interior (P ∪ Y) := by
  have hyY : y ∈ frontier Y := (hPY.subset ⟨hyO, hy⟩).2
  have hRO : O ∩ frontier Y ⊆ P := by
    intro z hz
    exact hPc.frontier_subset (hPY.symm.subset hz).2
  have hyR : y ∈ closure (interior Y) := hYreg (hYc.frontier_subset hyY)
  obtain ⟨U, hU, -, hUV⟩ :=
    IsBicollared.exists_mem_nhds_of_inter_frontier_subset hP hPc hYc hPreg hO hRO
      hint.symm hyO hyR hy
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset hU fun z hz => by
      by_cases hzP : z ∈ P
      · exact Or.inl hzP
      · exact Or.inr (interior_subset (hUV ⟨hz, hzP⟩)))

end DifferentialGeometry.Topology
