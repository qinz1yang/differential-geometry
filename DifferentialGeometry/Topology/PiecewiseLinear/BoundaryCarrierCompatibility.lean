/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryCrossingChart
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryBranchCrosscut
public import DifferentialGeometry.Topology.PiecewiseLinear.ModelSlideLong

@[expose] public section

section BoundaryDoubleCrossingChart

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem frontier_image_halfSpace_iff
    {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (e : OpenPartialHomeomorph X F) (ℓ : F →L[ℝ] ℝ)
    (hℓ : ℓ ≠ 0) {x : X} (hx : x ∈ e.source) :
    x ∈ frontier (e.symm '' (e.target ∩ {z | 0 ≤ ℓ z})) ↔
      x ∈ e.symm '' (e.target ∩ {z | ℓ z = 0}) := by
  have himage (S : Set F) : e.IsImage (e.symm '' (e.target ∩ S)) S := by
    intro y hy
    constructor
    · intro hS
      exact ⟨e y, ⟨e.map_source hy, hS⟩, e.left_inv hy⟩
    · rintro ⟨z, ⟨hzt, hzS⟩, hzy⟩
      have hze : z = e y := by
        have h := congrArg e hzy
        rwa [e.right_inv hzt] at h
      exact hze ▸ hzS
  have hsurj : Function.Surjective ℓ := ℓ.toLinearMap.surjective (by
    intro h
    apply hℓ
    ext z
    exact LinearMap.congr_fun h z)
  have hfront : frontier {z | 0 ≤ ℓ z} = {z | ℓ z = 0} := by
    change frontier (ℓ ⁻¹' Ici 0) = _
    rw [ℓ.frontier_preimage hsurj, frontier_Ici]
    rfl
  have h := (himage {z | 0 ≤ ℓ z}).frontier hx
  rw [hfront] at h
  exact h.symm.trans (himage {z | ℓ z = 0} hx)

theorem HasPLBoundaryCrossingAt.not_eventuallyEq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M A B : Set F} {y : F} (hcross : HasPLBoundaryCrossingAt M A B y) :
    ¬A =ᶠ[𝓝 y] B := by
  intro hAB
  have hW : {z | z ∈ A ↔ z ∈ B} ∈ 𝓝 y := by
    filter_upwards [hAB] with z hz
    exact iff_of_eq hz
  obtain ⟨e, hye, heW, he0, _, _, _, _, hA, hB, _⟩ :=
    hcross.exists_openPartialHomeomorph_halfSpace hW
  have htarget : e.target ∈ 𝓝 (0 : ℝ × ℝ × ℝ) :=
    e.open_target.mem_nhds (he0 ▸ e.map_source hye)
  have hcont : Continuous (fun t : ℝ => (t, (0 : ℝ), t)) :=
    continuous_id.prodMk (continuous_const.prodMk continuous_id)
  have htend : Filter.Tendsto (fun t : ℝ => (t, (0 : ℝ), t)) (𝓝[>] 0)
      (𝓝 (0 : ℝ × ℝ × ℝ)) := by
    convert (hcont.tendsto 0).mono_left nhdsWithin_le_nhds using 1
  obtain ⟨t, ht, hpos⟩ := ((htend.eventually_mem htarget).and self_mem_nhdsWithin).exists
  have hsrc : e.symm (t, 0, t) ∈ e.source := e.map_target ht
  have hmemB : e.symm (t, 0, t) ∈ B := (hB hsrc).mp (by
    change (e (e.symm (t, 0, t))).2.1 = 0 ∧ 0 ≤ (e (e.symm (t, 0, t))).1
    rw [e.right_inv ht]
    exact ⟨rfl, hpos.le⟩)
  have hmemA : e.symm (t, 0, t) ∈ A := (heW hsrc).mpr hmemB
  have hzero := ((hA hsrc).mpr hmemA).1
  rw [e.right_inv ht] at hzero
  exact hpos.ne' hzero

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem HasPLBoundaryDoubleCrossingAt.exists_openPartialHomeomorph_doublePointSet
    {f : E → F} {P : Set E} {M W : Set F} {y : F}
    (hD : HasPLBoundaryDoubleCrossingAt f P M y) (hW : W ∈ 𝓝 y) :
    ∃ (A B : Set E) (e : OpenPartialHomeomorph F (ℝ × ℝ × ℝ)),
      A ⊆ P ∧ B ⊆ P ∧ Disjoint A B ∧
        IsPLHomeomorphOn f A (f '' A) ∧ IsPLHomeomorphOn f B (f '' B) ∧
          y ∈ e.source ∧ e.source ⊆ W ∧ e y = 0 ∧
            IsPiecewiseAffineOn e e.source ∧ IsPiecewiseAffineOn e.symm e.target ∧
              e.IsImage M {z | 0 ≤ z.1} ∧ e.IsImage (frontier M) {z | z.1 = 0} ∧
                e.IsImage (f '' A) {z | z.2.2 = 0 ∧ 0 ≤ z.1} ∧
                  e.IsImage (f '' B) {z | z.2.1 = 0 ∧ 0 ≤ z.1} ∧
                    e.IsImage (doublePointSet f P) {z | z.2 = 0 ∧ 0 ≤ z.1} ∧
                      ∀ z ∈ e.source, P ∩ f ⁻¹' {z} ⊆ A ∪ B := by
  obtain ⟨a, b, A, B, ha, hb, hfa, hfb, hAP, hBP, hdis, hA, hB, hfA, hfB,
    hcross, hcover⟩ := hD
  obtain ⟨O, hOsub, hO, hyO⟩ := mem_nhds_iff.mp hcover
  obtain ⟨e, hye, heW, he0, he, hei, hM, hBd, hAe, hBe, hABe⟩ :=
    hcross.exists_openPartialHomeomorph_halfSpace (Filter.inter_mem hW (hO.mem_nhds hyO))
  have hcover' : ∀ z ∈ e.source, P ∩ f ⁻¹' {z} ⊆ A ∪ B :=
    fun z hz => hOsub (heW hz).2
  refine ⟨A, B, e, hAP, hBP, hdis, hfA, hfB, hye, heW.trans inter_subset_left,
    he0, he, hei, hM, hBd, hAe, hBe, ?_, hcover'⟩
  intro z hz
  exact (hABe hz).trans (mem_doublePointSet_iff_mem_image_inter_of_injOn f hAP hBP hdis
    hfA.bijOn.injOn hfB.bijOn.injOn (hcover' z hz)).symm

theorem HasPLBoundaryDoubleCrossingAt.exists_openPartialHomeomorph_doublePointSet_of_halfSpace_chart
    {f : E → F} {P : Set E} (e : OpenPartialHomeomorph F F) (ℓ : F →L[ℝ] ℝ)
    (hℓ : ℓ ≠ 0) {y : F} (hy : y ∈ e.source)
    (hD : HasPLBoundaryDoubleCrossingAt f P (e.symm '' (e.target ∩ {z | 0 ≤ ℓ z})) y)
    {W : Set F} (hW : W ∈ 𝓝 y) :
    ∃ (A B : Set E) (j : OpenPartialHomeomorph F (ℝ × ℝ × ℝ)),
      A ⊆ P ∧ B ⊆ P ∧ Disjoint A B ∧
        IsPLHomeomorphOn f A (f '' A) ∧ IsPLHomeomorphOn f B (f '' B) ∧
          y ∈ j.source ∧ j.source ⊆ W ∩ e.source ∧ j y = 0 ∧
            IsPiecewiseAffineOn j j.source ∧ IsPiecewiseAffineOn j.symm j.target ∧
              j.IsImage (e.symm '' (e.target ∩ {z | 0 ≤ ℓ z})) {z | 0 ≤ z.1} ∧
                j.IsImage (e.symm '' (e.target ∩ {z | ℓ z = 0})) {z | z.1 = 0} ∧
                  j.IsImage (f '' A) {z | z.2.2 = 0 ∧ 0 ≤ z.1} ∧
                    j.IsImage (f '' B) {z | z.2.1 = 0 ∧ 0 ≤ z.1} ∧
                      j.IsImage (doublePointSet f P) {z | z.2 = 0 ∧ 0 ≤ z.1} ∧
                        ∀ z ∈ j.source, P ∩ f ⁻¹' {z} ⊆ A ∪ B := by
  obtain ⟨A, B, j, hAP, hBP, hdis, hfA, hfB, hyj, hjW, hj0, hj, hji,
    hM, hBd, hA, hB, hdouble, hcover⟩ :=
    hD.exists_openPartialHomeomorph_doublePointSet
      (Filter.inter_mem hW (e.open_source.mem_nhds hy))
  refine ⟨A, B, j, hAP, hBP, hdis, hfA, hfB, hyj, hjW, hj0, hj, hji, hM, ?_,
    hA, hB, hdouble, hcover⟩
  intro z hz
  exact (hBd hz).trans (frontier_image_halfSpace_iff e ℓ hℓ (hjW hz).2)

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryDoubleCrossingChart

section BoundarySlideVacuity

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem NormalSingularCellData.branchCarrier_inter_boundary_nontrivial_of_isBoundaryBranch
    [T2Space M] (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} (hc : hD.singularSet.IsBoundaryBranch c) :
    (hD.singularSet.branchCarrier c ∩ BdM).Nontrivial := by
  obtain ⟨A, C, -, -, -, hcover, hAcoord, -, -, ⟨p, q, hcut⟩, -⟩ :=
    hD.exists_two_isCrosscuts_branchPreimage_of_boundaryBranch_with_coordinate hc
  obtain ⟨f, -, hinj, hfA, hf0, hf1⟩ := hcut.arc
  have hpA : p ∈ A := by
    rw [← hfA]
    exact ⟨0, unitInterval.zero_mem, hf0⟩
  have hqA : q ∈ A := by
    rw [← hfA]
    exact ⟨1, unitInterval.one_mem, hf1⟩
  have hpq : p ≠ q := fun h =>
    zero_ne_one (hinj unitInterval.zero_mem unitInterval.one_mem (hf0.trans (h.trans hf1.symm)))
  have hAsub : A ⊆ hD.branchPreimage c := by
    rw [hcover]
    exact subset_union_left
  have hDinjA : InjOn D A := by
    intro x hx z hz hxz
    apply hAcoord.bijOn.injOn hx hz
    apply (hD.singularSet.branchPieceIn c).bijOn.injOn
      (hAcoord.bijOn.mapsTo hx) (hAcoord.bijOn.mapsTo hz)
    calc
      (hD.singularSet.branchPieceIn c).map (hD.branchCoordinate c x) = D x :=
        hD.branchPieceIn_map_branchCoordinate c (hAsub hx)
      _ = D z := hxz
      _ = (hD.singularSet.branchPieceIn c).map (hD.branchCoordinate c z) :=
        (hD.branchPieceIn_map_branchCoordinate c (hAsub hz)).symm
  have hbd : ∀ z ∈ frontier D.domain, D z ∈ BdM := by
    intro z hz
    have hmem : D z ∈ Set.range D.boundary := ⟨⟨z, hz⟩, D.boundary_apply ⟨z, hz⟩⟩
    rw [← hD.image_inter_boundary] at hmem
    exact hmem.2
  exact ⟨D p, ⟨(hAsub hpA).2, hbd p hcut.left_mem⟩, D q, ⟨(hAsub hqA).2, hbd q hcut.right_mem⟩,
    fun h => hpq (hDinjA hpA hqA h)⟩

theorem NormalSingularCellData.branchCarrier_inter_boundary_subsingleton_of_slide_chart
    (hD : NormalSingularCellData D BdM B) (cb : hD.singularSet.Branch)
    {W : Set M} {P Pc Q : Set (EuclideanSpace ℝ (Fin 2))} {R a b c : ℝ}
    (E : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ))
    (hesrc : e.source ⊆ E.target)
    (hAt : slideBandA c ⊆ e.target) (hBt : slideBandQ a b ⊆ e.target)
    (hSK : hD.singularSet.branchCarrier cb ⊆ E.symm '' (e.symm '' slideSupportLong R))
    (hW : W ∈ 𝓝ˢ (E.symm '' (e.symm '' slideSupportLong R)))
    (hA : D '' P ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandA c))
    (hB : D '' Q ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandQ a b))
    (hdom : P ∪ Pc = D.domain) (hinjP : InjOn D P) (hinjQ : InjOn D (Q ∩ D ⁻¹' W))
    (hPcQ : Pc ∩ D ⁻¹' W ⊆ Q)
    {Bd₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hBdE : ∀ x ∈ E.source, x ∈ BdM ↔ E x ∈ Bd₁)
    (hBd₁ : ∀ y ∈ e.source, y ∈ Bd₁ ↔ (e y).1 = 0) :
    (hD.singularSet.branchCarrier cb ∩ BdM).Subsingleton := by
  have hpt : ∀ y ∈ hD.singularSet.branchCarrier cb, y ∈ BdM →
      y = E.symm (e.symm ((0 : ℝ), (0 : ℝ), (0 : ℝ))) := by
    intro y hy hyBd
    have hysupp := hSK hy
    have hyW : y ∈ W := subset_of_mem_nhdsSet hW hysupp
    obtain ⟨x, hx, z, hz, hxz, hxy, hzy⟩ :=
      hD.singularSet.branchCarrier_subset_doublePointSet cb hy
    have hside : ∀ u v, u ∈ D.domain → v ∈ D.domain → D u = y → D v = y →
        u ∈ P → v ∉ P → y ∈ D '' P ∧ y ∈ D '' Q := by
      intro u v _ hv huy hvy huP hvP
      have hvPc : v ∈ Pc := by
        rw [← hdom] at hv
        exact hv.resolve_left hvP
      have hvW : v ∈ D ⁻¹' W := by
        change D v ∈ W
        rw [hvy]
        exact hyW
      exact ⟨⟨u, huP, huy⟩, ⟨v, hPcQ ⟨hvPc, hvW⟩, hvy⟩⟩
    have hPQ : y ∈ D '' P ∧ y ∈ D '' Q := by
      by_cases hxP : x ∈ P
      · by_cases hzP : z ∈ P
        · exact absurd (hinjP hxP hzP (hxy.trans hzy.symm)) hxz
        · exact hside x z hx hz hxy hzy hxP hzP
      · by_cases hzP : z ∈ P
        · exact hside z x hz hx hzy hxy hzP hxP
        · have hxPc : x ∈ Pc := by
            rw [← hdom] at hx
            exact hx.resolve_left hxP
          have hzPc : z ∈ Pc := by
            rw [← hdom] at hz
            exact hz.resolve_left hzP
          have hxW : x ∈ D ⁻¹' W := by
            change D x ∈ W
            rw [hxy]
            exact hyW
          have hzW : z ∈ D ⁻¹' W := by
            change D z ∈ W
            rw [hzy]
            exact hyW
          exact absurd (hinjQ ⟨hPcQ ⟨hxPc, hxW⟩, hxW⟩ ⟨hPcQ ⟨hzPc, hzW⟩, hzW⟩
            (hxy.trans hzy.symm)) hxz
    obtain ⟨_, ⟨pa, hpa, rfl⟩, hpay⟩ := hA ⟨hPQ.1, hysupp⟩
    obtain ⟨_, ⟨qb, hqb, rfl⟩, hqby⟩ := hB ⟨hPQ.2, hysupp⟩
    have hpaT : pa ∈ e.target := hAt hpa
    have hqbT : qb ∈ e.target := hBt hqb
    have hpaE : e.symm pa ∈ E.target := hesrc (e.map_target hpaT)
    have hqbE : e.symm qb ∈ E.target := hesrc (e.map_target hqbT)
    have heq : e.symm pa = e.symm qb := by
      rw [← E.right_inv hpaE, ← E.right_inv hqbE, hpay, hqby]
    have hpq : pa = qb := by
      rw [← e.right_inv hpaT, ← e.right_inv hqbT, heq]
    have hy1 : pa.1 = 0 := by
      have hyE : y ∈ E.source := by
        rw [← hpay]
        exact E.map_target hpaE
      have hEy : E y = e.symm pa := by
        rw [← hpay]
        exact E.right_inv hpaE
      have h := (hBdE y hyE).mp hyBd
      rw [hEy, hBd₁ _ (e.map_target hpaT), e.right_inv hpaT] at h
      exact h
    have hy21 : pa.2.1 = 0 := by
      rw [hpq]
      exact hqb.1
    have hy22 : pa.2.2 = 0 := hpa.1
    have hpa0 : pa = ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := Prod.ext hy1 (Prod.ext hy21 hy22)
    rw [← hpay, hpa0]
  intro y₁ hy₁ y₂ hy₂
  rw [hpt y₁ hy₁.1 hy₁.2, hpt y₂ hy₂.1 hy₂.2]

theorem NormalSingularCellData.not_boundary_slide_chart_of_isBoundaryBranch
    [T2Space M] (hD : NormalSingularCellData D BdM B)
    {cb : hD.singularSet.Branch} (hc : hD.singularSet.IsBoundaryBranch cb)
    {W : Set M} {P Pc Q : Set (EuclideanSpace ℝ (Fin 2))} {R a b c : ℝ}
    (E : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ))
    (hesrc : e.source ⊆ E.target)
    (hAt : slideBandA c ⊆ e.target) (hBt : slideBandQ a b ⊆ e.target)
    (hSK : hD.singularSet.branchCarrier cb ⊆ E.symm '' (e.symm '' slideSupportLong R))
    (hW : W ∈ 𝓝ˢ (E.symm '' (e.symm '' slideSupportLong R)))
    (hA : D '' P ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandA c))
    (hB : D '' Q ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandQ a b))
    (hdom : P ∪ Pc = D.domain) (hinjP : InjOn D P) (hinjQ : InjOn D (Q ∩ D ⁻¹' W))
    (hPcQ : Pc ∩ D ⁻¹' W ⊆ Q)
    {Bd₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hBdE : ∀ x ∈ E.source, x ∈ BdM ↔ E x ∈ Bd₁)
    (hBd₁ : ∀ y ∈ e.source, y ∈ Bd₁ ↔ (e y).1 = 0) : False :=
  (hD.branchCarrier_inter_boundary_nontrivial_of_isBoundaryBranch hc).not_subsingleton
    (hD.branchCarrier_inter_boundary_subsingleton_of_slide_chart cb E e hesrc hAt hBt hSK hW
      hA hB hdom hinjP hinjQ hPcQ hBdE hBd₁)

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundarySlideVacuity

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem not_mem_interior_image_of_boundaryDoubleCrossing
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {P : Set E} {N : Set F} {y : F}
    (hcross : HasPLBoundaryDoubleCrossingAt f P N y) : y ∉ interior (f '' P) := by
  obtain ⟨A, B, e, _, _, _, _, _, hye, _, he0, _, _, hN, _, hA, hB, _, hcover⟩ :=
    hcross.exists_openPartialHomeomorph_doublePointSet (W := univ) Filter.univ_mem
  intro hyint
  have hNnhds : N ∈ 𝓝 y := by
    filter_upwards [e.open_source.mem_nhds hye, mem_interior_iff_mem_nhds.mp hyint]
      with z hzs hz
    obtain ⟨x, hx, hxz⟩ := hz
    rcases hcover z hzs ⟨hx, hxz⟩ with hxA | hxB
    · exact (hN hzs).mp ((hA hzs).mpr ⟨x, hxA, hxz⟩).2
    · exact (hN hzs).mp ((hB hzs).mpr ⟨x, hxB, hxz⟩).2
  have hzero : (0 : ℝ × ℝ × ℝ) ∈ interior {z : ℝ × ℝ × ℝ | 0 ≤ z.1} := by
    rw [← he0]
    exact (hN.interior hye).mpr (mem_interior_iff_mem_nhds.mpr hNnhds)
  have hinterior : interior {z : ℝ × ℝ × ℝ | 0 ≤ z.1} = {z | 0 < z.1} := by
    change interior ((Prod.fst : ℝ × ℝ × ℝ → ℝ) ⁻¹' Ici 0) = _
    rw [← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst, interior_Ici]
    rfl
  rw [hinterior] at hzero
  exact lt_irrefl (0 : ℝ) hzero

private theorem not_isImage_of_mem_closure_compl
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C Bd : Set X} {x : X} (hC : IsClosed C) (hx : x ∈ closure Cᶜ) (hCB : Cᶜ ⊆ Bd)
    (e : OpenPartialHomeomorph X Y) (hxe : x ∈ e.source)
    {Q : Set Y} (hQ : interior Q = ∅) : ¬e.IsImage Bd Q := by
  intro himage
  obtain ⟨z, hze, hzC⟩ := mem_closure_iff.mp hx e.source e.open_source hxe
  have hzBd : z ∈ interior Bd := interior_maximal hCB hC.isOpen_compl hzC
  have hzQ := (himage.interior hze).mpr hzBd
  rw [hQ] at hzQ
  exact hzQ

private theorem interior_slab_ends_eq_empty (r s : ℝ) :
    interior {z : ℝ × ℝ × ℝ | z.1 = r ∨ z.1 = s} = ∅ := by
  change interior ((Prod.fst : ℝ × ℝ × ℝ → ℝ) ⁻¹' ({r} ∪ {s})) = ∅
  rw [← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
    interior_union_isClosed_of_interior_empty isClosed_singleton (interior_singleton s),
    interior_singleton r, preimage_empty]

namespace NormalSingularCellData

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

private def of_boundary_eqOn_image (hD : NormalSingularCellData D BdM B) {Bd : Set M}
    (hBd : ∀ y ∈ D '' D.domain, y ∈ Bd ↔ y ∈ BdM) : NormalSingularCellData D Bd B where
  locallyInjective := hD.locallyInjective
  fiber_le_two := hD.fiber_le_two
  boundary_image_subset := hD.boundary_image_subset
  image_inter_boundary := by
    rw [← hD.image_inter_boundary]
    ext y
    exact and_congr_right fun hy => hBd y hy
  singularSet := {
    carrier := hD.singularSet.carrier
    piece := hD.singularSet.piece
    complex := hD.singularSet.complex
    finite_faces := hD.singularSet.finite_faces
    faces_subset := hD.singularSet.faces_subset
    isManifoldWithBoundary := hD.singularSet.isManifoldWithBoundary
    map_space := hD.singularSet.map_space
    map_boundary := by
      rw [hD.singularSet.map_boundary]
      ext y
      apply and_congr_right
      intro hy
      have hyimage : y ∈ D '' D.domain := by
        obtain ⟨x, hx, _, _, _, hxy, _⟩ := hy
        exact ⟨x, hx, hxy⟩
      exact (hBd y hyimage).symm }
  crossing := by
    intro y hy
    obtain ⟨e, he, hye, hcross⟩ := hD.crossing y hy
    refine ⟨e, he, hye, ?_⟩
    have hyimage : y ∈ D '' D.domain := by
      obtain ⟨x, hx, _, _, _, hxy, _⟩ := hy
      exact ⟨x, hx, hxy⟩
    have hmem (Q : Set M) : e y ∈ e '' (e.source ∩ Q) ↔ y ∈ Q := by
      constructor
      · rintro ⟨z, ⟨hz, hzQ⟩, hzy⟩
        exact e.injOn hz hye hzy ▸ hzQ
      · exact fun hyQ => ⟨y, ⟨hye, hyQ⟩, rfl⟩
    have hiff : e y ∈ e '' (e.source ∩ Bd) ↔ e y ∈ e '' (e.source ∩ BdM) := by
      rw [hmem, hmem]
      exact hBd y hyimage
    rcases hcross with ⟨hyBd, N, hcross⟩ | ⟨hyBd, hcross⟩
    · exact Or.inl ⟨hiff.mpr hyBd, N, hcross⟩
    · exact Or.inr ⟨fun h => hyBd (hiff.mp h), hcross⟩

theorem not_mem_interior_image_of_mem_doublePointSet_boundary
    (hD : NormalSingularCellData D BdM B) {y : M}
    (hyd : y ∈ doublePointSet D D.domain) (hyBd : y ∈ BdM) :
    y ∉ interior (D '' D.domain) := by
  obtain ⟨e, he, hye, hcross⟩ := hD.crossing y hyd
  have hyBd' : e y ∈ e '' (e.source ∩ BdM) := ⟨y, ⟨hye, hyBd⟩, rfl⟩
  obtain ⟨N, hcross⟩ : ∃ N, HasPLBoundaryDoubleCrossingAt (e ∘ D)
      (D.domain ∩ D ⁻¹' e.source) N (e y) := by
    rcases hcross with ⟨_, N, h⟩ | ⟨h, _⟩
    · exact ⟨N, h⟩
    · exact (h hyBd').elim
  intro hyint
  have hnhds : e.source ∩ D '' D.domain ∈ 𝓝 y :=
    Filter.inter_mem (e.open_source.mem_nhds hye) (mem_interior_iff_mem_nhds.mp hyint)
  have himage : (e ∘ D) '' (D.domain ∩ D ⁻¹' e.source) =
      e '' (e.source ∩ D '' D.domain) := by
    rw [image_comp, image_inter_preimage, inter_comm]
  apply not_mem_interior_image_of_boundaryDoubleCrossing hcross
  apply mem_interior_iff_mem_nhds.mpr
  rw [himage]
  exact e.image_mem_nhds hye hnhds

theorem exists_boundary_extension_not_isImage_slab_ends [T2Space M]
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    (hc : hD.singularSet.IsBoundaryBranch c) :
    ∃ hD' : NormalSingularCellData D (BdM ∪ (D '' D.domain)ᶜ) B,
      ∃ c' : hD'.singularSet.Branch, hD'.singularSet.IsBoundaryBranch c' ∧
        hD'.singularSet.branchCarrier c' = hD.singularSet.branchCarrier c ∧
        ∃ y ∈ hD.singularSet.branchCarrier c ∩ BdM,
          ∀ e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ), y ∈ e.source →
            ∀ r s : ℝ, ¬e.IsImage (BdM ∪ (D '' D.domain)ᶜ)
              {z : ℝ × ℝ × ℝ | z.1 = r ∨ z.1 = s} := by
  have hBd : ∀ y ∈ D '' D.domain, y ∈ BdM ∪ (D '' D.domain)ᶜ ↔ y ∈ BdM := by
    intro y hy
    simp only [mem_union, mem_compl_iff, not_true_eq_false, or_false, hy]
  let hD' := of_boundary_eqOn_image hD hBd
  let c' : hD'.singularSet.Branch := c
  have hc' : hD'.singularSet.IsBoundaryBranch c' := hc
  have hcarrier : hD'.singularSet.branchCarrier c' = hD.singularSet.branchCarrier c := rfl
  obtain ⟨y, hy, _, _, _⟩ :=
    hD.branchCarrier_inter_boundary_nontrivial_of_isBoundaryBranch hc
  refine ⟨hD', c', hc', hcarrier, y, hy, ?_⟩
  have hclosed : IsClosed (D '' D.domain) :=
    (D.isPLBall_domain.isPolyhedron.isCompact.image_of_continuousOn D.continuousOn).isClosed
  have hyclosure : y ∈ closure (D '' D.domain)ᶜ := by
    rw [closure_compl]
    exact hD.not_mem_interior_image_of_mem_doublePointSet_boundary
      (hD.singularSet.branchCarrier_subset_doublePointSet c hy.1) hy.2
  intro e hye r s
  exact not_isImage_of_mem_closure_compl hclosed hyclosure subset_union_right e hye
    (interior_slab_ends_eq_empty r s)

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
