/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.LocallyFinite
public import DifferentialGeometry.Topology.PiecewiseLinear.BallComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.BallStarring
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBoundaryBallTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.HoledSphereExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPiece

@[expose] public section

section HoledSphereClosed

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

open Classical in
theorem IsPLSphere.isClosed_holed_disk_family
    {ι : Type*} [Finite ι] {S : Set E} (hS : IsPLSphere 2 S)
    {D : ι → Set E} {q : ι → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDS : ∀ i, D i ⊆ S)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (i₀ : ι) :
    IsClosed (S \ ⋃ i, (D i \ q i '' stdSimplexBoundary 2)) := by
  classical
  obtain ⟨χ, Δ, hΔ, hχ, -, hχi⟩ := hS.exists_holed_chart hq hDS hdis i₀
  have hcD : ∀ i, q i '' stdSimplexBoundary 2 ⊆ D i := by
    intro i
    rintro _ ⟨x, hx, rfl⟩
    exact (hq i).bijOn.mapsTo hx.1
  have hint : ∀ i, i ≠ i₀ → interior (χ '' D i) =
      χ '' D i \ χ '' (q i '' stdSimplexBoundary 2) := by
    intro i hi
    have hcl : IsClosed (χ '' D i) :=
      (IsPLBall.of_isPLHomeomorphOn ⟨q i, hq i⟩ (hχi i hi).2.2.1).isPolyhedron.isClosed
    rw [(hχi i hi).2.2.2, hcl.frontier_eq, sdiff_sdiff_right_self,
      inter_eq_right.mpr interior_subset]
  obtain ⟨hPeq, hPC⟩ := image_sdiff_iUnion_sdiff_eq (S := S) i₀ hχ.bijOn rfl
    (fun i hi => (hχi i hi).1) hcD hint
  let A : {i // i ≠ i₀} → Set Plane := fun k => χ '' D k.1
  have hA : ∀ k, IsPLBall 2 (A k) := fun k =>
    IsPLBall.of_isPLHomeomorphOn ⟨q k.1, hq k.1⟩ (hχi k.1 k.2).2.2.1
  have hRpoly : IsPolyhedron (Δ \ ⋃ k, interior (A k)) :=
    hΔ.isPolyhedron.sdiff_iUnion_interior_of_isPLBall_of_finrank (n := 1) (by simp) hA
  have hRcompact : IsCompact (Δ \ ⋃ k, interior (A k)) := hRpoly.isCompact
  have hRsubset : Δ \ ⋃ k, interior (A k) ⊆ Δ := sdiff_subset
  have hRimage : Function.invFunOn χ (S \ (D i₀ \ q i₀ '' stdSimplexBoundary 2)) ''
      (Δ \ ⋃ k, interior (A k)) = S \ ⋃ i, (D i \ q i '' stdSimplexBoundary 2) := by
    rw [← hPeq, hχ.bijOn.injOn.invFunOn_image hPC]
  have hR : IsCompact (S \ ⋃ i, (D i \ q i '' stdSimplexBoundary 2)) := by
    rw [← hRimage]
    exact hRcompact.image_of_continuousOn (hχ.symm.isPiecewiseAffineOn.continuousOn.mono hRsubset)
  exact hR.isClosed

end DifferentialGeometry.Topology.PiecewiseLinear

end HoledSphereClosed

section LocallyFinitePLHomeomorphGluing

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPLHomeomorphOn_union_of_locallyFinite_pieces
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {A : Set E} {B : Set F} {K : Set E}
    {Y : Set F} {P : ι → Set E} {Q : ι → Set F} {F₀ : E → F}
    {f : ι → E → F} (hA : IsClosed A) (hB : IsClosed B)
    (hPclosed : ∀ i, IsClosed (P i)) (hQclosed : ∀ i, IsClosed (Q i))
    (hF : IsPLHomeomorphOn F₀ A B)
    (hf : ∀ i, IsPLHomeomorphOn (f i) (P i) (Q i))
    (hbase : ∀ i, EqOn F₀ (f i) (A ∩ P i))
    (hbaseMeet : ∀ i, F₀ '' (A ∩ P i) = B ∩ Q i)
    (hcompat : ∀ i j, EqOn (f i) (f j) (P i ∩ P j))
    (hmeet : ∀ i j, f i '' (P i ∩ P j) = Q i ∩ Q j)
    (hK : A ∪ ⋃ i, P i = K) (hY : B ∪ ⋃ i, Q i = Y)
    (hsourceLocal : ∀ x ∈ K, ∃ U ∈ 𝓝 x,
      {i | (P i ∩ U).Nonempty}.Finite)
    (htargetLocal : ∀ y ∈ Y, ∃ U ∈ 𝓝 y,
      {i | (Q i ∩ U).Nonempty}.Finite) :
    ∃ G : E → F, IsPLHomeomorphOn G K Y ∧ EqOn G F₀ A ∧
      ∀ i, EqOn G (f i) (P i) ∧ G '' P i = Q i := by
  classical
  let G : E → F := fun x =>
    if hx : x ∈ A then F₀ x
    else if hx' : ∃ i, x ∈ P i then f (Classical.choose hx') x
    else 0
  have hGEqA : EqOn G F₀ A := by
    intro x hx
    simp [G, hx]
  have hGEqP : ∀ i, EqOn G (f i) (P i) := by
    intro i x hx
    by_cases hxA : x ∈ A
    · rw [show G x = F₀ x by simp [G, hxA], hbase i ⟨hxA, hx⟩]
    · have hx' : ∃ j, x ∈ P j := ⟨i, hx⟩
      simp only [G, dite_eq_right hxA, dite_eq_left hx']
      exact hcompat _ i ⟨Classical.choose_spec hx', hx⟩
  have hGmaps : MapsTo G K Y := by
    intro x hx
    rw [← hK] at hx
    rcases hx with hxA | hxP
    · rw [hGEqA hxA]
      exact hY ▸ Or.inl (hF.bijOn.mapsTo hxA)
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxP
      rw [hGEqP i hxi]
      exact hY ▸ Or.inr (mem_iUnion.mpr ⟨i, (hf i).bijOn.mapsTo hxi⟩)
  have hcrossA : ∀ i, ∀ x ∈ A, ∀ y ∈ P i, G x = G y → x = y := by
    intro i x hxA y hy hxy
    have hyim : G y ∈ B ∩ Q i := by
      have hxB : G x ∈ B := by
        rw [hGEqA hxA]
        exact hF.bijOn.mapsTo hxA
      refine ⟨hxy ▸ hxB, ?_⟩
      · rw [hGEqP i hy]
        exact (hf i).bijOn.mapsTo hy
    obtain ⟨z, hz, hzy⟩ := (hbaseMeet i).symm.subset hyim
    have hxz : x = z := by
      apply hF.bijOn.injOn hxA hz.1
      calc
        F₀ x = G x := (hGEqA hxA).symm
        _ = G y := hxy
        _ = F₀ z := hzy.symm
    have hzy' : z = y := by
      apply (hf i).bijOn.injOn hz.2 hy
      calc
        f i z = F₀ z := (hbase i ⟨hz.1, hz.2⟩).symm
        _ = G y := hzy
        _ = f i y := hGEqP i hy
    exact hxz.trans hzy'
  have hcross : ∀ i j, ∀ x ∈ P i, ∀ y ∈ P j, G x = G y → x = y := by
    intro i j x hx y hy hxy
    have him : G x ∈ Q i ∩ Q j := by
      refine ⟨?_, ?_⟩
      · rw [hGEqP i hx]
        exact (hf i).bijOn.mapsTo hx
      · rw [hxy, hGEqP j hy]
        exact (hf j).bijOn.mapsTo hy
    obtain ⟨z, hz, hzx⟩ := (hmeet i j).symm.subset him
    have hxz : x = z := by
      apply (hf i).bijOn.injOn hx hz.1
      calc
        f i x = G x := (hGEqP i hx).symm
        _ = f i z := hzx.symm
    have hzy : z = y := by
      apply (hf j).bijOn.injOn hz.2 hy
      calc
        f j z = f i z := (hcompat i j hz).symm
        _ = G x := hzx
        _ = G y := hxy
        _ = f j y := hGEqP j hy
    exact hxz.trans hzy
  have hGinj : InjOn G K := by
    intro x hx y hy hxy
    rw [← hK] at hx hy
    rcases hx with hxA | hxP <;> rcases hy with hyA | hyP
    · exact hF.bijOn.injOn hxA hyA ((hGEqA hxA).symm.trans (hxy.trans (hGEqA hyA)))
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hyP
      exact (hcrossA j x hxA y hj hxy)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxP
      exact (hcrossA i y hyA x hi hxy.symm).symm
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxP
      obtain ⟨j, hj⟩ := mem_iUnion.mp hyP
      exact hcross i j x hi y hj hxy
  have hGsurj : SurjOn G K Y := by
    intro y hy
    rw [← hY] at hy
    rcases hy with hyB | hyQ
    · obtain ⟨x, hx, hxy⟩ := hF.bijOn.surjOn hyB
      exact ⟨x, hK ▸ Or.inl hx, (hGEqA hx).trans hxy⟩
    · obtain ⟨i, hyi⟩ := mem_iUnion.mp hyQ
      obtain ⟨x, hx, hxy⟩ := (hf i).bijOn.surjOn hyi
      exact ⟨x, hK ▸ Or.inr (mem_iUnion.mpr ⟨i, hx⟩), (hGEqP i hx).trans hxy⟩
  have hGbij : BijOn G K Y := ⟨hGmaps, hGinj, hGsurj⟩
  have hGfinite : ∀ s : Finset ι,
      IsPiecewiseAffineOn G (A ∪ ⋃ i ∈ s, P i) := by
    intro s
    have hAaff : IsPiecewiseAffineOn G A :=
      hF.isPiecewiseAffineOn.congr hGEqA
    induction s using Finset.induction_on with
    | empty => simpa using hAaff
    | @insert i s hi ih =>
        have hpiece : IsPiecewiseAffineOn G (P i) :=
          (hf i).isPiecewiseAffineOn.congr (hGEqP i)
        have hrestc : IsClosed (A ∪ ⋃ j ∈ s, P j) := by
          exact hA.union (isClosed_biUnion_finset fun j _ => hPclosed j)
        have hun := ih.union_of_isClosed hpiece hrestc (hPclosed i)
        simpa [Finset.set_biUnion_insert, union_assoc, union_left_comm, union_comm] using hun
  have hGpl : IsPiecewiseAffineOn G K := by
    intro x hx
    obtain ⟨U, hU, hfin⟩ := hsourceLocal x hx
    let s : Finset ι := hfin.toFinset
    have hxR : x ∈ A ∪ ⋃ i ∈ s, P i := by
      rw [← hK] at hx
      rcases hx with hxA | hxP
      · exact Or.inl hxA
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxP
        have hi : i ∈ s := hfin.mem_toFinset.mpr ⟨x, hxi, mem_of_mem_nhds hU⟩
        exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hxi⟩⟩)
    have hlocal := (hGfinite s) x hxR
    have heq : K ∩ U = (A ∪ ⋃ i ∈ s, P i) ∩ U := by
      apply Subset.antisymm
      · intro z hz
        rw [← hK] at hz
        rcases hz.1 with hzA | hzP
        · exact ⟨Or.inl hzA, hz.2⟩
        · obtain ⟨i, hzi⟩ := mem_iUnion.mp hzP
          have hi : i ∈ s := hfin.mem_toFinset.mpr ⟨z, hzi, hz.2⟩
          exact ⟨Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hzi⟩⟩), hz.2⟩
      · intro z hz
        have hzK : z ∈ K := by
          rw [← hK]
          rcases hz.1 with hzA | hzP
          · exact Or.inl hzA
          · obtain ⟨i, hzi⟩ := mem_iUnion.mp hzP
            obtain ⟨hi, hzi⟩ := mem_iUnion.mp hzi
            exact Or.inr (mem_iUnion.mpr ⟨i, hzi⟩)
        exact ⟨hzK, hz.2⟩
    have hlocal' := hlocal.inter_of_mem_nhds hU
    rw [← heq] at hlocal'
    exact hlocal'.of_inter_of_mem_nhds hU
  let H : F → E := Function.invFunOn G K
  have hHEqB : EqOn H (Function.invFunOn F₀ A) B := by
    intro y hy
    have hyY : y ∈ Y := hY ▸ Or.inl hy
    have hHy : H y ∈ K := hGbij.surjOn.mapsTo_invFunOn hyY
    have hFy : Function.invFunOn F₀ A y ∈ A :=
      hF.bijOn.surjOn.mapsTo_invFunOn hy
    apply hGinj hHy (hK ▸ Or.inl hFy)
    rw [hGbij.invOn_invFunOn.2 hyY, hGEqA hFy,
      hF.bijOn.invOn_invFunOn.2 hy]
  have hHEqQ : ∀ i, EqOn H (Function.invFunOn (f i) (P i)) (Q i) := by
    intro i y hy
    have hHy : H y ∈ K := hGbij.surjOn.mapsTo_invFunOn (hY ▸ Or.inr
      (mem_iUnion.mpr ⟨i, hy⟩))
    have hfy : Function.invFunOn (f i) (P i) y ∈ P i :=
      (hf i).bijOn.surjOn.mapsTo_invFunOn hy
    apply hGinj hHy (hK ▸ Or.inr (mem_iUnion.mpr ⟨i, hfy⟩))
    rw [hGbij.invOn_invFunOn.2 (hY ▸ Or.inr (mem_iUnion.mpr ⟨i, hy⟩)),
      hGEqP i hfy, (hf i).bijOn.invOn_invFunOn.2 hy]
  have hHfinite : ∀ s : Finset ι,
      IsPiecewiseAffineOn H (B ∪ ⋃ i ∈ s, Q i) := by
    intro s
    have hBaff : IsPiecewiseAffineOn H B :=
      hF.isPiecewiseAffineOn_invFunOn.congr hHEqB
    induction s using Finset.induction_on with
    | empty => simpa using hBaff
    | @insert i s hi ih =>
        have hpiece : IsPiecewiseAffineOn H (Q i) :=
          (hf i).isPiecewiseAffineOn_invFunOn.congr (hHEqQ i)
        have hrestc : IsClosed (B ∪ ⋃ j ∈ s, Q j) := by
          exact hB.union (isClosed_biUnion_finset fun j _ => hQclosed j)
        have hun := ih.union_of_isClosed hpiece hrestc (hQclosed i)
        simpa [Finset.set_biUnion_insert, union_assoc, union_left_comm, union_comm] using hun
  have hHpl : IsPiecewiseAffineOn H Y := by
    intro y hy
    obtain ⟨U, hU, hfin⟩ := htargetLocal y hy
    let s : Finset ι := hfin.toFinset
    have hyR : y ∈ B ∪ ⋃ i ∈ s, Q i := by
      rw [← hY] at hy
      rcases hy with hyB | hyQ
      · exact Or.inl hyB
      · obtain ⟨i, hyi⟩ := mem_iUnion.mp hyQ
        have hi : i ∈ s := hfin.mem_toFinset.mpr ⟨y, hyi, mem_of_mem_nhds hU⟩
        exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hyi⟩⟩)
    have hlocal := (hHfinite s) y hyR
    have heq : Y ∩ U = (B ∪ ⋃ i ∈ s, Q i) ∩ U := by
      apply Subset.antisymm
      · intro z hz
        rw [← hY] at hz
        rcases hz.1 with hzB | hzQ
        · exact ⟨Or.inl hzB, hz.2⟩
        · obtain ⟨i, hzi⟩ := mem_iUnion.mp hzQ
          have hi : i ∈ s := hfin.mem_toFinset.mpr ⟨z, hzi, hz.2⟩
          exact ⟨Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hzi⟩⟩), hz.2⟩
      · intro z hz
        have hzY : z ∈ Y := by
          rw [← hY]
          rcases hz.1 with hzB | hzQ
          · exact Or.inl hzB
          · obtain ⟨i, hzi⟩ := mem_iUnion.mp hzQ
            obtain ⟨hi, hzi⟩ := mem_iUnion.mp hzi
            exact Or.inr (mem_iUnion.mpr ⟨i, hzi⟩)
        exact ⟨hzY, hz.2⟩
    have hlocal' := hlocal.inter_of_mem_nhds hU
    rw [← heq] at hlocal'
    exact hlocal'.of_inter_of_mem_nhds hU
  refine ⟨G, ⟨hGbij, hGpl, hHpl⟩, hGEqA, ?_⟩
  · intro i
    refine ⟨hGEqP i, ?_⟩
    calc
      G '' P i = f i '' P i := image_congr (hGEqP i)
      _ = Q i := (hf i).image_eq

end DifferentialGeometry.Topology.PiecewiseLinear

end LocallyFinitePLHomeomorphGluing

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem holed_disk_inter_eq {X ι : Type*} {S : Set X} {D J : ι → Set X}
    (hDS : ∀ i, D i ⊆ S) (hJD : ∀ i, J i ⊆ D i)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) (i : ι) :
    (S \ ⋃ j, (D j \ J j)) ∩ D i = J i := by
  apply Subset.antisymm
  · intro x hx
    by_contra hxJ
    exact hx.1.2 (mem_iUnion.mpr ⟨i, hx.2, hxJ⟩)
  · intro x hx
    refine ⟨⟨hDS i (hJD i hx), ?_⟩, hJD i hx⟩
    intro hhole
    obtain ⟨j, hj⟩ := mem_iUnion.mp hhole
    by_cases hji : j = i
    · subst j
      exact hj.2 hx
    · exact disjoint_left.mp (hdis hji) hj.1 (hJD i hx)

private theorem holed_disk_cover {X ι : Type*} {S : Set X} {D J : ι → Set X}
    (hDS : ∀ i, D i ⊆ S) : (S \ ⋃ i, (D i \ J i)) ∪ ⋃ i, D i = S := by
  apply Subset.antisymm (union_subset sdiff_subset (iUnion_subset hDS))
  intro x hx
  by_cases hD : ∃ i, x ∈ D i
  · exact Or.inr (mem_iUnion.mpr hD)
  · refine Or.inl ⟨hx, ?_⟩
    intro hhole
    obtain ⟨i, hi⟩ := mem_iUnion.mp hhole
    exact hD ⟨i, hi.1⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem IsPLSphere.exists_isPLHomeomorphOn_glue_holed_disks
    {ι : Type*} [Finite ι] {S : Set E} {S' : Set F}
    (hS : IsPLSphere 2 S) (hS' : IsPLSphere 2 S')
    {D : ι → Set E} {D' : ι → Set F}
    {q : ι → (Fin 3 → ℝ) → E} {q' : ι → (Fin 3 → ℝ) → F}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hq' : ∀ i, IsPLHomeomorphOn (q' i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D' i))
    (hDS : ∀ i, D i ⊆ S) (hD'S' : ∀ i, D' i ⊆ S')
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hdis' : Pairwise fun i j => Disjoint (D' i) (D' j))
    {G₀ : E → F} {f : ι → E → F}
    (hG₀ : IsPLHomeomorphOn G₀ (S \ ⋃ i, (D i \ q i '' stdSimplexBoundary 2))
      (S' \ ⋃ i, (D' i \ q' i '' stdSimplexBoundary 2)))
    (hf : ∀ i, IsPLHomeomorphOn (f i) (D i) (D' i))
    (hmatch : ∀ i, EqOn G₀ (f i) (q i '' stdSimplexBoundary 2)) :
    ∃ G : E → F, IsPLHomeomorphOn G S S' ∧
      EqOn G G₀ (S \ ⋃ i, (D i \ q i '' stdSimplexBoundary 2)) ∧
      ∀ i, EqOn G (f i) (D i) := by
  classical
  let J : ι → Set E := fun i => q i '' stdSimplexBoundary 2
  let J' : ι → Set F := fun i => q' i '' stdSimplexBoundary 2
  let R := S \ ⋃ i, (D i \ J i)
  let R' := S' \ ⋃ i, (D' i \ J' i)
  have hJD : ∀ i, J i ⊆ D i := by
    rintro i _ ⟨x, hx, rfl⟩
    exact (hq i).bijOn.mapsTo hx.1
  have hJ'D' : ∀ i, J' i ⊆ D' i := by
    rintro i _ ⟨x, hx, rfl⟩
    exact (hq' i).bijOn.mapsTo hx.1
  have hRDi : ∀ i, R ∩ D i = J i := holed_disk_inter_eq hDS hJD hdis
  have hR'D'i : ∀ i, R' ∩ D' i = J' i := holed_disk_inter_eq hD'S' hJ'D' hdis'
  have hRc : IsClosed R := by
    by_cases hne : Nonempty ι
    · exact hS.isClosed_holed_disk_family hq hDS hdis (Classical.choice hne)
    · let _ : IsEmpty ι := ⟨fun i => hne ⟨i⟩⟩
      simpa [R] using hS.isPolyhedron.isClosed
  have hR'c : IsClosed R' := by
    by_cases hne : Nonempty ι
    · exact hS'.isClosed_holed_disk_family hq' hD'S' hdis' (Classical.choice hne)
    · let _ : IsEmpty ι := ⟨fun i => hne ⟨i⟩⟩
      simpa [R'] using hS'.isPolyhedron.isClosed
  have hfJ : ∀ i, f i '' J i = J' i := by
    intro i
    have h := IsPLHomeomorphOn.image_stdSimplexBoundary_congr
      (m := 1) ((hq i).trans (hf i)) (hq' i)
    simpa only [image_comp] using h
  have hbase : ∀ i, EqOn G₀ (f i) (R ∩ D i) := by
    intro i
    rw [hRDi i]
    exact hmatch i
  have hbaseMeet : ∀ i, G₀ '' (R ∩ D i) = R' ∩ D' i := by
    intro i
    rw [hRDi i, hR'D'i i, (hmatch i).image_eq, hfJ i]
  have hcompat : ∀ i j, EqOn (f i) (f j) (D i ∩ D j) := by
    intro i j
    by_cases hij : i = j
    · subst j
      exact fun _ _ => rfl
    · exact fun _ hx => (disjoint_left.mp (hdis hij) hx.1 hx.2).elim
  have hmeet : ∀ i j, f i '' (D i ∩ D j) = D' i ∩ D' j := by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa only [inter_self] using (hf i).image_eq
    · rw [(hdis hij).inter_eq, image_empty, (hdis' hij).inter_eq]
  obtain ⟨G, hG, hGR, hGD⟩ := exists_isPLHomeomorphOn_union_of_locallyFinite_pieces
    hRc hR'c (fun i => (IsPLBall.isPolyhedron ⟨q i, hq i⟩).isClosed)
    (fun i => (IsPLBall.isPolyhedron ⟨q' i, hq' i⟩).isClosed)
    hG₀ hf hbase hbaseMeet hcompat hmeet (holed_disk_cover hDS) (holed_disk_cover hD'S')
    (fun _ _ => ⟨univ, Filter.univ_mem, Set.toFinite _⟩)
    (fun _ _ => ⟨univ, Filter.univ_mem, Set.toFinite _⟩)
  exact ⟨G, hG, hGR, fun i => (hGD i).1⟩

theorem IsPLSphere.exists_isPLHomeomorphOn_disk_family_eqOn_circle
    {ι : Type*} [Finite ι] {S : Set E} {S' : Set F}
    (hS : IsPLSphere 2 S) (hS' : IsPLSphere 2 S')
    {D : ι → Set E} {D' : ι → Set F}
    {q : ι → (Fin 3 → ℝ) → E} {q' : ι → (Fin 3 → ℝ) → F}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hq' : ∀ i, IsPLHomeomorphOn (q' i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D' i))
    (hDS : ∀ i, D i ⊆ S) (hD'S' : ∀ i, D' i ⊆ S')
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hdis' : Pairwise fun i j => Disjoint (D' i) (D' j))
    (i₀ : ι) {φ : E → F}
    (hφ : IsPLHomeomorphOn φ (q i₀ '' stdSimplexBoundary 2) (q' i₀ '' stdSimplexBoundary 2)) :
    ∃ G : E → F, IsPLHomeomorphOn G S S' ∧
      (∀ i, G '' D i = D' i) ∧ EqOn G φ (q i₀ '' stdSimplexBoundary 2) := by
  obtain ⟨G₀, hG₀, hG₀φ, hG₀J, -⟩ :=
    hS.exists_isPLHomeomorphOn_holed hS' hq hq' hDS hD'S' hdis hdis' i₀ hφ
  have hJD : ∀ i, q i '' stdSimplexBoundary 2 ⊆ D i := by
    rintro i _ ⟨x, hx, rfl⟩
    exact (hq i).bijOn.mapsTo hx.1
  have hJR : ∀ i, q i '' stdSimplexBoundary 2 ⊆
      S \ ⋃ j, (D j \ q j '' stdSimplexBoundary 2) := fun i =>
    (holed_disk_inter_eq hDS hJD hdis i).symm.subset.trans inter_subset_left
  have hG₀Ji : ∀ i, IsPLHomeomorphOn G₀ (q i '' stdSimplexBoundary 2)
      (q' i '' stdSimplexBoundary 2) := by
    intro i
    have h := hG₀.restrict ((hq i).isPLSphere_image_stdSimplexBoundary (n := 1)).isPolyhedron
      (hJR i)
    rwa [hG₀J i] at h
  choose f hf hfeq using fun i =>
    exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary (hq i) (hq' i) (hG₀Ji i)
  obtain ⟨G, hG, hGR, hGD⟩ := hS.exists_isPLHomeomorphOn_glue_holed_disks
    hS' hq hq' hDS hD'S' hdis hdis' hG₀ hf (fun i => (hfeq i).symm)
  exact ⟨G, hG, fun i => (hGD i).image_eq.trans (hf i).image_eq,
    (hGR.mono (hJR i₀)).trans hG₀φ⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem IsPLSphere.exists_disk_family_map_not_isPLCirclePositive
    {ι : Type*} [Finite ι] {S : Set E} (hS : IsPLSphere 2 S)
    {D : ι → Set E} {q : ι → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDS : ∀ i, D i ⊆ S) (hdis : Pairwise fun i j => Disjoint (D i) (D j)) (i₀ : ι) :
    ∃ G : E → E, IsPLHomeomorphOn G S S ∧ (∀ i, G '' D i = D i) ∧
      ¬ IsPLCirclePositive (q i₀ '' stdSimplexBoundary 2) G := by
  obtain ⟨φ, hφ, hφneg⟩ := exists_not_isPLCirclePositive_of_isPLSphere_one
    ((hq i₀).isPLSphere_image_stdSimplexBoundary (n := 1))
  obtain ⟨G, hG, hGD, hGφ⟩ := hS.exists_isPLHomeomorphOn_disk_family_eqOn_circle
    hS hq hq hDS hDS hdis hdis i₀ hφ
  exact ⟨G, hG, hGD, fun hpos => hφneg (hpos.of_eqOn hGφ.symm)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
