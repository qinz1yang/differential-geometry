/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.BicollarSeparation
public import DifferentialGeometry.Topology.Connected.ClosedCover
public import DifferentialGeometry.Topology.Connected.ComponentNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.ClosedStarNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.ComplementComponents
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexNhdsWithin
public import DifferentialGeometry.Topology.PiecewiseLinear.PLManifoldTopology
public import Mathlib.Topology.Connected.LocallyConnected
public import DifferentialGeometry.Topology.SimplicialComplex.GeometricConnectivity
public import DifferentialGeometry.External.ClassificationOfSurfaces.Topology.InvarianceOfDomain
public import DifferentialGeometry.Topology.PiecewiseLinear.Triangulation
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPolyhedronTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.Prism
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCircleBicollar

@[expose] public section
section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLHomeomorphOn.exists_isPLBall_neighborhood_pair_sdiff_of_bicollar
    {J W N : Set E} {ρ : E × ℝ → E} (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hJ : IsPLSphere 1 J) (hzero : ∀ x ∈ J, ρ (x, 0) = x) {p : E} (hp : p ∈ J)
    (hW : W ∈ 𝓝[N] p) :
    ∃ V : Set E, IsPLBall 2 V ∧ V ⊆ W ∧ V ∈ 𝓝[N] p ∧ IsPLBall 1 (V ∩ J) ∧
      ∃ x ∈ V \ J, ∃ y ∈ V \ J,
        let C := connectedComponentIn (V \ J) x
        let D := connectedComponentIn (V \ J) y
        Disjoint C D ∧ C ∪ D = V \ J ∧ IsPLBall 2 (closure C) ∧ IsPLBall 2 (closure D) ∧
          closure C ∪ closure D = V ∧ closure C ∩ closure D = V ∩ J := by
  classical
  obtain ⟨L, hLfin, hLspace⟩ := hJ.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsPLSphere 1 L.space := hLspace.symm ▸ hJ
  have hLman := hL.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
  obtain ⟨A, hA, hAL, hAnhds⟩ :=
    hLman.exists_isPLBall_subset_of_mem_nhdsWithin (hLspace.symm.subset hp)
      (U := univ) Filter.univ_mem
  have hAJ : A ⊆ J := (hAL.trans inter_subset_left).trans hLspace.subset
  have hAnhdsJ : A ∈ 𝓝[J] p := by rwa [hLspace] at hAnhds
  let P := J ×ˢ Icc (-1 : ℝ) 1
  let V := ρ '' (A ×ˢ Icc (-1 : ℝ) 1)
  let C := ρ '' (A ×ˢ Icc (-1 : ℝ) 0)
  let D := ρ '' (A ×ˢ Icc (0 : ℝ) 1)
  let C' := ρ '' (A ×ˢ Ico (-1 : ℝ) 0)
  let D' := ρ '' (A ×ˢ Ioc (0 : ℝ) 1)
  have hAP : A ×ˢ Icc (-1 : ℝ) 1 ⊆ P := fun _ hz => ⟨hAJ hz.1, hz.2⟩
  have hCP : A ×ˢ Icc (-1 : ℝ) 0 ⊆ P :=
    fun _ hz => ⟨hAJ hz.1, hz.2.1, hz.2.2.trans zero_le_one⟩
  have hDP : A ×ˢ Icc (0 : ℝ) 1 ⊆ P :=
    fun _ hz => ⟨hAJ hz.1, (by norm_num : (-1 : ℝ) ≤ 0).trans hz.2.1, hz.2.2⟩
  have hC'P : A ×ˢ Ico (-1 : ℝ) 0 ⊆ P :=
    fun _ hz => hCP ⟨hz.1, hz.2.1, hz.2.2.le⟩
  have hD'P : A ×ˢ Ioc (0 : ℝ) 1 ⊆ P :=
    fun _ hz => hDP ⟨hz.1, hz.2.1.le, hz.2.2⟩
  have hV : IsPLBall 2 V :=
    (isPLBall_two_prod hA (isPLBall_Icc (by norm_num : (-1 : ℝ) < 1))).of_isPLHomeomorphOn
      (hρ.restrict (hA.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hAP)
  have hC : IsPLBall 2 C :=
    (isPLBall_two_prod hA (isPLBall_Icc (by norm_num : (-1 : ℝ) < 0))).of_isPLHomeomorphOn
      (hρ.restrict (hA.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hCP)
  have hD : IsPLBall 2 D :=
    (isPLBall_two_prod hA (isPLBall_Icc (by norm_num : (0 : ℝ) < 1))).of_isPLHomeomorphOn
      (hρ.restrict (hA.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hDP)
  have hVW : V ⊆ W := (image_mono hAP).trans hρ.image_eq.subset
  have hVnhds : V ∈ 𝓝[N] p := by
    have hpP : (p, (0 : ℝ)) ∈ P := ⟨hp, by norm_num, by norm_num⟩
    have hpW : p ∈ W := (hzero p hp) ▸ hρ.bijOn.mapsTo hpP
    have hinv : Function.invFunOn ρ P p = (p, 0) := by
      have h := hρ.bijOn.invOn_invFunOn.1 hpP
      rwa [hzero p hp] at h
    have hpre : Function.invFunOn ρ P ⁻¹' (A ×ˢ Icc (-1 : ℝ) 1) ∈ 𝓝[W] p := by
      apply (hρ.isPiecewiseAffineOn_invFunOn.continuousOn p hpW).preimage_mem_nhdsWithin'
      rw [hρ.symm.image_eq, hinv]
      exact nhdsWithin_prod hAnhdsJ self_mem_nhdsWithin
    have hrel : V ∈ 𝓝[W] p := by
      apply Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hpre)
      intro z hz
      exact ⟨Function.invFunOn ρ P z, hz.2, hρ.bijOn.invOn_invFunOn.2 hz.1⟩
    exact nhdsWithin_le_of_mem hW hrel
  have htrace : V ∩ J = A := by
    apply Subset.antisymm
    · rintro z ⟨⟨w, hw, hwz⟩, hzJ⟩
      have heq := hρ.bijOn.injOn (hAP hw) ⟨hzJ, by norm_num, by norm_num⟩
        (hwz.trans (hzero z hzJ).symm)
      rw [heq] at hw
      exact hw.1
    · intro z hz
      exact ⟨⟨(z, 0), ⟨hz, by norm_num, by norm_num⟩, hzero z (hAJ hz)⟩, hAJ hz⟩
  have hcover : C ∪ D = V := by
    apply Subset.antisymm
    · rintro z (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact ⟨w, ⟨hw.1, hw.2.1, hw.2.2.trans zero_le_one⟩, rfl⟩
      · exact ⟨w, ⟨hw.1, (by norm_num : (-1 : ℝ) ≤ 0).trans hw.2.1, hw.2.2⟩, rfl⟩
    · rintro z ⟨w, hw, rfl⟩
      rcases le_total w.2 0 with ht | ht
      · exact Or.inl ⟨w, ⟨hw.1, hw.2.1, ht⟩, rfl⟩
      · exact Or.inr ⟨w, ⟨hw.1, ht, hw.2.2⟩, rfl⟩
  have hmeet : C ∩ D = A := by
    apply Subset.antisymm
    · rintro z ⟨⟨w, hw, hwz⟩, ⟨v, hv, hvz⟩⟩
      have heq := hρ.bijOn.injOn (hCP hw) (hDP hv) (hwz.trans hvz.symm)
      have ht := congrArg Prod.snd heq
      have hw0 : w.2 = 0 := by linarith [hw.2.2, hv.2.1]
      have hρw : ρ w = w.1 := by
        rw [show w = (w.1, 0) from Prod.ext rfl hw0, hzero w.1 (hAJ hw.1)]
      exact (hρw.symm.trans hwz) ▸ hw.1
    · intro z hz
      exact ⟨⟨(z, 0), ⟨hz, by norm_num, le_rfl⟩, hzero z (hAJ hz)⟩,
        ⟨(z, 0), ⟨hz, le_rfl, zero_le_one⟩, hzero z (hAJ hz)⟩⟩
  have hnon {z : E × ℝ} (hz : z ∈ P) (ht : z.2 ≠ 0) : ρ z ∉ J := by
    intro hzJ
    have heq := hρ.bijOn.injOn hz ⟨hzJ, by norm_num, by norm_num⟩ (hzero (ρ z) hzJ).symm
    exact ht (congrArg Prod.snd heq)
  have hC' : C' = C \ J := by
    apply Subset.antisymm
    · rintro z ⟨w, hw, rfl⟩
      exact ⟨⟨w, ⟨hw.1, hw.2.1, hw.2.2.le⟩, rfl⟩, hnon (hC'P hw) hw.2.2.ne⟩
    · rintro z ⟨⟨w, hw, rfl⟩, hz⟩
      have ht : w.2 < 0 := lt_of_le_of_ne hw.2.2 (fun ht => by
        apply hz
        rw [show w = (w.1, 0) from Prod.ext rfl ht, hzero w.1 (hAJ hw.1)]
        exact hAJ hw.1)
      exact ⟨w, ⟨hw.1, hw.2.1, ht⟩, rfl⟩
  have hD' : D' = D \ J := by
    apply Subset.antisymm
    · rintro z ⟨w, hw, rfl⟩
      exact ⟨⟨w, ⟨hw.1, hw.2.1.le, hw.2.2⟩, rfl⟩, hnon (hD'P hw) hw.2.1.ne'⟩
    · rintro z ⟨⟨w, hw, rfl⟩, hz⟩
      have ht : 0 < w.2 := lt_of_le_of_ne hw.2.1 (fun ht => by
        apply hz
        rw [show w = (w.1, 0) from Prod.ext rfl ht.symm, hzero w.1 (hAJ hw.1)]
        exact hAJ hw.1)
      exact ⟨w, ⟨hw.1, ht, hw.2.2⟩, rfl⟩
  have hconnC : IsConnected (C \ J) := hC' ▸
    (hA.isConnected.prod (isConnected_Ico (by norm_num : (-1 : ℝ) < 0))).image ρ
      (hρ.isPiecewiseAffineOn.continuousOn.mono hC'P)
  have hconnD : IsConnected (D \ J) := hD' ▸
    (hA.isConnected.prod (isConnected_Ioc (by norm_num : (0 : ℝ) < 1))).image ρ
      (hρ.isPiecewiseAffineOn.continuousOn.mono hD'P)
  have hclC : closure (C \ J) = C := by
    rw [← hC', ← hρ.image_closure (hJ.isPolyhedron.isCompact.prod isCompact_Icc) hC'P,
      closure_prod_eq, hA.isPolyhedron.isClosed.closure_eq,
      closure_Ico (by norm_num : (-1 : ℝ) ≠ 0)]
  have hclD : closure (D \ J) = D := by
    rw [← hD', ← hρ.image_closure (hJ.isPolyhedron.isCompact.prod isCompact_Icc) hD'P,
      closure_prod_eq, hA.isPolyhedron.isClosed.closure_eq,
      closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)]
  have hCJ : C ∩ J = C ∩ D := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, (hmeet.symm.subset
        (htrace.subset ⟨hcover.subset (Or.inl hz.1), hz.2⟩)).2⟩
    · intro hz
      exact ⟨hz.1, hAJ (hmeet.subset hz)⟩
  have hdiffC : C \ J = C \ D := by
    ext z
    have hz := Set.ext_iff.mp hCJ z
    simp only [mem_inter_iff] at hz
    simp only [mem_sdiff]
    tauto
  have hdiffD : D \ J = D \ C := by
    have hDJ : D ∩ J = D ∩ C := by
      ext z
      constructor
      · intro hz
        exact ⟨hz.1, (hmeet.symm.subset
          (htrace.subset ⟨hcover.subset (Or.inr hz.1), hz.2⟩)).1⟩
      · intro hz
        exact ⟨hz.1, hAJ (hmeet.subset ⟨hz.2, hz.1⟩)⟩
    ext z
    have hz := Set.ext_iff.mp hDJ z
    simp only [mem_inter_iff] at hz
    simp only [mem_sdiff]
    tauto
  have hdiffV : V \ (V ∩ J) = V \ J := by
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  obtain ⟨x, hx⟩ := hconnC.nonempty
  obtain ⟨y, hy⟩ := hconnD.nonempty
  have hccC : connectedComponentIn (V \ J) x = C \ J := by
    have h := Topology.connectedComponentIn_sdiff_inter_eq_sdiff hC.isPolyhedron.isClosed
      hD.isPolyhedron.isClosed (hdiffC ▸ hconnC.isPreconnected) (hdiffC ▸ hx)
    rw [hcover, hmeet, ← htrace, hdiffV, ← hdiffC] at h
    exact h
  have hccD : connectedComponentIn (V \ J) y = D \ J := by
    have h := Topology.connectedComponentIn_sdiff_inter_eq_sdiff hD.isPolyhedron.isClosed
      hC.isPolyhedron.isClosed (hdiffD ▸ hconnD.isPreconnected) (hdiffD ▸ hy)
    rw [union_comm D C, inter_comm D C, hcover, hmeet, ← htrace,
      hdiffV, ← hdiffD] at h
    exact h
  refine ⟨V, hV, hVW, hVnhds, htrace.symm ▸ hA,
    x, ⟨hcover.subset (Or.inl hx.1), hx.2⟩, y, ⟨hcover.subset (Or.inr hy.1), hy.2⟩, ?_⟩
  dsimp only
  rw [hccC, hccD, hclC, hclD]
  refine ⟨disjoint_left.mpr (fun z hzC hzD => hzC.2 (hAJ (hmeet.subset ⟨hzC.1, hzD.1⟩))),
    ?_, hC, hD, hcover, hmeet.trans htrace.symm⟩
  rw [← union_sdiff_distrib, hcover]

end DifferentialGeometry.Topology.PiecewiseLinear
end
section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_connectedComponentIn_pair_sdiff_of_circle
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (hconn : IsPreconnected K.space) {J : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hBd : Disjoint J (boundaryComplex 2 K).space) :
    ∃ a ∈ K.space \ J, ∃ b ∈ K.space \ J, ∀ x ∈ K.space \ J,
      connectedComponentIn (K.space \ J) x = connectedComponentIn (K.space \ J) a ∨
      connectedComponentIn (K.space \ J) x = connectedComponentIn (K.space \ J) b := by
  let _ : LocallyConnectedSpace K.space := locallyConnectedSpace_space K
  obtain ⟨W, ρ, _, hWK, _, hW, hρ, hzero⟩ :=
    hK.exists_bicollar_of_isPLSphere_one K hor hJ hJK hBd
      (U := univ) Filter.univ_mem
  exact Topology.exists_connectedComponentIn_pair_sdiff_of_bicollar hconn hJ.isConnected
    hJ.isPolyhedron.isClosed (hWK.trans sdiff_subset) hW
    hρ.isPiecewiseAffineOn.continuousOn hρ.bijOn hzero

theorem IsCombinatorialManifold.exists_connectedComponentIn_pair_sdiff_of_circle
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hor : IsOrientable 2 K)
    (hconn : IsPreconnected K.space) {J : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space) :
    ∃ a ∈ K.space \ J, ∃ b ∈ K.space \ J, ∀ x ∈ K.space \ J,
      connectedComponentIn (K.space \ J) x = connectedComponentIn (K.space \ J) a ∨
      connectedComponentIn (K.space \ J) x = connectedComponentIn (K.space \ J) b := by
  let _ : LocallyConnectedSpace K.space := locallyConnectedSpace_space K
  obtain ⟨W, ρ, _, hWK, _, hW, hρ, hzero⟩ :=
    hK.exists_bicollar_of_isPLSphere_one K hor hJ hJK (U := univ) Filter.univ_mem
  exact Topology.exists_connectedComponentIn_pair_sdiff_of_bicollar hconn hJ.isConnected
    hJ.isPolyhedron.isClosed hWK hW hρ.isPiecewiseAffineOn.continuousOn hρ.bijOn hzero

open Classical in
theorem
    IsCombinatorialManifoldWithBoundary.exists_connectedComponentIn_pair_sdiff_of_separating_circle
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (hconn : IsPreconnected K.space) {J : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hBd : Disjoint J (boundaryComplex 2 K).space) (hsep : ¬ IsPreconnected (K.space \ J)) :
    ∃ a ∈ K.space \ J, ∃ b ∈ K.space \ J,
      let A := connectedComponentIn (K.space \ J) a
      let B := connectedComponentIn (K.space \ J) b
      Disjoint A B ∧ A ∪ B = K.space \ J ∧
        closure A ∪ closure B = K.space ∧ closure A ∩ closure B = J := by
  let _ : LocallyConnectedSpace K.space := locallyConnectedSpace_space K
  obtain ⟨W, ρ, _, hWK, _, hW, hρ, hzero⟩ :=
    hK.exists_bicollar_of_isPLSphere_one K hor hJ hJK hBd
      (U := univ) Filter.univ_mem
  exact Topology.exists_connectedComponentIn_pair_sdiff_of_separating_bicollar
    hconn (isPolyhedron_space K).isClosed hJ.isConnected hJ.isPolyhedron.isClosed
    (hWK.trans sdiff_subset) hW hρ.isPiecewiseAffineOn.continuousOn hρ.bijOn hzero hsep

theorem IsCombinatorialManifold.exists_connectedComponentIn_pair_sdiff_of_separating_circle
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hor : IsOrientable 2 K)
    (hconn : IsPreconnected K.space) {J : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hsep : ¬ IsPreconnected (K.space \ J)) :
    ∃ a ∈ K.space \ J, ∃ b ∈ K.space \ J,
      let A := connectedComponentIn (K.space \ J) a
      let B := connectedComponentIn (K.space \ J) b
      Disjoint A B ∧ A ∪ B = K.space \ J ∧
        closure A ∪ closure B = K.space ∧ closure A ∩ closure B = J := by
  let _ : LocallyConnectedSpace K.space := locallyConnectedSpace_space K
  obtain ⟨W, ρ, _, hWK, _, hW, hρ, hzero⟩ :=
    hK.exists_bicollar_of_isPLSphere_one K hor hJ hJK (U := univ) Filter.univ_mem
  exact Topology.exists_connectedComponentIn_pair_sdiff_of_separating_bicollar
    hconn (isPolyhedron_space K).isClosed hJ.isConnected hJ.isPolyhedron.isClosed
    hWK hW hρ.isPiecewiseAffineOn.continuousOn hρ.bijOn hzero hsep

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
  {J W : Set E} {ρ : E × ℝ → E}

private theorem exists_disk_pair_in_circle_component_closure
    (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W) (hWK : W ⊆ K.space)
    (hW : W ∈ 𝓝ˢ[K.space] J) (hzero : ∀ x ∈ J, ρ (x, 0) = x)
    {a b p : E} (hp : p ∈ J)
    (hdis : Disjoint (connectedComponentIn (K.space \ J) a)
      (connectedComponentIn (K.space \ J) b))
    (hmeet : closure (connectedComponentIn (K.space \ J) a) ∩
      closure (connectedComponentIn (K.space \ J) b) = J) :
    ∃ C D : Set E, IsPLBall 2 C ∧ IsPLBall 2 D ∧
      C ⊆ closure (connectedComponentIn (K.space \ J) a) ∧
      C ∈ 𝓝[closure (connectedComponentIn (K.space \ J) a)] p ∧ D ⊆ K.space ∧
      p ∈ C ∩ D ∧ IsPLBall 1 (C ∩ D) := by
  obtain ⟨O, hO, hJO, hOW⟩ := mem_nhdsSetWithin.mp hW
  have hWpoint : W ∈ 𝓝[K.space] p := mem_nhdsWithin.mpr ⟨O, hO, hJO hp, hOW⟩
  obtain ⟨V, _, hVW, hVnhds, htrace, x, _, y, _, _, hcover, hC, hD, hclcover, hclmeet⟩ :=
    hρ.exists_isPLBall_neighborhood_pair_sdiff_of_bicollar hJ hzero hp hWpoint
  have hVK : V ⊆ K.space := hVW.trans hWK
  have hpV : p ∈ V := mem_of_mem_nhdsWithin (hJK hp) hVnhds
  have hCK : closure (connectedComponentIn (V \ J) x) ⊆ K.space :=
    (subset_union_left.trans hclcover.subset).trans hVK
  have hDK : closure (connectedComponentIn (V \ J) y) ⊆ K.space :=
    (subset_union_right.trans hclcover.subset).trans hVK
  have hpI := hclmeet.symm.subset ⟨hpV, hp⟩
  have hI : IsPLBall 1 (closure (connectedComponentIn (V \ J) x) ∩
      closure (connectedComponentIn (V \ J) y)) := hclmeet.symm ▸ htrace
  rcases Topology.local_component_closure_neighborhood (isPolyhedron_space K).isClosed
    hVK hVnhds hp hdis hmeet hcover hclmeet with ⟨hsub, hnhds⟩ | ⟨hsub, hnhds⟩
  · exact ⟨_, _, hC, hD, hsub, hnhds, hDK, hpI, hI⟩
  · exact ⟨_, _, hD, hC, hsub, hnhds, hCK, ⟨hpI.2, hpI.1⟩, by rwa [inter_comm]⟩

private theorem isCombinatorialManifoldWithBoundary_circle_component_closure
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W) (hWK : W ⊆ K.space)
    (hW : W ∈ 𝓝ˢ[K.space] J) (hzero : ∀ x ∈ J, ρ (x, 0) = x)
    {a b : E} (hdis : Disjoint (connectedComponentIn (K.space \ J) a)
      (connectedComponentIn (K.space \ J) b))
    (hmeet : closure (connectedComponentIn (K.space \ J) a) ∩
      closure (connectedComponentIn (K.space \ J) b) = J)
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : R.space = closure (connectedComponentIn (K.space \ J) a)) :
    IsCombinatorialManifoldWithBoundary 2 R := by
  let _ : LocallyConnectedSpace K.space := locallyConnectedSpace_space K
  have hRK : R.space ⊆ K.space := by
    rw [hR]
    exact closure_minimal ((connectedComponentIn_subset _ _).trans sdiff_subset)
      (isPolyhedron_space K).isClosed
  apply isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods R
  intro p hp
  by_cases hpJ : p ∈ J
  · obtain ⟨C, _, hC, _, hsub, hnhds, _, _, _⟩ :=
      exists_disk_pair_in_circle_component_closure hJ hJK hρ hWK hW hzero hpJ hdis hmeet
    exact ⟨C, hC, by rwa [hR], by rwa [hR]⟩
  · have hRnhds : R.space ∈ 𝓝[K.space] p := by
      rw [hR]
      exact Topology.closure_connectedComponentIn_sdiff_mem_nhdsWithin
        hJ.isPolyhedron.isClosed (hR.subset hp) (hRK hp) hpJ
    obtain ⟨C, hC, hsub, hnhds⟩ := hK.exists_isPLBall_subset_of_mem_nhdsWithin (hRK hp) hRnhds
    exact ⟨C, hC, hsub.trans inter_subset_right, nhdsWithin_mono p hRK hnhds⟩

open Classical in
private theorem boundaryComplex_space_circle_component_closure
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W) (hWK : W ⊆ K.space)
    (hW : W ∈ 𝓝ˢ[K.space] J) (hzero : ∀ x ∈ J, ρ (x, 0) = x)
    {a b : E} (hdis : Disjoint (connectedComponentIn (K.space \ J) a)
      (connectedComponentIn (K.space \ J) b))
    (hmeet : closure (connectedComponentIn (K.space \ J) a) ∩
      closure (connectedComponentIn (K.space \ J) b) = J)
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : R.space = closure (connectedComponentIn (K.space \ J) a)) :
    (boundaryComplex 2 R).space = J ∪ (R.space ∩ (boundaryComplex 2 K).space) := by
  let _ : LocallyConnectedSpace K.space := locallyConnectedSpace_space K
  have hman := isCombinatorialManifoldWithBoundary_circle_component_closure
    hK hJ hJK hρ hWK hW hzero hdis hmeet R hR
  have hRK : R.space ⊆ K.space := by
    rw [hR]
    exact closure_minimal ((connectedComponentIn_subset _ _).trans sdiff_subset)
      (isPolyhedron_space K).isClosed
  apply Subset.antisymm
  · intro p hp
    have hpR := boundaryComplex_space_subset 2 R hp
    by_cases hpJ : p ∈ J
    · exact Or.inl hpJ
    · have hRnhds : R.space ∈ 𝓝[K.space] p := by
        rw [hR]
        exact Topology.closure_connectedComponentIn_sdiff_mem_nhdsWithin
          hJ.isPolyhedron.isClosed (hR.subset hpR) (hRK hpR) hpJ
      exact Or.inr ⟨hpR, (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin
        K R hK hman hRK hpR hRnhds).mp hp⟩
  · rintro p (hpJ | hpB)
    · obtain ⟨C, D, hC, hD, hsub, hnhds, hDK, hpI, hI⟩ :=
        exists_disk_pair_in_circle_component_closure hJ hJK hρ hWK hW hzero hpJ hdis hmeet
      obtain ⟨Q, hQfin, hQC⟩ := hC.isPolyhedron.exists_simplicialComplex
      let _ : Finite Q.faces := hQfin.to_subtype
      have hQ : IsPLBall 2 Q.space := hQC.symm ▸ hC
      have hQR : Q.space ⊆ R.space := by rwa [hQC, hR]
      have hQnhds : Q.space ∈ 𝓝[R.space] p := by rwa [hQC, hR]
      have hpQ : p ∈ Q.space := hQC.symm.subset hpI.1
      have hpB : p ∈ (boundaryComplex 2 Q).space :=
        hK.inter_subset_boundaryComplex_of_isPLBall Q hQ (hQR.trans hRK) hD hDK
          (by rwa [hQC]) ⟨hpQ, hpI.2⟩
      exact (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin R Q hman
        hQ.isCombinatorialManifoldWithBoundary hQR hpQ hQnhds).mp hpB
    · exact inter_boundaryComplex_space_subset_of_subset K R hK hman hRK hpB

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_manifold_pair_of_separating_circle
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (hconn : IsPreconnected K.space) {J : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hBd : Disjoint J (boundaryComplex 2 K).space) (hsep : ¬ IsPreconnected (K.space \ J)) :
    ∃ (A B : Geometry.SimplicialComplex ℝ E) (hAfin : A.faces.Finite) (hBfin : B.faces.Finite),
      letI := hAfin.to_subtype
      letI := hBfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 A ∧ IsCombinatorialManifoldWithBoundary 2 B ∧
      IsOrientable 2 A ∧ IsOrientable 2 B ∧ IsConnected A.space ∧ IsConnected B.space ∧
      A.space ∪ B.space = K.space ∧ A.space ∩ B.space = J ∧
      (boundaryComplex 2 A).space = J ∪ (A.space ∩ (boundaryComplex 2 K).space) ∧
      (boundaryComplex 2 B).space = J ∪ (B.space ∩ (boundaryComplex 2 K).space) ∧
      ∃ a ∈ K.space \ J, ∃ b ∈ K.space \ J,
        A.space = closure (connectedComponentIn (K.space \ J) a) ∧
        B.space = closure (connectedComponentIn (K.space \ J) b) := by
  obtain ⟨W, ρ, _, hWK, _, hW, hρ, hzero⟩ :=
    hK.exists_bicollar_of_isPLSphere_one K hor hJ hJK hBd (U := univ) Filter.univ_mem
  have hWK' := hWK.trans sdiff_subset
  obtain ⟨a, ha, b, hb, hdis, _, hclcover, hclmeet⟩ :=
    hK.exists_connectedComponentIn_pair_sdiff_of_separating_circle K hor hconn hJ hJK hBd hsep
  obtain ⟨L, hLfin, hLspace⟩ := hJ.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hLK : L.space ⊆ K.space := hLspace.subset.trans hJK
  have hpoly (p : E) : IsPolyhedron (closure (connectedComponentIn (K.space \ J) p)) := by
    rw [← hLspace]
    exact isPolyhedron_closure_connectedComponentIn_sdiff_of_subset K L hLK p
  obtain ⟨A, hAfin, hAspace⟩ := (hpoly a).exists_simplicialComplex
  obtain ⟨B, hBfin, hBspace⟩ := (hpoly b).exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  have hA := isCombinatorialManifoldWithBoundary_circle_component_closure
    hK hJ hJK hρ hWK' hW hzero hdis hclmeet A hAspace
  have hmeet' : closure (connectedComponentIn (K.space \ J) b) ∩
      closure (connectedComponentIn (K.space \ J) a) = J := by rwa [inter_comm]
  have hB := isCombinatorialManifoldWithBoundary_circle_component_closure
    hK hJ hJK hρ hWK' hW hzero hdis.symm hmeet' B hBspace
  have hcover : A.space ∪ B.space = K.space := by rwa [hAspace, hBspace]
  have hAK : A.space ⊆ K.space := subset_union_left.trans hcover.subset
  have hBK : B.space ⊆ K.space := subset_union_right.trans hcover.subset
  refine ⟨A, B, hAfin, hBfin, hA, hB,
    hor.of_space_subset K A hAK hK hA, hor.of_space_subset K B hBK hK hB, ?_, ?_, hcover, ?_,
    boundaryComplex_space_circle_component_closure hK hJ hJK hρ hWK' hW hzero
      hdis hclmeet A hAspace,
    boundaryComplex_space_circle_component_closure hK hJ hJK hρ hWK' hW hzero
      hdis.symm hmeet' B hBspace, a, ha, b, hb, hAspace, hBspace⟩
  · rw [hAspace]
    exact (isConnected_connectedComponentIn_iff.mpr ha).closure
  · rw [hBspace]
    exact (isConnected_connectedComponentIn_iff.mpr hb).closure
  · rwa [hAspace, hBspace]

open Classical in
theorem IsCombinatorialManifold.exists_manifold_pair_of_separating_circle
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hor : IsOrientable 2 K)
    (hconn : IsPreconnected K.space) {J : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hsep : ¬ IsPreconnected (K.space \ J)) :
    ∃ (A B : Geometry.SimplicialComplex ℝ E) (hAfin : A.faces.Finite) (hBfin : B.faces.Finite),
      letI := hAfin.to_subtype
      letI := hBfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 A ∧ IsCombinatorialManifoldWithBoundary 2 B ∧
      IsOrientable 2 A ∧ IsOrientable 2 B ∧ IsConnected A.space ∧ IsConnected B.space ∧
      A.space ∪ B.space = K.space ∧ A.space ∩ B.space = J ∧
      (boundaryComplex 2 A).space = J ∧ (boundaryComplex 2 B).space = J ∧
      ∃ a ∈ K.space \ J, ∃ b ∈ K.space \ J,
        A.space = closure (connectedComponentIn (K.space \ J) a) ∧
        B.space = closure (connectedComponentIn (K.space \ J) b) := by
  have hBd : (boundaryComplex 2 K).space = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨s, hs, _⟩ := (boundaryComplex 2 K).mem_space_iff.mp hx
    rw [hK.boundaryComplex_faces_eq_empty K] at hs
    exact hs.elim
  obtain ⟨A, B, hAfin, hBfin, hA, hB, hAo, hBo, hAc, hBc, hcover, hmeet, hAbd, hBbd, hcomponents⟩ :=
    hK.isCombinatorialManifoldWithBoundary.exists_manifold_pair_of_separating_circle K hor hconn
      hJ hJK (by rw [hBd]; exact disjoint_empty J) hsep
  rw [hBd, inter_empty, union_empty] at hAbd hBbd
  exact ⟨A, B, hAfin, hBfin, hA, hB, hAo, hBo, hAc, hBc, hcover, hmeet, hAbd, hBbd, hcomponents⟩

end DifferentialGeometry.Topology.PiecewiseLinear
