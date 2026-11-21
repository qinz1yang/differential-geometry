/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryGluing
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsTriodChartAtCommonBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInteriorConnected
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInteriorDensity
public import DifferentialGeometry.Topology.PiecewiseLinear.MoiseChain
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceInteriorFrontierOpen
public import DifferentialGeometry.Topology.PiecewiseLinear.TriodFrontierWitnesses

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem exists_surface_interior_frontier_contact
    (M : Fin 3 → Geometry.SimplicialComplex ℝ E3)
    (hfin : ∀ i, (M i).faces.Finite)
    (hM : ∀ i, IsCombinatorialManifoldWithBoundary 2 (M i))
    (hconn : ∀ i, IsConnected (M i).space)
    (hboundary : ∀ i j, (boundaryComplex 2 (M i)).space =
      (boundaryComplex 2 (M j)).space)
    (hne : (boundaryComplex 2 (M 0)).space.Nonempty)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ((M i).space \ (boundaryComplex 2 (M i)).space)
        ((M j).space \ (boundaryComplex 2 (M j)).space))
    {x : E3} (hx : x ∉ ⋃ i, (M i).space) :
    ∃ i, ∃ z ∈ (M i).space \ (boundaryComplex 2 (M i)).space,
      z ∈ frontier (connectedComponentIn (⋃ i, (M i).space)ᶜ x) := by
  have hd : (inferInstance : DecidableEq E3) = (fun a b => Classical.propDecidable (a = b)) := by
    ext a b
    exact Subsingleton.elim _ _
  have hB (i : Fin 3) : (boundaryComplex 2 (M i)).space =
      (@boundaryComplex E3 _ _ (fun a b => Classical.propDecidable (a = b)) 2 (M i)).space :=
    congrArg (fun d : DecidableEq E3 => (@boundaryComplex E3 _ _ d 2 (M i)).space) hd
  let _ : ∀ i, Finite (M i).faces := fun i => (hfin i).to_subtype
  have hpoly (i : Fin 3) : IsPolyhedron (M i).space := isPolyhedron_space (M i)
  have hclosed : IsClosed (⋃ i, (M i).space) :=
    isClosed_iUnion_of_finite fun i => (hpoly i).isClosed
  let U := (⋃ i, (M i).space)ᶜ
  have hUopen : IsOpen U := hclosed.isOpen_compl
  let C := connectedComponentIn U x
  have hCopen : IsOpen C := hUopen.connectedComponentIn
  have hxU : x ∈ U := hx
  have hxC : x ∈ C := mem_connectedComponentIn hxU
  have hCsubU : C ⊆ U := connectedComponentIn_subset U x
  have hfront_sub_S : frontier C ⊆ ⋃ i, (M i).space := by
    rw [frontier, hCopen.interior_eq]
    intro z ⟨hzcl, hznotC⟩
    by_contra hzS
    have hzU : z ∈ U := hzS
    have hmeet : (C ∩ connectedComponentIn U z).Nonempty := by
      have h := mem_closure_iff_nhds.mp hzcl (connectedComponentIn U z)
        (hUopen.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzU))
      rwa [inter_comm] at h
    obtain ⟨y, hyC, hyz⟩ := hmeet
    have heq : connectedComponentIn U z = C :=
      (connectedComponentIn_eq hyz).trans (connectedComponentIn_eq hyC).symm
    exact hznotC (heq ▸ mem_connectedComponentIn hzU)
  have hBS (i : Fin 3) : (boundaryComplex 2 (M i)).space ⊆ (M i).space :=
    boundaryComplex_space_subset 2 (M i)
  have hinter (i j : Fin 3) (hij : i ≠ j) :
      (M i).space ∩ (M j).space = (boundaryComplex 2 (M i)).space := by
    apply Subset.antisymm _ (subset_inter (hBS i) ((hboundary i j).symm ▸ hBS j))
    rintro z ⟨hzi, hzj⟩
    by_contra hzB
    exact disjoint_left.mp (hdisjoint i j hij) ⟨hzi, hzB⟩ ⟨hzj, (hboundary i j) ▸ hzB⟩
  have h01 : (0 : Fin 3) ≠ (1 : Fin 3) := by decide
  have hbd0 : (M 0).space ∩ (M 1).space = (boundaryComplex 2 (M 0)).space := hinter 0 1 h01
  have hbd1 : (M 0).space ∩ (M 1).space = (boundaryComplex 2 (M 1)).space := by
    rw [hbd0, hboundary 0 1]
  have hbd0_class : (M 0).space ∩ (M 1).space =
      (@boundaryComplex E3 _ _ (fun a b => Classical.propDecidable (a = b)) 2 (M 0)).space := by
    rw [← hB 0]
    exact hbd0
  have hbd1_class : (M 0).space ∩ (M 1).space =
      (@boundaryComplex E3 _ _ (fun a b => Classical.propDecidable (a = b)) 2 (M 1)).space := by
    rw [← hB 1]
    exact hbd1
  obtain ⟨K01, hK01fin, hK01, hK01space⟩ :=
    exists_isCombinatorialManifold_space_union (M 0) (M 1) (hM 0) (hM 1) hbd0_class hbd1_class
  let _ : Finite K01.faces := hK01fin.to_subtype
  have hmeet01 : ((M 0).space ∩ (M 1).space).Nonempty := by
    rw [hbd0]
    exact hne
  have hK01conn : IsConnected K01.space := by
    rw [hK01space]
    exact IsConnected.union hmeet01 (hconn 0) (hconn 1)
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hx01 : x ∈ K01.spaceᶜ := by
    rw [hK01space]
    intro hxmem
    rcases hxmem with h0 | h1
    · exact hx (mem_iUnion.mpr ⟨0, h0⟩)
    · exact hx (mem_iUnion.mpr ⟨1, h1⟩)
  let X := connectedComponentIn K01.spaceᶜ x
  have hXconn : IsConnected X := isConnected_connectedComponentIn_iff.mpr hx01
  have hxX : x ∈ X := mem_connectedComponentIn hx01
  obtain ⟨a, -, b, -, -, hunion, -, -, hfrontA, hfrontB⟩ :=
    hK01.exists_connectedComponentIn_pair_compl K01 hdim hK01conn
  have hfrontX : frontier X = K01.space := by
    rcases hunion.symm.subset hx01 with hxA | hxB
    · have heq : connectedComponentIn K01.spaceᶜ a = X := connectedComponentIn_eq hxA
      rw [← heq]
      exact hfrontA
    · have heq : connectedComponentIn K01.spaceᶜ b = X := connectedComponentIn_eq hxB
      rw [← heq]
      exact hfrontB
  have hUX : U ⊆ K01.spaceᶜ := by
    intro y hy
    rw [hK01space]
    intro hy01
    rcases hy01 with hy0 | hy1
    · exact hy (mem_iUnion.mpr ⟨0, hy0⟩)
    · exact hy (mem_iUnion.mpr ⟨1, hy1⟩)
  have hCX : C ⊆ X := connectedComponentIn_mono x hUX
  by_cases hX2 : (X ∩ (M 2).space).Nonempty
  · have hCneX : C ≠ X := by
      obtain ⟨y, hyX, hy2⟩ := hX2
      intro heq
      have hyC : y ∈ C := heq ▸ hyX
      exact (hCsubU hyC) (mem_iUnion.mpr ⟨2, hy2⟩)
    have hCclopenX : ¬ (closure C ∩ X ⊆ C) := by
      intro hclosedX
      let S_sub : Set ↥X := Subtype.val ⁻¹' C
      have hS_open : IsOpen S_sub := hCopen.preimage continuous_subtype_val
      have hcl_sub : closure S_sub ⊆ Subtype.val ⁻¹' (closure C) :=
        closure_minimal (preimage_mono subset_closure)
          (isClosed_closure.preimage continuous_subtype_val)
      have hS_closed : IsClosed S_sub := by
        rw [← closure_eq_iff_isClosed]
        apply Subset.antisymm _ subset_closure
        rintro ⟨w, hwX⟩ hwcl
        exact hclosedX ⟨hcl_sub hwcl, hwX⟩
      let _ : PreconnectedSpace ↥X := Subtype.preconnectedSpace hXconn.isPreconnected
      have hS_univ : S_sub = univ :=
        (show IsClopen S_sub from ⟨hS_closed, hS_open⟩).eq_univ ⟨⟨x, hxX⟩, hxC⟩
      have hXsubC : X ⊆ C := by
        intro w hw
        have : (⟨w, hw⟩ : ↥X) ∈ S_sub := by rw [hS_univ]; exact mem_univ _
        exact this
      exact hCneX (Subset.antisymm hCX hXsubC)
    obtain ⟨z, ⟨hzcl, hzX⟩, hznotC⟩ := not_subset.mp hCclopenX
    have hzfront : z ∈ frontier C := ⟨hzcl, fun hzint => hznotC (hCopen.interior_eq.symm ▸ hzint)⟩
    have hzS : z ∈ ⋃ i, (M i).space := hfront_sub_S hzfront
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hzS
    have hzi2 : i = 2 := by
      by_contra hne2
      have hzK : z ∈ K01.space := by
        rw [hK01space]
        rcases i with ⟨_ | _ | _ | n, hn⟩
        · exact Or.inl hzi
        · exact Or.inr hzi
        · have hi2 : (⟨2, hn⟩ : Fin 3) = 2 := Fin.ext rfl
          exact (hne2 hi2).elim
        · omega
      exact (connectedComponentIn_subset K01.spaceᶜ x hzX) hzK
    subst hzi2
    have hznotB : z ∉ (boundaryComplex 2 (M 2)).space := by
      intro hzB
      have hzB0 : z ∈ (boundaryComplex 2 (M 0)).space := by rwa [← hboundary 2 0]
      have hzK : z ∈ K01.space := by
        rw [hK01space]
        exact Or.inl (hBS 0 hzB0)
      exact (connectedComponentIn_subset K01.spaceᶜ x hzX) hzK
    refine ⟨2, z, ⟨hzi, hznotB⟩, hzfront⟩
  · have hXsub2c : X ⊆ ((M 2).space)ᶜ := by
      intro y hyX hy2
      exact hX2 ⟨y, hyX, hy2⟩
    have hXsubU : X ⊆ U := by
      intro y hyX hyS
      obtain ⟨i, hyi⟩ := mem_iUnion.mp hyS
      rcases i with ⟨_ | _ | _ | n, hn⟩
      · have hyK : y ∈ K01.space := hK01space.symm ▸ Or.inl hyi
        exact (connectedComponentIn_subset K01.spaceᶜ x hyX) hyK
      · have hyK : y ∈ K01.space := hK01space.symm ▸ Or.inr hyi
        exact (connectedComponentIn_subset K01.spaceᶜ x hyX) hyK
      · exact hXsub2c hyX hyi
      · omega
    have hXC : X ⊆ C := hXconn.isPreconnected.subset_connectedComponentIn hxX hXsubU
    have hCEqX : C = X := Subset.antisymm hCX hXC
    have hfrontC : frontier C = K01.space := by rw [hCEqX, hfrontX]
    have h0ne : ((M 0).space \ (boundaryComplex 2 (M 0)).space).Nonempty := by
      by_contra he
      rw [nonempty_iff_ne_empty, not_not] at he
      have hsub := (hM 0).space_subset_closure_sdiff_boundaryComplex_space (K := M 0)
      rw [he, closure_empty] at hsub
      have hBne : ((boundaryComplex 2 (M 0)).space).Nonempty := hne
      obtain ⟨p, hp⟩ := hBne
      exact (hsub (hBS 0 hp)).elim
    obtain ⟨z, hz0, hznotB⟩ := h0ne
    refine ⟨0, z, ⟨hz0, hznotB⟩, ?_⟩
    rw [hfrontC, hK01space]
    exact Or.inl hz0

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem isBounded_component_of_not_mem_unbounded_component
    (K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space)
    {x y : E3} (hx : x ∈ K.spaceᶜ) (hy : y ∈ K.spaceᶜ)
    (hunbounded : ¬ Bornology.IsBounded (connectedComponentIn K.spaceᶜ x))
    (hyx : y ∉ connectedComponentIn K.spaceᶜ x) :
    Bornology.IsBounded (connectedComponentIn K.spaceᶜ y) := by
  obtain ⟨a, ha, b, hb, hbounded, _, hcover, _, _, _⟩ :=
    hK.exists_bounded_connectedComponentIn_pair_compl K (by simp) hconn
  have hxB : x ∈ connectedComponentIn K.spaceᶜ b := by
    rcases hcover.symm.subset hx with hxA | hxB
    · exact (hunbounded ((connectedComponentIn_eq hxA) ▸ hbounded)).elim
    · exact hxB
  have hyA : y ∈ connectedComponentIn K.spaceᶜ a := by
    rcases hcover.symm.subset hy with hyA | hyB
    · exact hyA
    · exact (hyx ((connectedComponentIn_eq hxB).subset hyB)).elim
  exact (connectedComponentIn_eq hyA) ▸ hbounded

theorem unbounded_complement_frontier_of_three_surfaces : UnboundedComplementFrontierOfThreeSurfaces := by
  classical
  intro M hfin hM hconn hboundary hne hdisjoint x hx hunbounded
  let d : DecidableEq E3 := inferInstance
  have hd : d = Classical.decEq E3 := Subsingleton.elim _ _
  let B := (boundaryComplex 2 (M 0)).space
  let I : Fin 3 → Set E3 := fun i => (M i).space \ B
  let U := connectedComponentIn (⋃ i, (M i).space)ᶜ x
  have hB (i : Fin 3) : B = (boundaryComplex 2 (M i)).space := hboundary 0 i
  have hBc (i : Fin 3) :
      B = (@boundaryComplex E3 _ _ (Classical.decEq E3) 2 (M i)).space := by
    have h := hB i
    change B = (@boundaryComplex E3 _ _ d 2 (M i)).space at h
    rwa [hd] at h
  have hBS (i : Fin 3) : B ⊆ (M i).space :=
    (hB i).subset.trans (boundaryComplex_space_subset 2 (M i))
  have hpoly (i : Fin 3) : IsPolyhedron (M i).space := by
    let _ : Finite (M i).faces := (hfin i).to_subtype
    exact isPolyhedron_space (M i)
  have hclosed : IsClosed (⋃ i, (M i).space) :=
    isClosed_iUnion_of_finite fun i => (hpoly i).isClosed
  have hUopen : IsOpen U := hclosed.isOpen_compl.connectedComponentIn
  have hinter (i j : Fin 3) (hij : i ≠ j) : (M i).space ∩ (M j).space = B := by
    apply Subset.antisymm _ (subset_inter (hBS i) (hBS j))
    rintro z ⟨hzi, hzj⟩
    by_contra hzB
    exact disjoint_left.mp (hdisjoint i j hij)
      ⟨hzi, fun h => hzB ((hB i).symm ▸ h)⟩
      ⟨hzj, fun h => hzB ((hB j).symm ▸ h)⟩
  have hpair (i j : Fin 3) (hij : i ≠ j) :
      ∃ K : Geometry.SimplicialComplex ℝ E3,
        K.faces.Finite ∧ IsCombinatorialManifold 2 K ∧ IsConnected K.space ∧
          K.space = (M i).space ∪ (M j).space := by
    let _ : Finite (M i).faces := (hfin i).to_subtype
    let _ : Finite (M j).faces := (hfin j).to_subtype
    obtain ⟨K, hKfin, hK, hKspace⟩ := exists_isCombinatorialManifold_space_union
      (M i) (M j) (hM i) (hM j)
      ((hinter i j hij).trans (hBc i)) ((hinter i j hij).trans (hBc j))
    have hmeet : ((M i).space ∩ (M j).space).Nonempty := by
      rw [hinter i j hij]
      exact hne
    exact ⟨K, hKfin, hK, hKspace.symm ▸ IsConnected.union hmeet (hconn i) (hconn j), hKspace⟩
  have hIconn (i : Fin 3) : IsConnected (I i) := by
    let _ : Finite (M i).faces := (hfin i).to_subtype
    have h := (hM i).isConnected_sdiff_boundaryComplex_space (hconn i)
    change IsConnected ((M i).space \
      (@boundaryComplex E3 _ _ (Classical.decEq E3) 2 (M i)).space) at h
    rw [← hd] at h
    simpa only [I, hB i] using h
  have hIdense (i : Fin 3) : (M i).space ⊆ closure (I i) := by
    let _ : Finite (M i).faces := (hfin i).to_subtype
    simpa only [I, hB i] using (hM i).space_subset_closure_sdiff_boundaryComplex_space
  have hpropagate (i : Fin 3) {z : E3} (hzI : z ∈ I i) (hzfront : z ∈ frontier U) :
      (M i).space ⊆ frontier U := by
    let _ : Finite (M i).faces := (hfin i).to_subtype
    let T := ⋃ j : {j : Fin 3 // j ≠ i}, (M j).space
    have hT : IsClosed T := isClosed_iUnion_of_finite fun j => (hpoly j).isClosed
    have hTinter : (M i).space ∩ T ⊆ (boundaryComplex 2 (M i)).space := by
      rintro y ⟨hyi, hyT⟩
      obtain ⟨j, hyj⟩ := mem_iUnion.mp hyT
      exact (hB i).subset ((hinter i j j.property.symm).subset ⟨hyi, hyj⟩)
    have htotal : (M i).space ∪ T = ⋃ j, (M j).space := by
      ext y
      constructor
      · rintro (hyi | hyT)
        · exact mem_iUnion.mpr ⟨i, hyi⟩
        · obtain ⟨j, hyj⟩ := mem_iUnion.mp hyT
          exact mem_iUnion.mpr ⟨j, hyj⟩
      · intro hy
        obtain ⟨j, hyj⟩ := mem_iUnion.mp hy
        by_cases hji : j = i
        · exact Or.inl (hji ▸ hyj)
        · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hyj⟩)
    have hopen : IsOpen (((↑) : I i → E3) ⁻¹' frontier U) := by
      change IsOpen (((↑) : ↥((M i).space \ B) → E3) ⁻¹'
        frontier (connectedComponentIn (⋃ j, (M j).space)ᶜ x))
      rw [hB i]
      simpa only [htotal] using
        isOpen_preimage_frontier_component_surface_interior (M i) (hM i) hT hTinter x
    let _ : PreconnectedSpace (I i) := Subtype.preconnectedSpace (hIconn i).isPreconnected
    have hall := (show IsClopen (((↑) : I i → E3) ⁻¹' frontier U) from
      ⟨isClosed_frontier.preimage continuous_subtype_val, hopen⟩).eq_univ
        ⟨⟨z, hzI⟩, hzfront⟩
    have hIsub : I i ⊆ frontier U := by
      intro y hy
      have : (⟨y, hy⟩ : I i) ∈ (((↑) : I i → E3) ⁻¹' frontier U) := by
        rw [hall]
        exact mem_univ _
      exact this
    exact (hIdense i).trans (closure_minimal hIsub isClosed_frontier)
  obtain ⟨p, e, hpB, hpsource, hep, he, htrace⟩ :=
    exists_triod_chart_at_common_boundary M hfin hM hboundary hne hdisjoint
  obtain ⟨l, z, hzI, hzfront⟩ :=
    exists_surface_interior_frontier_contact M hfin hM hconn hboundary hne hdisjoint hx
  have hpfront : p ∈ frontier U :=
    hpropagate l (by simpa only [I, hB l] using hzI) hzfront (hBS l hpB)
  obtain ⟨i, j, k, hij, hik, hjk, ⟨u, huI, hufront⟩, ⟨v, hvI, hvfront⟩, w, hwI, hwX⟩ :=
    exists_frontier_pair_witnesses_of_triod_chart (fun i => (M i).space) B
      hinter hpair e hpB hpsource hep he htrace hx hpfront
  have hfrontPair : (M i).space ∪ (M j).space ⊆ frontier U :=
    union_subset (hpropagate i huI hufront) (hpropagate j hvI hvfront)
  have hIpair : I k ⊆ ((M i).space ∪ (M j).space)ᶜ := by
    rintro y ⟨hyk, hyB⟩ (hyi | hyj)
    · exact hyB ((hinter i k hik).subset ⟨hyi, hyk⟩)
    · exact hyB ((hinter j k hjk).subset ⟨hyj, hyk⟩)
  let X := connectedComponentIn ((M i).space ∪ (M j).space)ᶜ x
  have hUX : U ⊆ X := connectedComponentIn_mono x (by
    intro y hy hpairmem
    exact hy (hpairmem.elim (fun h => mem_iUnion.mpr ⟨i, h⟩)
      (fun h => mem_iUnion.mpr ⟨j, h⟩)))
  have hIcomponent := (hIconn k).isPreconnected.subset_connectedComponentIn hwI hIpair
  have hInotX : ∀ y ∈ I k, y ∉ X := by
    intro y hy hyX
    have heq := (connectedComponentIn_eq hyX).trans
      (connectedComponentIn_eq (hIcomponent hy)).symm
    exact hwX (heq.symm ▸ mem_connectedComponentIn (hIpair hwI))
  have hfrontTotal : frontier U ⊆ ⋃ i, (M i).space := by
    intro y hy
    by_contra hyTotal
    have hyU : y ∈ U :=
      (closure_connectedComponentIn_inter _ x).subset
        ⟨hy.1, hyTotal⟩
    exact hy.2 (hUopen.interior_eq.symm ▸ hyU)
  have hfront : frontier U = (M i).space ∪ (M j).space := by
    apply Subset.antisymm _ hfrontPair
    intro y hy
    by_contra hyPair
    obtain ⟨a, hya⟩ := mem_iUnion.mp (hfrontTotal hy)
    have hak : a = k := by
      have hai : a ≠ i := fun h => hyPair (Or.inl (h ▸ hya))
      have haj : a ≠ j := fun h => hyPair (Or.inr (h ▸ hya))
      omega
    have hyk : y ∈ I k :=
      ⟨hak ▸ hya, fun hyB => hyPair (Or.inl (hBS i hyB))⟩
    exact hInotX y hyk
      ((closure_connectedComponentIn_inter _ x).subset
        ⟨closure_mono hUX hy.1, hyPair⟩)
  refine ⟨i, j, k, hij, hik, hjk, hfront, ?_⟩
  intro y hy
  have hyI : y ∈ I k := by simpa only [I, hB k] using hy
  obtain ⟨K, hKfin, hK, hKconn, hKspace⟩ := hpair i j hij
  let _ : Finite K.faces := hKfin.to_subtype
  have hxK : x ∈ K.spaceᶜ := by
    rw [hKspace]
    exact fun h => hx (h.elim (fun hi => mem_iUnion.mpr ⟨i, hi⟩)
      (fun hj => mem_iUnion.mpr ⟨j, hj⟩))
  have hyK : y ∈ K.spaceᶜ := by rw [hKspace]; exact hIpair hyI
  have hXunbounded : ¬ Bornology.IsBounded (connectedComponentIn K.spaceᶜ x) := by
    rw [hKspace]
    exact fun h => hunbounded (h.subset hUX)
  have hyX : y ∉ connectedComponentIn K.spaceᶜ x := by rw [hKspace]; exact hInotX y hyI
  simpa only [hKspace] using
    isBounded_component_of_not_mem_unbounded_component K hK hKconn hxK hyK hXunbounded hyX

end DifferentialGeometry.Topology.PiecewiseLinear
