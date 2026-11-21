/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.EssentialPolygonProductCoordinates
public import DifferentialGeometry.Topology.PiecewiseLinear.CyclicBallUnion

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem exists_closed_boundary_diagram_of_stdSimplex
    (M : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) {f : (Fin 3 → ℝ) × ℝ → E3}
    (hf : IsCylindricalDiagram f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) M.space) :
    ∃ g : (Fin 3 → ℝ) × ℝ → E3,
      IsCylindricalDiagram g (stdSimplexBoundary 2) (frontier M.space) ∧
      (∀ x ∈ stdSimplexBoundary 2, g (x, 0) = g (x, 1)) ∧
      g '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) =
        f '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) := by
  classical
  let _ : DecidableEq (Fin 3 → ℝ) := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  obtain ⟨D, hDfin, hDsp⟩ := (isPLBall_stdSimplex 2).isPolyhedron.exists_simplicialComplex
  have : Finite D.faces := hDfin.to_subtype
  have hD : IsPLBall 2 D.space := hDsp.symm ▸ isPLBall_stdSimplex 2
  have hid : IsPLHomeomorphOn id (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D.space := by
    rw [hDsp]
    exact (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
  have hDb : (boundaryComplex 2 D).space = stdSimplexBoundary 2 := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex D hid,
      simplexBoundary_stdVertices_space, image_id]
  have hfD : IsCylindricalDiagram f D.space M.space := hDsp.symm ▸ hf
  have hfront := hfD.frontier_eq_image_side D M hD hM (by simp)
  rw [hDb] at hfront
  have hside := hfD.boundary D hD.isCombinatorialManifoldWithBoundary
  rw [hDb, ← hfront] at hside
  have hJ : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  have hconn : IsConnected (frontier M.space) := by
    rw [hside.image_eq.symm]
    exact (hJ.isConnected.prod (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1))).image _
      hside.isPiecewiseAffineOn.continuousOn
  let L := boundaryComplex 3 M
  have : Finite L.faces := (boundaryComplex_faces_finite 3 M).to_subtype
  have hL : IsCombinatorialManifold 2 L := isCombinatorialManifold_boundaryComplex M hM
  have hLsp : L.space = frontier M.space :=
    (frontier_space_eq_boundaryComplex_space_of_finrank (n := 2) (by simp) M hM).symm
  have hLc : IsConnected L.space := hLsp.symm ▸ hconn
  have hLo := hL.isOrientable_euclidean_three L hLc
  obtain ⟨g, hg, hends, heq⟩ := hside.exists_eq_ends_of_isOrientable L
    hL.isCombinatorialManifoldWithBoundary hLo hLsp.symm.subset
    (c := 0) le_rfl (by norm_num)
  refine ⟨g, hg, hends, ?_⟩
  apply Set.EqOn.image_eq
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  change t = 0 at ht
  subst t
  exact heq (x, 0) ⟨hx, le_rfl, le_rfl⟩

theorem IsCylindricalDiagram.boundary_slice_is_essential
    (M : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) {f : (Fin 3 → ℝ) × ℝ → E3}
    (hf : IsCylindricalDiagram f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) M.space) :
    IsConnected (frontier M.space \ f '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})) ∧
      ¬ ∃ (D : Set E3) (r : (Fin 3 → ℝ) → E3),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ frontier M.space ∧
          f '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) = r '' stdSimplexBoundary 2 := by
  obtain ⟨g, hg, hends, hbase⟩ := exists_closed_boundary_diagram_of_stdSimplex M hM hf
  have hJ : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  have ht : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  refine ⟨?_, ?_⟩
  · rw [← hbase]
    exact hg.isConnected_sdiff_slice hJ.isConnected ht
  · rintro ⟨D, r, hr, hDT, hDr⟩
    have hsub : g '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) ⊆ D := by
      rw [hbase, hDr]
      exact hr.image_eq ▸ image_mono (fun x hx => hx.1)
    have hn := (IsPLBall.nullhomotopic_inclusion ⟨r, hr⟩ hsub hDT).comp_left
      ((hg.isPLHomeomorphOn_slice hJ.isPolyhedron ht).homeomorph :
        C(stdSimplexBoundary 2, g '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})))
    apply hg.not_nullhomotopic_slice hJ hends ht
    convert hn using 1
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    rfl

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_cylindricalDiagram_with_base_of_ball_pair
    {A B D₀ D₁ : Set E3} (hA : IsPLBall 3 A) (hB : IsPLBall 3 B)
    (hD₁ : IsPLBall 2 D₁) (hdis : Disjoint D₀ D₁) (hinter : A ∩ B = D₀ ∪ D₁)
    {q : (Fin 3 → ℝ) → E3} (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀) :
    ∃ f : (Fin 3 → ℝ) × ℝ → E3,
      IsCylindricalDiagram f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (A ∪ B) ∧
      ∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), f (x, 0) = q x := by
  classical
  let _ : DecidableEq E3 := Classical.decEq _
  have hD₀ : IsPLBall 2 D₀ := ⟨q, hq⟩
  obtain ⟨K, hKfin, hKA⟩ := hA.isPolyhedron.exists_simplicialComplex
  obtain ⟨L, hLfin, hLB⟩ := hB.isPolyhedron.exists_simplicialComplex
  have : Finite K.faces := hKfin.to_subtype
  have : Finite L.faces := hLfin.to_subtype
  have hK : IsPLBall 3 K.space := hKA.symm ▸ hA
  have hL : IsPLBall 3 L.space := hLB.symm ▸ hB
  have hKL : K.space ∩ L.space = D₀ ∪ D₁ := by rw [hKA, hLB, hinter]
  have hDK := disk_union_subset_boundaryComplex K hK hL hD₀ hD₁ hKL
  have hDL := disk_union_subset_boundaryComplex L hL hK hD₀ hD₁
    ((inter_comm L.space K.space).trans hKL)
  obtain ⟨f, hf, hbase⟩ := exists_cylindricalDiagram_of_ball_pair (isPLBall_stdSimplex 2) K L
    hK hL hD₁ hdis (subset_union_left.trans hDK) (subset_union_right.trans hDK)
    (subset_union_left.trans hDL) (subset_union_right.trans hDL) hKL hq
  refine ⟨f, ?_, hbase⟩
  rwa [hKA, hLB] at hf

private theorem cyclic_ball_seam_zero_one_is_essential {n : ℕ}
    (C : Fin (n + 3) → Set E3) (hC : ∀ i, IsPLBall 3 (C i))
    (hnext : ∀ i j, (SimpleGraph.cycleGraph (n + 3)).Adj i j → IsPLBall 2 (C i ∩ C j))
    (hdis : ∀ i j, i ≠ j → ¬ (SimpleGraph.cycleGraph (n + 3)).Adj i j →
      Disjoint (C i) (C j))
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → C i ∩ C j ∩ C k = ∅)
    {q : (Fin 3 → ℝ) → E3}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (C 0 ∩ C 1)) :
    IsConnected (frontier (⋃ i, C i) \ q '' stdSimplexBoundary 2) ∧
      ¬ ∃ (D : Set E3) (r : (Fin 3 → ℝ) → E3),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ frontier (⋃ i, C i) ∧
          q '' stdSimplexBoundary 2 = r '' stdSimplexBoundary 2 := by
  classical
  obtain ⟨M, hMfin, hMsp⟩ :=
    (IsPolyhedron.iUnion fun i => (hC i).isPolyhedron).exists_simplicialComplex
  have : Finite M.faces := hMfin.to_subtype
  have hM := isCombinatorialManifoldWithBoundary_iUnion_of_cycle C hC hnext hdis htriple M hMsp
  let B := ⋃ i : Fin (n + 2), C i.succ
  have hB : IsPLBall 3 B := hM.isPLBall_iUnion_succ_of_cycle C hC
    (fun i => hMsp.symm ▸ subset_iUnion C i) hnext hdis
  have hcover : C 0 ∪ B = ⋃ i, C i := by
    ext x
    simp only [B, mem_union, mem_iUnion]
    constructor
    · rintro (hx | ⟨i, hi⟩)
      · exact ⟨0, hx⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact Or.inl hi
      · exact Or.inr ⟨j, hi⟩
  have hmeet : C 0 ∩ B = (C 0 ∩ C 1) ∪ (C 0 ∩ C (Fin.last (n + 2))) := by
    ext x
    simp only [B, mem_inter_iff, mem_union, mem_iUnion]
    constructor
    · rintro ⟨hx0, i, hi⟩
      by_cases h1 : i.succ = 1
      · exact Or.inl ⟨hx0, h1 ▸ hi⟩
      by_cases hl : i.succ = Fin.last (n + 2)
      · exact Or.inr ⟨hx0, hl ▸ hi⟩
      have h2 : 2 ≤ i.succ.val := by
        have : i.succ.val ≠ 1 := fun h => h1 (Fin.ext (by simpa using h))
        have hpos : 0 < i.succ.val := by simp [Fin.val_succ]
        omega
      have hle : i.succ.val ≤ n + 1 := by
        have : i.succ.val ≠ n + 2 := fun h => hl (Fin.ext h)
        have := i.succ.isLt
        omega
      exact (Set.disjoint_left.mp (hdis 0 i.succ (Ne.symm (Fin.succ_ne_zero i))
        (not_cycleGraph_adj_zero h2 hle)) hx0 hi).elim
    · rintro (⟨hx0, hx1⟩ | ⟨hx0, hxl⟩)
      · exact ⟨hx0, 0, by simpa using hx1⟩
      · exact ⟨hx0, Fin.last (n + 1), by simpa using hxl⟩
  have hDdis : Disjoint (C 0 ∩ C 1) (C 0 ∩ C (Fin.last (n + 2))) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨hx0, hx1⟩ ⟨-, hxl⟩
    have ht := htriple 0 1 (Fin.last (n + 2)) (by simp) (by simp)
      (by intro h; have hh := congrArg Fin.val h; simp only [Fin.val_one, Fin.val_last] at hh;
          omega)
    exact Set.notMem_empty x (ht ▸ ⟨⟨hx0, hx1⟩, hxl⟩)
  obtain ⟨f, hf, hf0⟩ := exists_cylindricalDiagram_with_base_of_ball_pair (hC 0) hB
    (hnext 0 _ cycleGraph_adj_zero_last) hDdis hmeet hq
  have hfM : IsCylindricalDiagram f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) M.space := by
    rw [hMsp, ← hcover]
    exact hf
  have hbase : f '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) = q '' stdSimplexBoundary 2 := by
    rw [prod_singleton, image_image]
    exact Set.EqOn.image_eq fun x hx => hf0 x hx.1
  have hess := hfM.boundary_slice_is_essential M hM
  rwa [hMsp, hbase] at hess

theorem cyclic_ball_seam_is_essential {n : ℕ}
    (C : Fin (n + 3) → Set E3) (hC : ∀ i, IsPLBall 3 (C i))
    (hnext : ∀ i j, (SimpleGraph.cycleGraph (n + 3)).Adj i j → IsPLBall 2 (C i ∩ C j))
    (hdis : ∀ i j, i ≠ j → ¬ (SimpleGraph.cycleGraph (n + 3)).Adj i j →
      Disjoint (C i) (C j))
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → C i ∩ C j ∩ C k = ∅)
    {i j : Fin (n + 3)} (hij : (SimpleGraph.cycleGraph (n + 3)).Adj i j)
    {q : (Fin 3 → ℝ) → E3}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (C i ∩ C j)) :
    IsConnected (frontier (⋃ i, C i) \ q '' stdSimplexBoundary 2) ∧
      ¬ ∃ (D : Set E3) (r : (Fin 3 → ℝ) → E3),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ frontier (⋃ i, C i) ∧
          q '' stdSimplexBoundary 2 = r '' stdSimplexBoundary 2 := by
  have key (a b : Fin (n + 3)) (hab : b - a = 1)
      (hqab : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (C a ∩ C b)) :
      IsConnected (frontier (⋃ i, C i) \ q '' stdSimplexBoundary 2) ∧
        ¬ ∃ (D : Set E3) (r : (Fin 3 → ℝ) → E3),
          IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ frontier (⋃ i, C i) ∧
            q '' stdSimplexBoundary 2 = r '' stdSimplexBoundary 2 := by
    let e := Equiv.addRight a
    let C' := C ∘ e
    have he : ∀ x y, (SimpleGraph.cycleGraph (n + 3)).Adj (e x) (e y) ↔
        (SimpleGraph.cycleGraph (n + 3)).Adj x y := by
      intro x y
      rw [SimpleGraph.cycleGraph_adj, SimpleGraph.cycleGraph_adj]
      change ((x + a) - (y + a) = 1 ∨ (y + a) - (x + a) = 1) ↔ _
      simp only [add_sub_add_right_eq_sub]
    have hq' : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (C' 0 ∩ C' 1) := by
      have hb : b = 1 + a := sub_eq_iff_eq_add.mp hab
      change IsPLHomeomorphOn q _ (C (0 + a) ∩ C (1 + a))
      rwa [zero_add, ← hb]
    have hess := cyclic_ball_seam_zero_one_is_essential C' (fun i => hC (e i))
      (fun i j h => hnext (e i) (e j) ((he i j).mpr h))
      (fun i j hne hno => hdis (e i) (e j) (e.injective.ne hne)
        (fun h => hno ((he i j).mp h)))
      (fun i j k hij hik hjk => htriple (e i) (e j) (e k)
        (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk)) hq'
    have hU : (⋃ i, C' i) = ⋃ i, C i := e.surjective.iUnion_comp C
    rwa [hU] at hess
  rcases SimpleGraph.cycleGraph_adj.mp hij with h | h
  · exact key j i h (by rw [inter_comm]; exact hq)
  · exact key i j h hq

end DifferentialGeometry.Topology.PiecewiseLinear
