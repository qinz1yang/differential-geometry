/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Collar.Thickening
public import DifferentialGeometry.Topology.FundamentalGroup.Nullhomotopy
public import DifferentialGeometry.Topology.PiecewiseLinear.BicollarEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.CombinatorialSolidTorusOfCylindricalDiagram
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
public import DifferentialGeometry.Topology.PiecewiseLinear.SpineNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.TorusCompression

public section

section CylindricalManifold

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

open Classical in
theorem IsCylindricalDiagram.isCombinatorialManifoldWithBoundary
    {f : E × ℝ → F} {P : Set E} (M : Geometry.SimplicialComplex ℝ F) [Finite M.faces]
    (h : IsCylindricalDiagram f P M.space) (hP : IsPLBall 2 P) :
    IsCombinatorialManifoldWithBoundary 3 M := by
  have hPc : IsCompact P := hP.isPolyhedron.isCompact
  obtain ⟨C₀, hC₀fin, hC₀sp, hC₀, hC₀lo, -⟩ := h.exists_simplicialComplex_slab hP le_rfl
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) (Or.inr (by norm_num))
  obtain ⟨C₁, hC₁fin, hC₁sp, -, -, -⟩ := h.exists_simplicialComplex_slab hP
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by norm_num)
    (Or.inl (by norm_num))
  obtain ⟨C₂, hC₂fin, hC₂sp, hC₂, -, hC₂hi⟩ := h.exists_simplicialComplex_slab hP
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) le_rfl
    (Or.inl (by norm_num))
  let _ : Finite C₀.faces := hC₀fin.to_subtype
  let _ : Finite C₁.faces := hC₁fin.to_subtype
  let _ : Finite C₂.faces := hC₂fin.to_subtype
  have h02 : C₀.space ∩ C₂.space = f '' (P ×ˢ {0}) := by
    rw [hC₀sp, hC₂sp]
    exact h.image_strip_inter_ends (by norm_num) (by norm_num) (by norm_num)
  have hD₀ : IsPLBall 2 (f '' (P ×ˢ {0})) :=
    hP.of_isPLHomeomorphOn (h.isPLHomeomorphOn_slice hP.isPolyhedron (by norm_num))
  have hC₂top : f '' (P ×ˢ {0}) ⊆ (boundaryComplex 3 C₂).space := by
    rw [← h.image_top_eq_bottom]
    exact hC₂hi
  have hunion : C₀.space ∪ C₁.space ∪ C₂.space = M.space := by
    rw [hC₀sp, hC₁sp, hC₂sp, ← image_union, ← image_union, ← prod_union, ← prod_union,
      Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3),
      Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1),
      h.image_eq]
  have hseam : IsPLBall 3 (C₀.space ∪ C₂.space) :=
    isPLBall_union_of_boundary_disk C₀ C₂ hC₀ hC₂ (h02 ▸ hD₀) (h02 ▸ hC₀lo) (h02 ▸ hC₂top)
  have hprod := isPLBall_three_prod hP (isPLBall_Icc (by norm_num : (1 / 4 : ℝ) < 3 / 4))
  have hmid : IsPLBall 3 (f '' (P ×ˢ Icc (1 / 4) (3 / 4))) :=
    hprod.of_isPLHomeomorphOn (h.isPLHomeomorphOn_strip hP.isPolyhedron (by norm_num)
      (by norm_num) (Or.inl (by norm_num)))
  refine isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods (n := 2) M ?_
  intro p hp
  rw [← h.image_eq] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  by_cases hxm : 1 / 4 < x.2 ∧ x.2 < 3 / 4
  · refine ⟨f '' (P ×ˢ Icc (1 / 4) (3 / 4)), hmid, ?_, ?_⟩
    · rw [← h.image_eq]
      exact image_mono (prod_mono subset_rfl (Icc_subset_Icc (by norm_num) (by norm_num)))
    · refine mem_nhdsWithin.mpr ⟨(f '' (P ×ˢ Icc 0 (1 / 4)) ∪ f '' (P ×ˢ Icc (3 / 4) 1))ᶜ,
        ((h.isClosed_image_strip hPc le_rfl (by norm_num)).union
          (h.isClosed_image_strip hPc (by norm_num) le_rfl)).isOpen_compl, ?_, ?_⟩
      · rw [mem_compl_iff, mem_union, not_or]
        exact ⟨h.apply_notMem_image_strip hx le_rfl (by norm_num)
            (fun hmem => by linarith [hmem.2, hxm.1])
            (fun _ => ⟨by linarith [hxm.1], by linarith [hxm.2]⟩),
          h.apply_notMem_image_strip hx (by norm_num) le_rfl
            (fun hmem => by linarith [hmem.1, hxm.2])
            (fun _ => ⟨by linarith [hxm.1], by linarith [hxm.2]⟩)⟩
      · rintro y ⟨hyK, hyS⟩
        rw [mem_compl_iff, mem_union, not_or] at hyK
        rw [← h.image_eq] at hyS
        obtain ⟨z, hz, rfl⟩ := hyS
        by_cases hz1 : z.2 ≤ 1 / 4
        · exact (hyK.1 ⟨z, ⟨hz.1, hz.2.1, hz1⟩, rfl⟩).elim
        · by_cases hz2 : 3 / 4 ≤ z.2
          · exact (hyK.2 ⟨z, ⟨hz.1, hz2, hz.2.2⟩, rfl⟩).elim
          · exact ⟨z, ⟨hz.1, (not_le.mp hz1).le, (not_le.mp hz2).le⟩, rfl⟩
  · have hx' : x.2 ∉ Icc (1 / 3 : ℝ) (2 / 3) := fun hmem =>
      hxm ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    refine ⟨C₀.space ∪ C₂.space, hseam, ?_, ?_⟩
    · rw [← hunion]
      exact union_subset (subset_union_left.trans subset_union_left) subset_union_right
    · refine mem_nhdsWithin.mpr
        ⟨C₁.spaceᶜ, (isPolyhedron_space C₁).isClosed.isOpen_compl, ?_, ?_⟩
      · rw [mem_compl_iff, hC₁sp]
        exact h.apply_notMem_image_strip hx (by norm_num) (by norm_num) hx'
          (fun hend => by norm_num at hend)
      · rintro y ⟨hyC, hyS⟩
        rw [← hunion] at hyS
        rcases hyS with (hy | hy) | hy
        · exact Or.inl hy
        · exact (hyC hy).elim
        · exact Or.inr hy

end DifferentialGeometry.Topology.PiecewiseLinear

end CylindricalManifold

section MarkedSolidTorusSandwich

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Disk" => Metric.closedBall (0 : Plane) 1
local notation "Circle" => Metric.sphere (0 : Plane) 1

theorem IsSpine.image {P R : Set E3} {h : E3 → E3}
    (hR : IsSpine P R) (hh : IsEmbedding (P.domRestrict h)) :
    IsSpine (h '' P) (h '' R) := by
  obtain ⟨Φ, p, hp, hR⟩ := hR
  let e := hh.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict h P))
  refine ⟨Φ.trans e, p, hp, ?_⟩
  rw [hR]
  simp only [image_image]
  rfl

theorem exists_toroidalShell_sandwich_of_marked_product_image
    {P R T V : Set E3} {h : E3 → E3}
    (hh : IsEmbedding (V.domRestrict h)) (hPV : P ⊆ V)
    (Φ : (Disk × Circle) ≃ₜ P)
    (hR : R = Subtype.val '' (Φ '' {z | (z.1 : Plane) = 0}))
    (hRT : h '' R ⊆ interior T) (hTP : T ⊆ interior (h '' P)) :
    ∃ S₁ S₂ : Set E3, IsTopologicalSolidTorus S₁ ∧ IsTopologicalSolidTorus S₂ ∧
      S₁ ⊆ interior T ∧ T ⊆ interior S₂ ∧
      IsToroidalShell (closure (S₂ \ S₁)) (frontier S₁) (frontier S₂) ∧
      IsSpine S₁ (h '' R) := by
  have hP : IsEmbedding (P.domRestrict h) := hh.comp (IsEmbedding.inclusion hPV)
  have hspine : IsSpine P R := by
    refine ⟨Φ, 0, ?_, hR⟩
    rw [interior_closedBall _ one_ne_zero]
    exact Metric.mem_ball_self zero_lt_one
  have hspineImage := hspine.image hP
  obtain ⟨S₁, hS₁, hS₁T, -, hshell, hcore⟩ :=
    hspineImage.exists_inner_torus_of_isOpen isOpen_interior hRT
  let e := hP.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict h P))
  exact ⟨S₁, h '' P, hS₁, ⟨(Φ.trans e).symm⟩, hS₁T, hTP, hshell, hcore⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end MarkedSolidTorusSandwich

section SolidTorusThickening

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem isConnected_of_isPLTorus {S : Set E3} (hS : IsPLTorus S) : IsConnected S := by
  obtain ⟨-, ⟨e⟩⟩ := hS
  have hcircle : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    apply isConnected_sphere _ _ zero_le_one
    rw [← Module.finrank_eq_rank]
    norm_num
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.mp hcircle
  let _ : ConnectedSpace S := e.symm.surjective.connectedSpace e.symm.continuous
  exact isConnected_iff_connectedSpace.mpr inferInstance

private theorem isPolyhedralManifold_of_isPLTorus {S : Set E3} (hS : IsPLTorus S) :
    IsPolyhedralManifold (n := 3) 2 S := by
  classical
  obtain ⟨hpoly, ⟨e⟩⟩ := hS
  obtain ⟨K, hKfin, hKS⟩ := hpoly.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK := isCombinatorialManifold_two_of_homeomorph_sphere_prod K
    ((Homeomorph.setCongr hKS).trans e)
  let ec := chartAt E3 (0 : E3)
  have htarget : K.space ⊆ ec.target := by
    simp only [ec, chartAt_self_eq, OpenPartialHomeomorph.refl_target]
    exact subset_univ _
  have h := isPolyhedralManifold_of_pieceIn
    (chartPieceOfComplex ec (chart_mem_atlas E3 (0 : E3)) K htarget) hK
  simpa only [ec, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, image_id, hKS] using h

theorem IsCombinatorialSolidTorus.exists_thickening_fixed_on_compact {N A U : Set E3}
    (hN : IsCombinatorialSolidTorus N) (hA : IsCompact A) (hAN : A ⊆ interior N)
    (hU : IsOpen U) (hNU : N ⊆ U) :
    ∃ P : Set E3, P ⊆ U ∧ N ⊆ interior P ∧
      ∃ e : N ≃ₜ P, ∀ x : N, (x : E3) ∈ A → (e x : E3) = (x : E3) := by
  have hregular : closure (interior N) = N := by
    apply Subset.antisymm (closure_minimal interior_subset hN.isPolyhedron.isClosed)
    obtain ⟨-, n, -, C, -, hcover, hball, -⟩ := hN
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ hx)
    have hsub : (C i).space ⊆ N := (subset_iUnion (fun j => (C j).space) i).trans
      hcover.subset
    exact closure_mono (interior_mono hsub) ((hball i).closure_interior.symm ▸ hi)
  have hfront := hN.isPLTorus_frontier
  have hpoly := isPolyhedralManifold_of_isPLTorus hfront
  have hconn := isConnected_of_isPLTorus hfront
  exact (hpoly.isBicollared (hpoly.isTwoSided hconn)).exists_thickening_fixed_on_closed
    hregular hconn hfront.1.isCompact hA.isClosed hAN hU hNU

end DifferentialGeometry.Topology.PiecewiseLinear

end SolidTorusThickening

section TorusMeridian

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_embedded_solid_torus_meridian :
    ∃ (N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (C D : Set (EuclideanSpace ℝ (Fin 3))) (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      N.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 N ∧
      IsTopologicalSolidTorus N.space ∧
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ r '' stdSimplexBoundary 2 = C ∧
      IsPLSphere 1 C ∧ D ⊆ N.space ∧ frontier N.space ∩ D = C ∧
      D \ C ⊆ interior N.space ∧ (D \ frontier N.space).Nonempty ∧
      IsConnected (frontier N.space \ C) ∧
      Homology.bettiOne (frontier N.space) = 2 ∧
      ∃ (hCb : C ⊆ frontier N.space) (hCN : C ⊆ N.space),
        ¬ (⟨Set.inclusion hCb, continuous_inclusion hCb⟩ : C(C, frontier N.space)).Nullhomotopic ∧
        (⟨Set.inclusion hCN, continuous_inclusion hCN⟩ : C(C, N.space)).Nullhomotopic ∧
        ∃ (x : C) (p : Path x x),
          FundamentalGroup.map (⟨Set.inclusion hCb, continuous_inclusion hCb⟩ :
            C(C, frontier N.space)) x
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) ≠ 1 ∧
          FundamentalGroup.map (⟨Set.inclusion hCN, continuous_inclusion hCN⟩ :
            C(C, N.space)) x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = 1 := by
  obtain ⟨f, K, R, P, hKfin, hRfin, hPfin, hK, hKc, htorus, hKsp, hR, hRc, hRcl,
    hcover, htrace, hRbd, hW, hC, hWnhds, hn, hCc, hDmid, hDmeet, hr₀, hr₁, hdis,
    hKmeet₀, hKmeet₁, hmeet₀, hmeet₁, hbd₀, hbd₁, hP, hPsp, hβK, hβP, hlt, hregion⟩ :=
      exists_embedded_torus_compression_separating_points
  obtain ⟨N, q, z, hNfin, hN, hsolid, hf, hends, hKfront, hball, hPfront,
    -, -, -, -, -⟩ := hregion
  let C := f '' (stdSimplexBoundary 2 ×ˢ {(1 / 4 : ℝ)})
  let D := f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(1 / 4 : ℝ)})
  let r := fun x => f (x, (1 / 4 : ℝ))
  have hboundary : r '' stdSimplexBoundary 2 = C := by
    dsimp [r, C]
    rw [prod_singleton, image_image]
  have hCD : C ⊆ D := image_mono (fun _ hx => ⟨hx.1.1, hx.2⟩)
  have hDN : D ⊆ N.space := by
    rw [← hf.image_eq]
    exact image_mono (fun _ hx => ⟨hx.1, hx.2.symm ▸ by norm_num⟩)
  have hDball : IsPLBall 2 D := ⟨r, hDmid⟩
  have hnull := hDball.nullhomotopic_inclusion hCD hDN
  rw [hKfront] at hDmeet hn hCc hβK
  obtain ⟨hCb, hnon⟩ := hn
  have hDint : D \ C ⊆ interior N.space := by
    intro y hy
    by_contra hnot
    exact hy.2 (hDmeet.subset ⟨⟨subset_closure (hDN hy.1), hnot⟩, hy.1⟩)
  obtain ⟨x, hxD, hxnot⟩ := hDmid.isConnected_sdiff_image_stdSimplexBoundary.nonempty
  have hxnotb : x ∉ frontier N.space := by
    intro hxb
    exact hxnot (hboundary.symm.subset (hDmeet.subset ⟨hxb, hxD⟩))
  obtain ⟨e⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hC
  let c : C := e 0
  let p : @Path ↥C _ c c := @circleToPath ↥C _ c (⟨(e : C(loopCircle, C)), rfl⟩ : basedCircleLoop c)
  have hp : pathToCircle p = (e : C(loopCircle, C)) :=
    congrArg Subtype.val ((basedPathCircleHomeomorph c).apply_symm_apply
      (⟨(e : C(loopCircle, C)), rfl⟩ : basedCircleLoop c))
  let i : C(C, frontier N.space) := ⟨Set.inclusion hCb, continuous_inclusion hCb⟩
  have hnontrivial :
      FundamentalGroup.map i c (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) ≠ 1 := by
    intro h
    have h' : Path.Homotopic.Quotient.mk (p.map i.continuous) =
        Path.Homotopic.Quotient.mk (Path.refl (i c)) := congrArg CategoryTheory.End.asHom h
    have hnul := (pathToCircle_nullhomotopic_iff (p.map i.continuous)).mpr
      (Path.Homotopic.Quotient.eq.mp h')
    rw [pathToCircle_natural, hp] at hnul
    have hback := hnul.comp_left (e.symm : C(C, loopCircle))
    apply hnon
    convert hback using 1
    apply ContinuousMap.ext
    intro y
    exact congrArg i (e.apply_symm_apply y).symm
  refine ⟨N, C, D, r, hNfin, hN, hsolid, hDmid, hboundary, hC, hDN, hDmeet, hDint,
    ⟨x, hxD, hxnotb⟩, hCc, hβK, hCb, hCD.trans hDN, hnon, hnull, c, p,
    hnontrivial, ?_⟩
  exact fundamentalGroup_map_eq_one_of_nullhomotopic _ hnull c _

end DifferentialGeometry.Topology.PiecewiseLinear

end TorusMeridian
