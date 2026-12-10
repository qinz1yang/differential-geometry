/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.FundamentalGroup.Nullhomotopy
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCircleBicollar
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCompressionSeparation
public import DifferentialGeometry.Topology.FundamentalGroup.CollaredClosedCover
public import DifferentialGeometry.Topology.FundamentalGroup.SimplyConnected
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInteriorConnected
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCutting

public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
private theorem isConnected_sdiff_and_closure_eq_of_inter_subset_boundary
    {n : ℕ} {A : Geometry.SimplicialComplex ℝ E} [Finite A.faces]
    (hA : IsCombinatorialManifoldWithBoundary (n + 1) A) (hAc : IsConnected A.space)
    {T : Set E} (hT : A.space ∩ T ⊆ (boundaryComplex (n + 1) A).space) :
    IsConnected (A.space \ T) ∧ closure (A.space \ T) = A.space := by
  have hsub : A.space \ (boundaryComplex (n + 1) A).space ⊆ A.space \ T :=
    fun _ hx => ⟨hx.1, fun h => hx.2 (hT ⟨hx.1, h⟩)⟩
  exact ⟨(hA.isConnected_sdiff_boundaryComplex_space hAc).subset_closure hsub
    (sdiff_subset.trans hA.space_subset_closure_sdiff_boundaryComplex_space),
    Subset.antisymm (closure_minimal sdiff_subset (isPolyhedron_space A).isClosed)
      (hA.space_subset_closure_sdiff_boundaryComplex_space.trans (closure_mono hsub))⟩

open Classical in
private theorem isConnected_preimage_sdiff_and_closure_eq_of_inter_subset_boundary
    {n : ℕ} {K A : Geometry.SimplicialComplex ℝ E} [Finite A.faces]
    (hA : IsCombinatorialManifoldWithBoundary (n + 1) A) (hAc : IsConnected A.space)
    {T : Set E} (hT : A.space ∩ T ⊆ (boundaryComplex (n + 1) A).space)
    (hAK : A.space ⊆ K.space) :
    IsConnected (((↑) : K.space → E) ⁻¹' (A.space \ T)) ∧
      closure (((↑) : K.space → E) ⁻¹' (A.space \ T)) =
        ((↑) : K.space → E) ⁻¹' A.space := by
  obtain ⟨hc, hcl⟩ := isConnected_sdiff_and_closure_eq_of_inter_subset_boundary hA hAc hT
  constructor
  · refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := hc.nonempty
      exact ⟨⟨x, hAK hx.1⟩, hx⟩
    · apply _root_.Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      simpa only [Subtype.image_preimage_coe,
        inter_eq_right.mpr (sdiff_subset.trans hAK)] using hc.isPreconnected
  · rw [_root_.Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      Subtype.image_preimage_coe, inter_eq_right.mpr (sdiff_subset.trans hAK), hcl]

open Classical in
theorem closure_collar_component_eq_of_manifold_pair
    {K L A B : Geometry.SimplicialComplex ℝ E} [Finite A.faces] [Finite B.faces]
    (hA : IsCombinatorialManifoldWithBoundary 3 A)
    (hB : IsCombinatorialManifoldWithBoundary 3 B)
    (hAc : IsConnected A.space) (hBc : IsConnected B.space)
    (hcover : A.space ∪ B.space = K.space) (hmeet : A.space ∩ B.space = L.space)
    (hAbd : L.space ⊆ (boundaryComplex 3 A).space)
    (hBbd : L.space ⊆ (boundaryComplex 3 B).space)
    (hLK : L.space ⊆ K.space)
    (y : ((Set.range (Set.inclusion hLK))ᶜ : Set K.space)) :
    closure (Subtype.val '' connectedComponent y) = ((↑) : K.space → E) ⁻¹' A.space ∨
      closure (Subtype.val '' connectedComponent y) = ((↑) : K.space → E) ⁻¹' B.space := by
  let P : Set K.space := ((↑) : K.space → E) ⁻¹' A.space
  let Q : Set K.space := ((↑) : K.space → E) ⁻¹' B.space
  have hAK : A.space ⊆ K.space := subset_union_left.trans hcover.subset
  have hBK : B.space ⊆ K.space := subset_union_right.trans hcover.subset
  obtain ⟨hPc, hPcl⟩ := isConnected_preimage_sdiff_and_closure_eq_of_inter_subset_boundary
    hA hAc (hmeet.subset.trans hAbd) hAK
  obtain ⟨hQc, hQcl⟩ := isConnected_preimage_sdiff_and_closure_eq_of_inter_subset_boundary
    hB hBc ((inter_comm B.space A.space).trans hmeet |>.subset.trans hBbd) hBK
  have hPQ : ((Set.range (Set.inclusion hLK))ᶜ : Set K.space) = (P ∪ Q) \ (P ∩ Q) := by
    change (Set.range (Set.inclusion hLK))ᶜ =
      (((↑) : K.space → E) ⁻¹' A.space ∪ ((↑) : K.space → E) ⁻¹' B.space) \
        (((↑) : K.space → E) ⁻¹' A.space ∩ ((↑) : K.space → E) ⁻¹' B.space)
    rw [Set.range_inclusion, ← preimage_union, ← preimage_inter, hcover, hmeet]
    simp only [Subtype.coe_preimage_self, compl_eq_univ_sdiff]
    rfl
  rw [← connectedComponentIn_eq_image y.property]
  have h := closure_connectedComponentIn_sdiff_inter_eq_or_eq
    ((isPolyhedron_space A).isClosed.preimage continuous_subtype_val)
    ((isPolyhedron_space B).isClosed.preimage continuous_subtype_val)
    hPc.isPreconnected hQc.isPreconnected hPcl hQcl (hPQ.subset y.property)
  have hcomp := congrArg (fun T : Set K.space => closure (connectedComponentIn T y.val)) hPQ
  exact h.imp hcomp.trans hcomp.trans

open Classical in
theorem exists_nontrivial_fundamentalGroup_kernel_of_manifold_pair_of_map_eq_one
    {K L A B : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    [Finite A.faces] [Finite B.faces]
    (hA : IsCombinatorialManifoldWithBoundary 3 A)
    (hB : IsCombinatorialManifoldWithBoundary 3 B)
    (hAc : IsConnected A.space) (hBc : IsConnected B.space)
    (hcover : A.space ∪ B.space = K.space) (hmeet : A.space ∩ B.space = L.space)
    (hAbd : L.space ⊆ (boundaryComplex 3 A).space)
    (hBbd : L.space ⊆ (boundaryComplex 3 B).space)
    (hLc : IsConnected L.space)
    (hLK : L.space ⊆ K.space) (c : VanKampen.TwoSidedCollarSeparation.TwoSidedCollar (Set.inclusion hLK))
    (s : L.space) (g : FundamentalGroup L.space s) (hg : g ≠ 1)
    (hnull : FundamentalGroup.map (⟨Set.inclusion hLK, continuous_inclusion hLK⟩ :
      C(L.space, K.space)) s g = 1) :
    ∃ g : FundamentalGroup L.space s, g ≠ 1 ∧
      ((∃ hLA : L.space ⊆ A.space,
          FundamentalGroup.map (⟨Set.inclusion hLA, continuous_inclusion hLA⟩ :
            C(L.space, A.space)) s g = 1) ∨
        ∃ hLB : L.space ⊆ B.space,
          FundamentalGroup.map (⟨Set.inclusion hLB, continuous_inclusion hLB⟩ :
            C(L.space, B.space)) s g = 1) := by
  let _ : PathConnectedSpace L.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace L hLc)
  let P : Set K.space := ((↑) : K.space → E) ⁻¹' A.space
  let Q : Set K.space := ((↑) : K.space → E) ⁻¹' B.space
  have hAK : A.space ⊆ K.space := subset_union_left.trans hcover.subset
  have hBK : B.space ⊆ K.space := subset_union_right.trans hcover.subset
  obtain ⟨_, hPcl⟩ := isConnected_preimage_sdiff_and_closure_eq_of_inter_subset_boundary
    hA hAc (hmeet.subset.trans hAbd) hAK
  obtain ⟨_, hQcl⟩ := isConnected_preimage_sdiff_and_closure_eq_of_inter_subset_boundary
    hB hBc ((inter_comm B.space A.space).trans hmeet |>.subset.trans hBbd) hBK
  let eP : P ≃ₜ A.space :=
    _root_.Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by
      rw [Subtype.range_val]
      exact hAK)
  let eQ : Q ≃ₜ B.space :=
    _root_.Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by
      rw [Subtype.range_val]
      exact hBK)
  let _ : PathConnectedSpace A.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace A hAc)
  let _ : PathConnectedSpace B.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace B hBc)
  let _ : PathConnectedSpace P := eP.symm.surjective.pathConnectedSpace eP.symm.continuous
  let _ : PathConnectedSpace Q := eQ.symm.surjective.pathConnectedSpace eQ.symm.continuous
  have hPQ : P ∪ Q = univ := by
    change ((↑) : K.space → E) ⁻¹' A.space ∪ ((↑) : K.space → E) ⁻¹' B.space = univ
    rw [← preimage_union, hcover, Subtype.coe_preimage_self]
  have hPQmeet : P ∩ Q = Set.range (Set.inclusion hLK) := by
    change ((↑) : K.space → E) ⁻¹' A.space ∩ ((↑) : K.space → E) ⁻¹' B.space = _
    rw [← preimage_inter, hmeet, Set.range_inclusion]
    rfl
  have hLA : L.space ⊆ A.space := hmeet.symm.subset.trans inter_subset_left
  have hLB : L.space ⊆ B.space := hmeet.symm.subset.trans inter_subset_right
  obtain ⟨a, ha, hside⟩ :=
    c.exists_nontrivial_fundamentalGroup_kernel_of_closed_cover hPQ hPQmeet hPcl hQcl
      s g hg hnull
  have transfer {R : Geometry.SimplicialComplex ℝ E} {Z : Set K.space}
      (f : C(L.space, Z)) (hf : ∀ x, (f x).val = Set.inclusion hLK x)
      (hZ : Z = ((↑) : K.space → E) ⁻¹' R.space) (hLR : L.space ⊆ R.space)
      (hfn : FundamentalGroup.map f s a = 1) :
      FundamentalGroup.map (⟨Set.inclusion hLR, continuous_inclusion hLR⟩ :
        C(L.space, R.space)) s a = 1 := by
    let d : C(Z, R.space) :=
      ⟨fun x => ⟨x.val.val, hZ.subset x.property⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have heq : (⟨Set.inclusion hLR, continuous_inclusion hLR⟩ : C(L.space, R.space)) =
        d.comp f := by
      ext x
      exact (congrArg Subtype.val (hf x)).symm
    rw [heq]
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.map a.toPath (d.comp f) = Path.Homotopic.Quotient.refl _
    rw [Path.Homotopic.Quotient.map_comp]
    change (FundamentalGroup.map d _ (FundamentalGroup.map f s a)).asHom =
      (1 : FundamentalGroup R.space (d (f s))).asHom
    rw [hfn, map_one]
  refine ⟨a, ha, ?_⟩
  rcases hside with hn | hp
  · exact Or.inl ⟨hLA, transfer _ (fun _ => rfl) rfl hLA hn⟩
  · exact Or.inr ⟨hLB, transfer _ (fun _ => rfl) rfl hLB hp⟩

open Classical in
theorem exists_nontrivial_fundamentalGroup_kernel_of_manifold_pair
    {K L A B : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    [Finite A.faces] [Finite B.faces] [SimplyConnectedSpace K.space]
    (hA : IsCombinatorialManifoldWithBoundary 3 A)
    (hB : IsCombinatorialManifoldWithBoundary 3 B)
    (hAc : IsConnected A.space) (hBc : IsConnected B.space)
    (hcover : A.space ∪ B.space = K.space) (hmeet : A.space ∩ B.space = L.space)
    (hAbd : L.space ⊆ (boundaryComplex 3 A).space)
    (hBbd : L.space ⊆ (boundaryComplex 3 B).space)
    (hLc : IsConnected L.space) (hLn : ¬ SimplyConnectedSpace L.space)
    (hLK : L.space ⊆ K.space) (c : VanKampen.TwoSidedCollarSeparation.TwoSidedCollar (Set.inclusion hLK))
    (s : L.space) :
    ∃ g : FundamentalGroup L.space s, g ≠ 1 ∧
      ((∃ hLA : L.space ⊆ A.space,
          FundamentalGroup.map (⟨Set.inclusion hLA, continuous_inclusion hLA⟩ :
            C(L.space, A.space)) s g = 1) ∨
        ∃ hLB : L.space ⊆ B.space,
          FundamentalGroup.map (⟨Set.inclusion hLB, continuous_inclusion hLB⟩ :
            C(L.space, B.space)) s g = 1) := by
  let _ : PathConnectedSpace L.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace L hLc)
  obtain ⟨g, hg⟩ := exists_fundamentalGroup_ne_one_of_not_simplyConnectedSpace hLn s
  exact exists_nontrivial_fundamentalGroup_kernel_of_manifold_pair_of_map_eq_one
    hA hB hAc hBc hcover hmeet hAbd hBbd hLc hLK c s g hg (Subsingleton.elim _ _)

open Classical in
theorem exists_boundary_component_kernel_of_manifold_pair_of_map_eq_one
    {K L A B : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    [Finite A.faces] [Finite B.faces]
    (hA : IsCombinatorialManifoldWithBoundary 3 A)
    (hB : IsCombinatorialManifoldWithBoundary 3 B)
    (hAc : IsConnected A.space) (hBc : IsConnected B.space)
    (hcover : A.space ∪ B.space = K.space) (hmeet : A.space ∩ B.space = L.space)
    (cA : ConnectedComponents (boundaryComplex 3 A).space)
    (cB : ConnectedComponents (boundaryComplex 3 B).space)
    (hCA : (connectedComponentComplex (boundaryComplex 3 A) cA).space = L.space)
    (hCB : (connectedComponentComplex (boundaryComplex 3 B) cB).space = L.space)
    (hLc : IsConnected L.space)
    (hLK : L.space ⊆ K.space) (c : VanKampen.TwoSidedCollarSeparation.TwoSidedCollar (Set.inclusion hLK))
    (s : L.space) (g : FundamentalGroup L.space s) (hg : g ≠ 1)
    (hnull : FundamentalGroup.map (⟨Set.inclusion hLK, continuous_inclusion hLK⟩ :
      C(L.space, K.space)) s g = 1) :
    (∃ (hsub : (connectedComponentComplex (boundaryComplex 3 A) cA).space ⊆ A.space)
        (x : (connectedComponentComplex (boundaryComplex 3 A) cA).space)
        (g : FundamentalGroup (connectedComponentComplex (boundaryComplex 3 A) cA).space x),
      g ≠ 1 ∧ FundamentalGroup.map (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
        C((connectedComponentComplex (boundaryComplex 3 A) cA).space, A.space)) x g = 1) ∨
    ∃ (hsub : (connectedComponentComplex (boundaryComplex 3 B) cB).space ⊆ B.space)
        (x : (connectedComponentComplex (boundaryComplex 3 B) cB).space)
        (g : FundamentalGroup (connectedComponentComplex (boundaryComplex 3 B) cB).space x),
      g ≠ 1 ∧ FundamentalGroup.map (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
        C((connectedComponentComplex (boundaryComplex 3 B) cB).space, B.space)) x g = 1 := by
  have hAbd : L.space ⊆ (boundaryComplex 3 A).space := by
    rw [← hCA, connectedComponentComplex_space]
    rintro _ ⟨p, _, rfl⟩
    exact p.property
  have hBbd : L.space ⊆ (boundaryComplex 3 B).space := by
    rw [← hCB, connectedComponentComplex_space]
    rintro _ ⟨p, _, rfl⟩
    exact p.property
  obtain ⟨a, ha, hside⟩ := exists_nontrivial_fundamentalGroup_kernel_of_manifold_pair_of_map_eq_one
    hA hB hAc hBc hcover hmeet hAbd hBbd hLc hLK c s g hg hnull
  rcases hside with ⟨hLA, hnull⟩ | ⟨hLB, hnull⟩
  · left
    rw [hCA]
    exact ⟨hLA, s, a, ha, hnull⟩
  · right
    rw [hCB]
    exact ⟨hLB, s, a, ha, hnull⟩

open Classical in
theorem exists_boundary_component_kernel_of_manifold_pair
    {K L A B : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    [Finite A.faces] [Finite B.faces] [SimplyConnectedSpace K.space]
    (hA : IsCombinatorialManifoldWithBoundary 3 A)
    (hB : IsCombinatorialManifoldWithBoundary 3 B)
    (hAc : IsConnected A.space) (hBc : IsConnected B.space)
    (hcover : A.space ∪ B.space = K.space) (hmeet : A.space ∩ B.space = L.space)
    (cA : ConnectedComponents (boundaryComplex 3 A).space)
    (cB : ConnectedComponents (boundaryComplex 3 B).space)
    (hCA : (connectedComponentComplex (boundaryComplex 3 A) cA).space = L.space)
    (hCB : (connectedComponentComplex (boundaryComplex 3 B) cB).space = L.space)
    (hLc : IsConnected L.space) (hLn : ¬ SimplyConnectedSpace L.space)
    (hLK : L.space ⊆ K.space) (c : VanKampen.TwoSidedCollarSeparation.TwoSidedCollar (Set.inclusion hLK))
    (s : L.space) :
    (∃ (hsub : (connectedComponentComplex (boundaryComplex 3 A) cA).space ⊆ A.space)
        (x : (connectedComponentComplex (boundaryComplex 3 A) cA).space)
        (g : FundamentalGroup (connectedComponentComplex (boundaryComplex 3 A) cA).space x),
      g ≠ 1 ∧ FundamentalGroup.map (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
        C((connectedComponentComplex (boundaryComplex 3 A) cA).space, A.space)) x g = 1) ∨
    ∃ (hsub : (connectedComponentComplex (boundaryComplex 3 B) cB).space ⊆ B.space)
        (x : (connectedComponentComplex (boundaryComplex 3 B) cB).space)
        (g : FundamentalGroup (connectedComponentComplex (boundaryComplex 3 B) cB).space x),
      g ≠ 1 ∧ FundamentalGroup.map (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
        C((connectedComponentComplex (boundaryComplex 3 B) cB).space, B.space)) x g = 1 := by
  have hAbd : L.space ⊆ (boundaryComplex 3 A).space := by
    rw [← hCA, connectedComponentComplex_space]
    rintro _ ⟨p, _, rfl⟩
    exact p.property
  have hBbd : L.space ⊆ (boundaryComplex 3 B).space := by
    rw [← hCB, connectedComponentComplex_space]
    rintro _ ⟨p, _, rfl⟩
    exact p.property
  obtain ⟨a, ha, hside⟩ := exists_nontrivial_fundamentalGroup_kernel_of_manifold_pair
    hA hB hAc hBc hcover hmeet hAbd hBbd hLc hLn hLK c s
  rcases hside with ⟨hLA, hnull⟩ | ⟨hLB, hnull⟩
  · left
    rw [hCA]
    exact ⟨hLA, s, a, ha, hnull⟩
  · right
    rw [hCB]
    exact ⟨hLB, s, a, ha, hnull⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_boundary_component_kernel_of_interior_inclusion
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hdim : Module.finrank ℝ E = 3)
    (hLint : L.space ⊆ K.space \ (boundaryComplex 3 K).space)
    (hKc : IsPreconnected K.space) (hLc : IsConnected L.space)
    (s : L.space) (g : FundamentalGroup L.space s) (hg : g ≠ 1)
    (hnull : FundamentalGroup.map
      (⟨Set.inclusion (hLint.trans sdiff_subset), continuous_inclusion _⟩ :
        C(L.space, K.space)) s g = 1)
    {U : Set E} (hU : U ∈ 𝓝ˢ[K.space] L.space) :
    ∃ (hLK : L.space ⊆ K.space) (c : VanKampen.TwoSidedCollarSeparation.TwoSidedCollar (Set.inclusion hLK)),
      range (((↑) : K.space → E) ∘ c.toFun) ⊆ U ∧
      ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
        letI := hRfin.to_subtype
        IsCombinatorialManifoldWithBoundary 3 R ∧ IsConnected R.space ∧ IsOrientable 3 R ∧
        R.space ⊆ K.space ∧
        (boundaryComplex 3 R).space = L.space ∪ (R.space ∩ (boundaryComplex 3 K).space) ∧
        ∃ d : ConnectedComponents (boundaryComplex 3 R).space,
          (PiecewiseLinear.connectedComponentComplex (boundaryComplex 3 R) d).space = L.space ∧
          ∃ (hsub : (PiecewiseLinear.connectedComponentComplex (boundaryComplex 3 R) d).space ⊆
                R.space)
            (x : (PiecewiseLinear.connectedComponentComplex (boundaryComplex 3 R) d).space)
            (a : FundamentalGroup
              (PiecewiseLinear.connectedComponentComplex (boundaryComplex 3 R) d).space x),
            a ≠ 1 ∧ FundamentalGroup.map (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
              C((PiecewiseLinear.connectedComponentComplex (boundaryComplex 3 R) d).space,
                R.space)) x a = 1 := by
  obtain ⟨A, B, hAfin, hBfin, hA, hB, hAc, hBc, hAo, hBo, hcover, hmeet,
    hAbd, hBbd, ⟨cA, hCA⟩, ⟨cB, hCB⟩⟩ :=
      hK.exists_manifold_pair_of_surface_interior hL hdim hLint hKc hLc
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  have hLK : L.space ⊆ K.space := hLint.trans sdiff_subset
  have hLi : L.space ⊆ interior K.space := by
    intro x hx
    have h := hLint hx
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK] at h
    exact not_not.mp (fun hn => h.2 ⟨subset_closure h.1, hn⟩)
  have htwo := (hL.isTwoSided L hdim hLc).preimage_of_isInducing
    _root_.Topology.IsEmbedding.subtypeVal.isInducing (by
      rw [Subtype.range_val]
      exact subset_interior_iff_mem_nhdsSet.mp hLi)
  obtain ⟨c, hc⟩ := hK.exists_twoSidedCollar_of_interior_surface hL hLK
    (disjoint_left.mpr (fun _ hx hy => (hLint hx).2 hy)) htwo hU
  have hkernel := exists_boundary_component_kernel_of_manifold_pair_of_map_eq_one
    hA hB hAc hBc hcover hmeet cA cB hCA hCB hLc hLK c s g hg hnull
  refine ⟨hLK, c, hc, ?_⟩
  rcases hkernel with ⟨hsub, x, a, ha, hnull⟩ | ⟨hsub, x, a, ha, hnull⟩
  · exact ⟨A, hAfin, hA, hAc, hAo, subset_union_left.trans hcover.subset,
      hAbd, cA, hCA, hsub, x, a, ha, hnull⟩
  · exact ⟨B, hBfin, hB, hBc, hBo, subset_union_right.trans hcover.subset,
      hBbd, cB, hCB, hsub, x, a, ha, hnull⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_boundary_component_kernel_of_interior_surface
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    [SimplyConnectedSpace K.space]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hdim : Module.finrank ℝ E = 3)
    (hLint : L.space ⊆ K.space \ (boundaryComplex 3 K).space)
    (hLc : IsConnected L.space) (s : L.space) (g : FundamentalGroup L.space s) (hg : g ≠ 1)
    {U : Set E} (hU : U ∈ 𝓝ˢ[K.space] L.space) :
    ∃ (hLK : L.space ⊆ K.space) (c : VanKampen.TwoSidedCollarSeparation.TwoSidedCollar (Set.inclusion hLK)),
      range (((↑) : K.space → E) ∘ c.toFun) ⊆ U ∧
      ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
        letI := hRfin.to_subtype
        IsCombinatorialManifoldWithBoundary 3 R ∧ IsConnected R.space ∧ IsOrientable 3 R ∧
        R.space ⊆ K.space ∧
        (boundaryComplex 3 R).space = L.space ∪ (R.space ∩ (boundaryComplex 3 K).space) ∧
        ∃ d : ConnectedComponents (boundaryComplex 3 R).space,
          (PiecewiseLinear.connectedComponentComplex (boundaryComplex 3 R) d).space = L.space ∧
          ∃ (hsub : (PiecewiseLinear.connectedComponentComplex (boundaryComplex 3 R) d).space ⊆
                R.space)
            (x : (PiecewiseLinear.connectedComponentComplex (boundaryComplex 3 R) d).space)
            (a : FundamentalGroup
              (PiecewiseLinear.connectedComponentComplex (boundaryComplex 3 R) d).space x),
            a ≠ 1 ∧ FundamentalGroup.map (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
              C((PiecewiseLinear.connectedComponentComplex (boundaryComplex 3 R) d).space,
                R.space)) x a = 1 := by
  exact hK.exists_boundary_component_kernel_of_interior_inclusion hL hdim hLint
    (isPreconnected_iff_preconnectedSpace.mpr inferInstance) hLc s g hg
    (Subsingleton.elim _ _) hU

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_essential_disk_of_loop_theorem
    (h252 : OrientableLoopTheorem) {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hdim : Module.finrank ℝ E = 3)
    (hLint : L.space ⊆ K.space \ (boundaryComplex 3 K).space)
    (hKc : IsPreconnected K.space) (hLc : IsConnected L.space)
    (s : L.space) (g : FundamentalGroup L.space s) (hg : g ≠ 1)
    (hnull : FundamentalGroup.map
      (⟨Set.inclusion (hLint.trans sdiff_subset), continuous_inclusion _⟩ :
        C(L.space, K.space)) s g = 1)
    {U : Set E} (hU : U ∈ 𝓝ˢ[K.space] L.space) :
    ∃ (hLK : L.space ⊆ K.space) (c : VanKampen.TwoSidedCollarSeparation.TwoSidedCollar (Set.inclusion hLK)),
      range (((↑) : K.space → E) ∘ c.toFun) ⊆ U ∧
      ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
        D ⊆ K.space \ (boundaryComplex 3 K).space ∧
        D ∩ L.space = r '' stdSimplexBoundary 2 ∧
        ∃ hboundary : r '' stdSimplexBoundary 2 ⊆ L.space,
          ¬ (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
            C(r '' stdSimplexBoundary 2, L.space)).Nullhomotopic := by
  obtain ⟨hLK, c, hc, R, hRfin, hR, _, hRo, hRK, hRbd, d, hd, hsub, x, a, ha, han⟩ :=
    hK.exists_boundary_component_kernel_of_interior_inclusion hL hdim hLint
      hKc hLc s g hg hnull hU
  let _ : Finite R.faces := hRfin.to_subtype
  obtain ⟨γ, hγ, hγnull⟩ :=
    exists_non_nullhomotopic_freeLoop_of_nontrivial_fundamentalGroup_kernel
      (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
        C((PiecewiseLinear.connectedComponentComplex (boundaryComplex 3 R) d).space,
          R.space)) x a ha han
  obtain ⟨D, r, hr, hDR, hDbd, hboundary, hnon⟩ :=
    h252 R inferInstance hR hRo d hsub γ hγnull hγ
  have hJL : r '' stdSimplexBoundary 2 ⊆ L.space := hboundary.trans hd.subset
  have hmeet : D ∩ L.space = r '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · exact fun _ hx => hDbd.subset ⟨hx.1, hRbd.symm.subset (Or.inl hx.2)⟩
    · exact fun _ hx => ⟨(hDbd.symm.subset hx).1, hJL hx⟩
  have hDK : D ⊆ K.space \ (boundaryComplex 3 K).space := by
    intro y hy
    refine ⟨hRK (hDR hy), ?_⟩
    intro hyold
    have hybd : y ∈ (boundaryComplex 3 R).space :=
      hRbd.symm.subset (Or.inr ⟨hDR hy, hyold⟩)
    exact (hLint (hJL (hDbd.subset ⟨hy, hybd⟩))).2 hyold
  refine ⟨hLK, c, hc, D, r, hr, hDK, hmeet, ?_⟩
  rw [← hd]
  exact ⟨hboundary, hnon⟩

open Classical in
theorem IsCombinatorialManifold.exists_essential_disk_in_neighborhood_of_fundamentalGroup_map_eq_one
    (h252 : OrientableLoopTheorem) (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hdim : Module.finrank ℝ E = 3)
    (hLc : IsConnected L.space) {U : Set E} (hU : IsOpen U) (hLU : L.space ⊆ U)
    (x : L.space) (g : FundamentalGroup L.space x) (hg : g ≠ 1)
    (hmap : FundamentalGroup.map (⟨Set.inclusion hLU, continuous_inclusion hLU⟩ :
      C(L.space, U)) x g = 1) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ U ∧
      D ∩ L.space = r '' stdSimplexBoundary 2 ∧
      ∃ hboundary : r '' stdSimplexBoundary 2 ⊆ L.space,
        ¬ (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
          C(r '' stdSimplexBoundary 2, L.space)).Nullhomotopic := by
  obtain ⟨K, hKfin, hK, hKc, hLK, hKU, hnull⟩ :=
    exists_connected_neighborhood_fundamentalGroup_map_eq_one hdim
      (isPolyhedron_space L).isCompact hLc hU hLU x g hmap
  let _ : Finite K.faces := hKfin.to_subtype
  have hLint : L.space ⊆ K.space \ (boundaryComplex 3 K).space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK]
    exact fun y hy => ⟨interior_subset (hLK hy), fun hz => hz.2 (hLK hy)⟩
  obtain ⟨_, _, _, D, r, hr, hDK, hmeet, hboundary, hnon⟩ :=
    IsCombinatorialManifoldWithBoundary.exists_essential_disk_of_loop_theorem
      h252 hK hL hdim hLint hKc.isPreconnected hLc x g hg (hnull _)
      (mem_nhdsSetWithin.mpr ⟨U, hU, hLU, inter_subset_left⟩)
  exact ⟨D, r, hr, hDK.trans (sdiff_subset.trans hKU), hmeet, hboundary, hnon⟩

open Classical in
theorem IsCombinatorialManifold.exists_essential_disk_in_neighborhood_of_loop_theorem
    (h252 : OrientableLoopTheorem) (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hdim : Module.finrank ℝ E = 3)
    (hLc : IsConnected L.space) (hnot : ¬ IsPLSphere 2 L.space)
    {U : Set E} (hU : IsOpen U) (hLU : L.space ⊆ U) [SimplyConnectedSpace U] :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ U ∧
      D ∩ L.space = r '' stdSimplexBoundary 2 ∧
      ∃ hboundary : r '' stdSimplexBoundary 2 ⊆ L.space,
        ¬ (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
          C(r '' stdSimplexBoundary 2, L.space)).Nullhomotopic := by
  obtain ⟨x, hx⟩ := hLc.nonempty
  let s : L.space := ⟨x, hx⟩
  obtain ⟨g, hg, K, hKfin, hK, hKc, hKU, hLK, hmap⟩ :=
    hL.exists_connected_neighborhood_nontrivial_fundamentalGroup_kernel
      hdim L hLc hnot hU hLU s
  let _ : Finite K.faces := hKfin.to_subtype
  obtain ⟨_, _, _, D, r, hr, hDK, hmeet, hboundary, hnon⟩ :=
    IsCombinatorialManifoldWithBoundary.exists_essential_disk_of_loop_theorem
      h252 hK hL hdim hLK hKc.isPreconnected hLc s g hg (hmap _)
      (mem_nhdsSetWithin.mpr ⟨U, hU, hLU, inter_subset_left⟩)
  exact ⟨D, r, hr, hDK.trans (sdiff_subset.trans hKU), hmeet, hboundary, hnon⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
open Classical in
theorem IsSphericalShell.exists_essential_disk_annulus_of_loop_theorem
    (h252 : OrientableLoopTheorem) {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : IsSphericalShell X B₀ B₁)
    (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hconn : IsConnected S.space)
    (hnot : ¬ IsPLSphere 2 S.space) (hsep : Separates S.space B₀ B₁) :
    ∃ (D W : Set (EuclideanSpace ℝ (Fin 3)))
      (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3))
      (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
      (_ : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
      (hmeet : D ∩ S.space = r '' stdSimplexBoundary 2),
      D ⊆ interior X ∧ (D \ S.space).Nonempty ∧
      ¬ (⟨Set.inclusion (hmeet.symm.subset.trans inter_subset_right),
        continuous_inclusion _⟩ : C(r '' stdSimplexBoundary 2, S.space)).Nullhomotopic ∧
      IsPLSphere 1 (r '' stdSimplexBoundary 2) ∧
      IsPolyhedron W ∧ W ⊆ S.space ∧ W ⊆ interior X ∧
      W ∈ 𝓝ˢ[S.space] (r '' stdSimplexBoundary 2) ∧
      IsPLHomeomorphOn ρ ((r '' stdSimplexBoundary 2) ×ˢ Icc (-1 : ℝ) 1) W ∧
      (∀ x ∈ r '' stdSimplexBoundary 2, ρ (x, 0) = x) ∧
      ∀ (N D₀ D₁ : Set (EuclideanSpace ℝ (Fin 3)))
        (r₀ r₁ : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
        IsPLBall 3 N → S.space ∩ N = W → N ⊆ interior X →
        IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀ →
        IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁ → Disjoint D₀ D₁ →
        frontier N = W ∪ D₀ ∪ D₁ →
        W ∩ D₀ = r₀ '' stdSimplexBoundary 2 → W ∩ D₁ = r₁ '' stdSimplexBoundary 2 →
        r₀ '' stdSimplexBoundary 2 = ρ '' ((r '' stdSimplexBoundary 2) ×ˢ {(-1 : ℝ)}) →
        r₁ '' stdSimplexBoundary 2 = ρ '' ((r '' stdSimplexBoundary 2) ×ˢ {(1 : ℝ)}) →
        ∃ (P : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hPfin : P.faces.Finite),
          letI := hPfin.to_subtype
          let C := closure (S.space \ W) ∪ D₀ ∪ D₁
          IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ IsOrientable 2 P ∧
          IsTwoSided P.space ∧ P.space ⊆ C ∧ P.space ⊆ interior X ∧
          Separates P.space B₀ B₁ ∧ Homology.bettiOne P.space < Homology.bettiOne S.space ∧
          ∀ x ∈ P.space, connectedComponentIn C x = P.space := by
  let _ : SimplyConnectedSpace (interior X) := hX.simplyConnectedSpace_interior
  have hSX := hX.subset_interior_of_separates hconn.isPreconnected hsep
  obtain ⟨D, r, hr, hDX, hmeet, hJS, hnon⟩ :=
    IsCombinatorialManifold.exists_essential_disk_in_neighborhood_of_loop_theorem
      h252 S hS (by simp) hconn hnot isOpen_interior hSX
  have hJ := hr.isPLSphere_image_stdSimplexBoundary
  obtain ⟨W, ρ, hW, hWS, hWX, hWnhds, hρ, hzero⟩ :=
    hS.exists_bicollar_of_isPLSphere_one S
      (hS.isOrientable_of_finrank_eq_three S (by simp) hconn) hJ hJS
      (mem_nhdsSetWithin.mpr ⟨interior X, isOpen_interior, hJS.trans hSX, inter_subset_left⟩)
  have hremain : (D \ S.space).Nonempty := by
    have hp : r (stdCenter 1) ∈ D \ r '' stdSimplexBoundary 2 := by
      rw [← hr.image_openSimplex_stdVertices]
      exact mem_image_of_mem r (stdCenter_mem_openSimplex 1)
    exact ⟨r (stdCenter 1), hp.1, fun h => hp.2 (hmeet.subset ⟨hp.1, h⟩)⟩
  refine ⟨D, W, r, ρ, hr, hmeet, hDX, hremain, hnon, hJ,
    hW, hWS, hWX, hWnhds, hρ, hzero, ?_⟩
  intro N D₀ D₁ r₀ r₁ hN hwall hNX hr₀ hr₁ hdis hfront hmeet₀ hmeet₁ hbd₀ hbd₁
  exact hX.exists_separating_component_bettiOne_lt_of_spanning_disk S hS hconn hsep
    hr hmeet hnon hρ hzero hN hwall hNX hr₀ hr₁ hdis hfront hmeet₀ hmeet₁ hbd₀ hbd₁

end DifferentialGeometry.Topology.PiecewiseLinear
