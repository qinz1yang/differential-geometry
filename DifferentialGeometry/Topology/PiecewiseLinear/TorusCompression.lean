/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.SeparatorLocation
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleSolidTorus
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalCompression
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.PrismFrontier

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsCylindricalDiagram.frontier_image_right_strip
    (D : Geometry.SimplicialComplex ℝ E) [Finite D.faces] (hD : IsPLBall 2 D.space)
    {f : E × ℝ → F} {S : Set F} (hf : IsCylindricalDiagram f D.space S)
    (hdim : Module.finrank ℝ F = 3) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    frontier (f '' (D.space ×ˢ Icc a 1)) =
      f '' ((boundaryComplex 2 D).space ×ˢ Icc a 1) ∪
        f '' (D.space ×ˢ {0}) ∪ f '' (D.space ×ˢ {a}) := by
  have hstrip := hf.isPLHomeomorphOn_strip hD.isPolyhedron ha.1.le le_rfl (Or.inl ha.1)
  rw [hstrip.frontier_prism_image D hD ha.2 hdim, image_union,
    show D.space ×ˢ {a, (1 : ℝ)} = D.space ×ˢ {a} ∪ D.space ×ˢ {1} by
      rw [← prod_union, singleton_union], image_union, hf.image_top_eq_bottom]
  ext x
  simp only [mem_union]
  tauto

open Classical in
theorem IsCylindricalDiagram.separates_side_and_capped_side
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    (hdim : Module.finrank ℝ F = 3) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {H K : Set F} (hH : H ⊆ interior (f '' (D.space ×ˢ Icc a 1)))
    (hK : K ⊆ M.spaceᶜ) :
    Separates (f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1)) H K ∧
      Separates (f '' ((boundaryComplex 2 D).space ×ˢ Icc a 1) ∪
        f '' (D.space ×ˢ {0}) ∪ f '' (D.space ×ˢ {a})) H K := by
  have hsub : f '' (D.space ×ˢ Icc a 1) ⊆ M.space := by
    rw [← hf.image_eq]
    exact image_mono (fun _ hx => ⟨hx.1, ha.1.le.trans hx.2.1, hx.2.2⟩)
  have hMclosed := (isPolyhedron_space M).isClosed
  have hball : IsPLBall 3 (f '' (D.space ×ˢ Icc a 1)) :=
    (isPLBall_three_prod hD (isPLBall_Icc ha.2)).of_isPLHomeomorphOn
      (hf.isPLHomeomorphOn_strip hD.isPolyhedron ha.1.le le_rfl (Or.inl ha.1))
  constructor
  · rw [← hf.frontier_eq_image_side D M hD hM hdim]
    apply separates_frontier (hH.trans (interior_mono hsub))
    rwa [hMclosed.isOpen_compl.interior_eq]
  · rw [← hf.frontier_image_right_strip D hD hdim ha]
    apply separates_frontier hH
    rw [hball.isPolyhedron.isClosed.isOpen_compl.interior_eq]
    exact hK.trans (compl_subset_compl.mpr hsub)

open Classical in
theorem IsCylindricalDiagram.exists_separating_ball_pair
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    (hdim : Module.finrank ℝ F = 3) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ H K : Set F, IsPLBall 3 H ∧ IsPLBall 3 K ∧
      (interior H).Nonempty ∧ (interior K).Nonempty ∧
      H ⊆ interior (f '' (D.space ×ˢ Icc a 1)) ∧ K ⊆ M.spaceᶜ ∧ Disjoint H K ∧
      Separates (f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1)) H K ∧
      Separates (f '' ((boundaryComplex 2 D).space ×ˢ Icc a 1) ∪
        f '' (D.space ×ˢ {0}) ∪ f '' (D.space ×ˢ {a})) H K := by
  let _ : Nontrivial F := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ F)
  have hball : IsPLBall 3 (f '' (D.space ×ˢ Icc a 1)) :=
    (isPLBall_three_prod hD (isPLBall_Icc ha.2)).of_isPLHomeomorphOn
      (hf.isPLHomeomorphOn_strip hD.isPolyhedron ha.1.le le_rfl (Or.inl ha.1))
  obtain ⟨B, hBfin, hBsp⟩ := hball.isPolyhedron.exists_simplicialComplex
  let _ : Finite B.faces := hBfin.to_subtype
  have hB : IsPLBall 3 B.space := hBsp.symm ▸ hball
  have hBman := hB.isCombinatorialManifoldWithBoundary
  obtain ⟨p, hp⟩ := hB
  obtain ⟨q, hq, hqbd⟩ := hp.isConnected_sdiff_image_stdSimplexBoundary.nonempty
  have hqint : q ∈ interior B.space := by
    by_contra hnot
    apply hqbd
    rw [← simplexBoundary_stdVertices_space,
      ← boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex B hp,
      ← frontier_space_eq_boundaryComplex_space_of_finrank hdim B hBman]
    exact ⟨subset_closure hq, hnot⟩
  obtain ⟨z, hz⟩ := nonempty_compl.mpr (isPolyhedron_space M).isCompact.ne_univ
  obtain ⟨T₀, hT₀, hcard₀, -, hsub₀, hnhds₀⟩ := exists_affineIndependent_openSimplex_subset
    (n := 2) hdim q (isOpen_interior.mem_nhds (hBsp ▸ hqint))
  obtain ⟨T₁, hT₁, hcard₁, -, hsub₁, hnhds₁⟩ := exists_affineIndependent_openSimplex_subset
    (n := 2) hdim z ((isPolyhedron_space M).isClosed.isOpen_compl.mem_nhds hz)
  have hBsub : f '' (D.space ×ˢ Icc a 1) ⊆ M.space := by
    rw [← hf.image_eq]
    exact image_mono (fun _ hx => ⟨hx.1, ha.1.le.trans hx.2.1, hx.2.2⟩)
  have hdis : Disjoint (convexHull ℝ (T₀ : Set F)) (convexHull ℝ (T₁ : Set F)) :=
    disjoint_compl_right.mono (hsub₀.trans (interior_subset.trans hBsub)) hsub₁
  exact ⟨_, _, isPLBall_convexHull_of_affineIndependent T₀ hT₀ hcard₀,
    isPLBall_convexHull_of_affineIndependent T₁ hT₁ hcard₁,
    ⟨q, mem_interior_iff_mem_nhds.mpr hnhds₀⟩,
    ⟨z, mem_interior_iff_mem_nhds.mpr hnhds₁⟩, hsub₀, hsub₁, hdis,
    hf.separates_side_and_capped_side D M hD hM hdim ha hsub₀ hsub₁⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_embedded_torus_compression_separating_points :
    ∃ (f : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3))
      (K R P : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (hKfin : K.faces.Finite) (hRfin : R.faces.Finite) (hPfin : P.faces.Finite),
      letI := hKfin.to_subtype
      letI := hRfin.to_subtype
      letI := hPfin.to_subtype
      let J := stdSimplexBoundary 2
      let C := f '' (J ×ˢ {(1 / 4 : ℝ)})
      let W := f '' (J ×ˢ Icc (0 : ℝ) (1 / 2))
      let D₀ := f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(0 : ℝ)})
      let D₁ := f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(1 / 2 : ℝ)})
      let D := f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(1 / 4 : ℝ)})
      IsCombinatorialManifold 2 K ∧ IsConnected K.space ∧
      Nonempty (K.space ≃ₜ (loopCircle × loopCircle)) ∧
      K.space = f '' (J ×ˢ Icc (0 : ℝ) 1) ∧
      IsCombinatorialManifoldWithBoundary 2 R ∧ IsConnected R.space ∧
      R.space = closure (K.space \ W) ∧ W ∪ R.space = K.space ∧
      W ∩ R.space = f '' (J ×ˢ {(0 : ℝ), 1 / 2}) ∧
      (boundaryComplex 2 R).space = f '' (J ×ˢ {(0 : ℝ), 1 / 2}) ∧
      IsPLHomeomorphOn f (J ×ˢ Icc (0 : ℝ) (1 / 2)) W ∧
      IsPLSphere 1 C ∧ (∀ x ∈ C, W ∈ 𝓝[K.space] x) ∧
      (∃ hCK : C ⊆ K.space,
        ¬ (⟨Set.inclusion hCK, continuous_inclusion hCK⟩ : C(C, K.space)).Nullhomotopic) ∧
      IsConnected (K.space \ C) ∧
      IsPLHomeomorphOn (fun x => f (x, 1 / 4)) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      K.space ∩ D = C ∧
      IsPLHomeomorphOn (fun x => f (x, 0)) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀ ∧
      IsPLHomeomorphOn (fun x => f (x, 1 / 2)) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁ ∧
      Disjoint D₀ D₁ ∧
      K.space ∩ D₀ = (fun x => f (x, 0)) '' stdSimplexBoundary 2 ∧
      K.space ∩ D₁ = (fun x => f (x, 1 / 2)) '' stdSimplexBoundary 2 ∧
      R.space ∩ D₀ = (fun x => f (x, 0)) '' stdSimplexBoundary 2 ∧
      R.space ∩ D₁ = (fun x => f (x, 1 / 2)) '' stdSimplexBoundary 2 ∧
      (fun x => f (x, 0)) '' stdSimplexBoundary 2 = f '' (J ×ˢ {(0 : ℝ)}) ∧
      (fun x => f (x, 1 / 2)) '' stdSimplexBoundary 2 = f '' (J ×ˢ {(1 / 2 : ℝ)}) ∧
      IsPLSphere 2 P.space ∧ P.space = R.space ∪ D₀ ∪ D₁ ∧
      Homology.bettiOne K.space = 2 ∧ Homology.bettiOne P.space = 0 ∧
      Homology.bettiOne P.space < Homology.bettiOne K.space ∧
      ∃ (N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
        (q z : EuclideanSpace ℝ (Fin 3)),
        N.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 N ∧
        IsTopologicalSolidTorus N.space ∧
        IsCylindricalDiagram f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) N.space ∧
        (∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), f (x, 0) = f (x, 1)) ∧
        K.space = frontier N.space ∧
        IsPLBall 3 (f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (1 / 2 : ℝ) 1)) ∧
        P.space = frontier (f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (1 / 2 : ℝ) 1)) ∧
        q ∈ interior (f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (1 / 2 : ℝ) 1)) ∧
        z ∉ N.space ∧ q ≠ z ∧ Separates K.space {q} {z} ∧ Separates P.space {q} {z} := by
  let _ : DecidableEq (Fin 3 → ℝ) := Classical.decEq _
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  let J := stdSimplexBoundary 2
  have hJ : IsPLSphere 1 J := by
    rw [show J = stdSimplexBoundary 2 from rfl, ← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have he : IsPLHomeomorphOn e J (e '' J) := by
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hJ.isPolyhedron
      ((isPiecewiseAffineOn_of_affine e.toLinearMap.toAffineMap isOpen_univ).mono_of_isPolyhedron
        hJ.isPolyhedron (subset_univ _))
    exact e.injective.injOn.bijOn_image
  obtain ⟨N, f, hNfin, hN, -, hsolid, hf, hends⟩ :=
    (hJ.of_isPLHomeomorphOn he).exists_solid_torus_neighborhood (by simp)
  let _ : Finite N.faces := hNfin.to_subtype
  obtain ⟨D, hDfin, hDsp⟩ := (isPLBall_stdSimplex 2).isPolyhedron.exists_simplicialComplex
  let _ : Finite D.faces := hDfin.to_subtype
  have hp : IsPLHomeomorphOn id (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D.space := by
    rw [hDsp]
    exact (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
  have hD : IsPLBall 2 D.space := ⟨id, hp⟩
  have hDJ : (boundaryComplex 2 D).space = J := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex D hp,
      simplexBoundary_stdVertices_space, image_id]
  have hfD : IsCylindricalDiagram f D.space N.space := hDsp.symm ▸ hf
  have hcompression := hfD.exists_capped_surface D hp
    (by simp) (a := 1 / 2) (by norm_num)
  simp only [hDsp, hDJ, id_eq] at hcompression
  obtain ⟨K, R, P, hKfin, hRfin, hPfin, hK, hKc, hKsp, hR, hRc, hRsp,
    hcover, htrace, hRbd, hr₀, hr₁, hdis, hKmeet₀, hKmeet₁, hmeet₀, hmeet₁, hbd₀, hbd₁,
    hP, hPsp, hβK, hβP, hlt⟩ := hcompression
  let _ : Finite K.faces := hKfin.to_subtype
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite P.faces := hPfin.to_subtype
  have hside : IsCylindricalDiagram f J (f '' (J ×ˢ Icc (0 : ℝ) 1)) := by
    have h := hfD.boundary D hD.isCombinatorialManifoldWithBoundary
    change IsCylindricalDiagram f (boundaryComplex 2 D).space
      (f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1)) at h
    rwa [hDJ] at h
  have hJsub : J ⊆ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) := fun _ hx => hx.1
  have hendJ : ∀ x ∈ J, f (x, 0) = f (x, 1) := fun x hx => hends x (hJsub hx)
  obtain ⟨u, -⟩ := hside.exists_homeomorph_prod_circle_of_eq_ends
    hJ.isPolyhedron.isCompact hendJ
  obtain ⟨v⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ
  have htorus : Nonempty (K.space ≃ₜ (loopCircle × loopCircle)) :=
    ⟨(Homeomorph.setCongr hKsp).trans
      (u.trans (Homeomorph.prodCongr v.symm (Homeomorph.refl _)))⟩
  have hRcl : R.space = closure (K.space \ f '' (J ×ˢ Icc (0 : ℝ) (1 / 2))) := by
    rw [hKsp, hside.closure_sdiff_image_strip hJ.isPolyhedron.isCompact
      (a := 1 / 2) (by norm_num), hRsp]
  have hW := hside.isPLHomeomorphOn_strip hJ.isPolyhedron
    (a := 0) (b := 1 / 2) (by norm_num) (by norm_num) (Or.inr (by norm_num))
  have hcore := hside.isPLHomeomorphOn_slice hJ.isPolyhedron
    (t := 1 / 4) (by norm_num)
  let C := f '' (J ×ˢ {(1 / 4 : ℝ)})
  have hCK : C ⊆ K.space := by
    rw [hKsp]
    exact image_mono (fun _ hz => ⟨hz.1, hz.2.symm ▸ by norm_num⟩)
  have hnon : ¬ (⟨Set.inclusion hCK, continuous_inclusion hCK⟩ : C(C, K.space)).Nullhomotopic := by
    intro hn
    let w : C(K.space, f '' (J ×ˢ Icc (0 : ℝ) 1)) := Homeomorph.setCongr hKsp
    have hn' := (hn.comp_left (hcore.homeomorph : C(J, C))).comp_right w
    apply hside.not_nullhomotopic_slice hJ hendJ (t := 1 / 4) (by norm_num)
    convert hn' using 1
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    rfl
  have hCc : IsConnected (K.space \ C) := by
    rw [hKsp]
    exact hside.isConnected_sdiff_slice hJ.isConnected (by norm_num)
  have hDmid := hf.isPLHomeomorphOn_slice (isPLBall_stdSimplex 2).isPolyhedron
    (t := 1 / 4) (by norm_num)
  have hDmeet : K.space ∩ f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(1 / 4 : ℝ)}) = C := by
    rw [hKsp]
    exact hf.image_subcylinder_inter_slice hJsub hside.image_top_eq_bottom (by norm_num)
  have hWnhds : ∀ x ∈ C, f '' (J ×ˢ Icc (0 : ℝ) (1 / 2)) ∈ 𝓝[K.space] x := by
    rintro x ⟨z, hz, rfl⟩
    have hzt : z.2 = 1 / 4 := hz.2
    rw [hKsp]
    exact hside.image_strip_mem_nhdsWithin hJ.isPolyhedron.isCompact
      (a := 0) (b := 1 / 2) (t := z.2)
      (by norm_num) (by norm_num) (by rw [hzt]; norm_num) (by rw [hzt]; norm_num) hz.1
  have hKfront : K.space = frontier N.space := by
    rw [hKsp]
    have h := hfD.frontier_eq_image_side D N hD hN (by simp)
    simpa only [hDJ] using h.symm
  have hPfront : P.space =
      frontier (f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (1 / 2 : ℝ) 1)) := by
    rw [hPsp, hRsp]
    have h := hfD.frontier_image_right_strip D hD (by simp) (a := 1 / 2) (by norm_num)
    simpa only [hDsp, hDJ] using h.symm
  have hball : IsPLBall 3 (f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (1 / 2 : ℝ) 1)) :=
    (isPLBall_three_prod (isPLBall_stdSimplex 2)
      (isPLBall_Icc (by norm_num : (1 / 2 : ℝ) < 1))).of_isPLHomeomorphOn
      (hf.isPLHomeomorphOn_strip (isPLBall_stdSimplex 2).isPolyhedron
        (by norm_num) le_rfl (Or.inl (by norm_num)))
  obtain ⟨q, hq⟩ := hball.interior_nonempty
  obtain ⟨z, hz⟩ := nonempty_compl.mpr (isPolyhedron_space N).isCompact.ne_univ
  have hBsub : f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (1 / 2 : ℝ) 1) ⊆ N.space := by
    rw [← hf.image_eq]
    exact image_mono (fun _ hx => ⟨hx.1, le_trans (by norm_num) hx.2.1, hx.2.2⟩)
  have hqz : q ≠ z := fun heq => hz (heq ▸ hBsub (interior_subset hq))
  have hqin : ({q} : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      interior (f '' (D.space ×ˢ Icc (1 / 2 : ℝ) 1)) := by
    rw [hDsp]
    exact singleton_subset_iff.mpr hq
  have hsep := hfD.separates_side_and_capped_side D N hD hN (by simp)
    (a := 1 / 2) (by norm_num) hqin (singleton_subset_iff.mpr hz)
  simp only [hDsp, hDJ] at hsep
  have hsepK : Separates K.space {q} {z} := hKsp.symm ▸ hsep.1
  have hsepP : Separates P.space {q} {z} := by
    rw [hPsp, hRsp]
    exact hsep.2
  refine ⟨f, K, R, P, hKfin, hRfin, hPfin, hK, hKc, htorus, hKsp, hR, hRc, hRcl,
    hcover, htrace, ?_, hW, hJ.of_isPLHomeomorphOn hcore, hWnhds, ⟨hCK, hnon⟩, hCc,
    hDmid, hDmeet, hr₀, hr₁, hdis, hKmeet₀, hKmeet₁, hmeet₀, hmeet₁,
    hbd₀, hbd₁, hP, hPsp, hβK, hβP, hlt, ?_⟩
  · exact (congrArg (fun d : DecidableEq (EuclideanSpace ℝ (Fin 3)) =>
      (@boundaryComplex _ _ _ d 2 R).space) (Subsingleton.elim _ _)).trans hRbd
  · exact ⟨N, q, z, hNfin, hN, hsolid, hf, hends, hKfront, hball, hPfront,
      hq, hz, hqz, hsepK, hsepP⟩

open Classical in
theorem exists_embedded_torus_compression :
    ∃ (f : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3))
      (K R P : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (hKfin : K.faces.Finite) (hRfin : R.faces.Finite) (hPfin : P.faces.Finite),
      letI := hKfin.to_subtype
      letI := hRfin.to_subtype
      letI := hPfin.to_subtype
      let J := stdSimplexBoundary 2
      let C := f '' (J ×ˢ {(1 / 4 : ℝ)})
      let W := f '' (J ×ˢ Icc (0 : ℝ) (1 / 2))
      let D₀ := f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(0 : ℝ)})
      let D₁ := f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(1 / 2 : ℝ)})
      let D := f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(1 / 4 : ℝ)})
      IsCombinatorialManifold 2 K ∧ IsConnected K.space ∧
      Nonempty (K.space ≃ₜ (loopCircle × loopCircle)) ∧
      K.space = f '' (J ×ˢ Icc (0 : ℝ) 1) ∧
      IsCombinatorialManifoldWithBoundary 2 R ∧ IsConnected R.space ∧
      R.space = closure (K.space \ W) ∧ W ∪ R.space = K.space ∧
      W ∩ R.space = f '' (J ×ˢ {(0 : ℝ), 1 / 2}) ∧
      (boundaryComplex 2 R).space = f '' (J ×ˢ {(0 : ℝ), 1 / 2}) ∧
      IsPLHomeomorphOn f (J ×ˢ Icc (0 : ℝ) (1 / 2)) W ∧
      IsPLSphere 1 C ∧ (∀ x ∈ C, W ∈ 𝓝[K.space] x) ∧
      (∃ hCK : C ⊆ K.space,
        ¬ (⟨Set.inclusion hCK, continuous_inclusion hCK⟩ : C(C, K.space)).Nullhomotopic) ∧
      IsConnected (K.space \ C) ∧
      IsPLHomeomorphOn (fun x => f (x, 1 / 4)) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      K.space ∩ D = C ∧
      IsPLHomeomorphOn (fun x => f (x, 0)) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀ ∧
      IsPLHomeomorphOn (fun x => f (x, 1 / 2)) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁ ∧
      Disjoint D₀ D₁ ∧
      K.space ∩ D₀ = (fun x => f (x, 0)) '' stdSimplexBoundary 2 ∧
      K.space ∩ D₁ = (fun x => f (x, 1 / 2)) '' stdSimplexBoundary 2 ∧
      R.space ∩ D₀ = (fun x => f (x, 0)) '' stdSimplexBoundary 2 ∧
      R.space ∩ D₁ = (fun x => f (x, 1 / 2)) '' stdSimplexBoundary 2 ∧
      (fun x => f (x, 0)) '' stdSimplexBoundary 2 = f '' (J ×ˢ {(0 : ℝ)}) ∧
      (fun x => f (x, 1 / 2)) '' stdSimplexBoundary 2 = f '' (J ×ˢ {(1 / 2 : ℝ)}) ∧
      IsPLSphere 2 P.space ∧ P.space = R.space ∪ D₀ ∪ D₁ ∧
      Homology.bettiOne K.space = 2 ∧ Homology.bettiOne P.space = 0 ∧
      Homology.bettiOne P.space < Homology.bettiOne K.space := by
  obtain ⟨f, K, R, P, hKfin, hRfin, hPfin, hK, hKc, htorus, hKsp, hR, hRc, hRcl,
    hcover, htrace, hRbd, hW, hC, hWnhds, hn, hCc, hDmid, hDmeet, hr₀, hr₁, hdis,
    hKmeet₀, hKmeet₁, hmeet₀, hmeet₁, hbd₀, hbd₁, hP, hPsp, hβK, hβP, hlt, -⟩ :=
      exists_embedded_torus_compression_separating_points
  exact ⟨f, K, R, P, hKfin, hRfin, hPfin, hK, hKc, htorus, hKsp, hR, hRc, hRcl,
    hcover, htrace, hRbd, hW, hC, hWnhds, hn, hCc, hDmid, hDmeet, hr₀, hr₁, hdis,
    hKmeet₀, hKmeet₁, hmeet₀, hmeet₁, hbd₀, hbd₁, hP, hPsp, hβK, hβP, hlt⟩

open Classical in
theorem exists_embedded_torus_compression_separating_balls :
    ∃ (f : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3))
      (K R P : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (hKfin : K.faces.Finite) (hRfin : R.faces.Finite) (hPfin : P.faces.Finite),
      letI := hKfin.to_subtype
      letI := hRfin.to_subtype
      letI := hPfin.to_subtype
      let J := stdSimplexBoundary 2
      let C := f '' (J ×ˢ {(1 / 4 : ℝ)})
      let W := f '' (J ×ˢ Icc (0 : ℝ) (1 / 2))
      let D₀ := f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(0 : ℝ)})
      let D₁ := f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(1 / 2 : ℝ)})
      let D := f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(1 / 4 : ℝ)})
      IsCombinatorialManifold 2 K ∧ IsConnected K.space ∧
      Nonempty (K.space ≃ₜ (loopCircle × loopCircle)) ∧
      K.space = f '' (J ×ˢ Icc (0 : ℝ) 1) ∧
      IsCombinatorialManifoldWithBoundary 2 R ∧ IsConnected R.space ∧
      R.space = closure (K.space \ W) ∧ W ∪ R.space = K.space ∧
      W ∩ R.space = f '' (J ×ˢ {(0 : ℝ), 1 / 2}) ∧
      (boundaryComplex 2 R).space = f '' (J ×ˢ {(0 : ℝ), 1 / 2}) ∧
      IsPLHomeomorphOn f (J ×ˢ Icc (0 : ℝ) (1 / 2)) W ∧
      IsPLSphere 1 C ∧ (∀ x ∈ C, W ∈ 𝓝[K.space] x) ∧
      (∃ hCK : C ⊆ K.space,
        ¬ (⟨Set.inclusion hCK, continuous_inclusion hCK⟩ : C(C, K.space)).Nullhomotopic) ∧
      IsConnected (K.space \ C) ∧
      IsPLHomeomorphOn (fun x => f (x, 1 / 4)) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      K.space ∩ D = C ∧
      IsPLHomeomorphOn (fun x => f (x, 0)) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀ ∧
      IsPLHomeomorphOn (fun x => f (x, 1 / 2)) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁ ∧
      Disjoint D₀ D₁ ∧
      K.space ∩ D₀ = (fun x => f (x, 0)) '' stdSimplexBoundary 2 ∧
      K.space ∩ D₁ = (fun x => f (x, 1 / 2)) '' stdSimplexBoundary 2 ∧
      R.space ∩ D₀ = (fun x => f (x, 0)) '' stdSimplexBoundary 2 ∧
      R.space ∩ D₁ = (fun x => f (x, 1 / 2)) '' stdSimplexBoundary 2 ∧
      (fun x => f (x, 0)) '' stdSimplexBoundary 2 = f '' (J ×ˢ {(0 : ℝ)}) ∧
      (fun x => f (x, 1 / 2)) '' stdSimplexBoundary 2 = f '' (J ×ˢ {(1 / 2 : ℝ)}) ∧
      IsPLSphere 2 P.space ∧ P.space = R.space ∪ D₀ ∪ D₁ ∧
      Homology.bettiOne K.space = 2 ∧ Homology.bettiOne P.space = 0 ∧
      Homology.bettiOne P.space < Homology.bettiOne K.space ∧
      ∃ (N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
        (H₀ H₁ : Set (EuclideanSpace ℝ (Fin 3))),
        N.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 N ∧
        IsTopologicalSolidTorus N.space ∧
        IsCylindricalDiagram f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) N.space ∧
        (∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), f (x, 0) = f (x, 1)) ∧
        K.space = frontier N.space ∧
        IsPLBall 3 (f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (1 / 2 : ℝ) 1)) ∧
        P.space = frontier (f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (1 / 2 : ℝ) 1)) ∧
        IsPLBall 3 H₀ ∧ IsPLBall 3 H₁ ∧
        (interior H₀).Nonempty ∧ (interior H₁).Nonempty ∧
        H₀ ⊆ interior (f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (1 / 2 : ℝ) 1)) ∧
        H₁ ⊆ N.spaceᶜ ∧ Disjoint H₀ H₁ ∧
        Separates K.space H₀ H₁ ∧ Separates P.space H₀ H₁ := by
  let _ : DecidableEq (Fin 3 → ℝ) := Classical.decEq _
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨f, K, R, P, hKfin, hRfin, hPfin, hK, hKc, htorus, hKsp, hR, hRc, hRcl,
    hcover, htrace, hRbd, hW, hC, hWnhds, hn, hCc, hDmid, hDmeet, hr₀, hr₁, hdis,
    hKmeet₀, hKmeet₁, hmeet₀, hmeet₁, hbd₀, hbd₁, hP, hPsp, hβK, hβP, hlt, hregion⟩ :=
      exists_embedded_torus_compression_separating_points
  obtain ⟨N, q, z, hNfin, hN, hsolid, hf, hends, hKfront, hball, hPfront,
    -, -, -, -, -⟩ := hregion
  let _ : Finite N.faces := hNfin.to_subtype
  obtain ⟨D, hDfin, hDsp⟩ := (isPLBall_stdSimplex 2).isPolyhedron.exists_simplicialComplex
  let _ : Finite D.faces := hDfin.to_subtype
  have hp : IsPLHomeomorphOn id (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D.space := by
    rw [hDsp]
    exact (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
  have hD : IsPLBall 2 D.space := ⟨id, hp⟩
  have hDJ : (boundaryComplex 2 D).space = stdSimplexBoundary 2 := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex D hp,
      simplexBoundary_stdVertices_space, image_id]
  have hfD : IsCylindricalDiagram f D.space N.space := hDsp.symm ▸ hf
  have htargets := hfD.exists_separating_ball_pair D N hD hN (by simp)
    (a := 1 / 2) (by norm_num)
  simp only [hDsp, hDJ] at htargets
  obtain ⟨H₀, H₁, h₀, h₁, h₀int, h₁int, h₀sub, h₁sub, htargetDis, hsepK, hsepP⟩ := htargets
  have hPside : P.space = f '' (stdSimplexBoundary 2 ×ˢ Icc (1 / 2 : ℝ) 1) ∪
      f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(0 : ℝ)}) ∪
      f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(1 / 2 : ℝ)}) := by
    rw [hPfront]
    have h := hfD.frontier_image_right_strip D hD (by simp) (a := 1 / 2) (by norm_num)
    simpa only [hDsp, hDJ] using h
  exact ⟨f, K, R, P, hKfin, hRfin, hPfin, hK, hKc, htorus, hKsp, hR, hRc, hRcl,
    hcover, htrace, hRbd, hW, hC, hWnhds, hn, hCc, hDmid, hDmeet, hr₀, hr₁, hdis,
    hKmeet₀, hKmeet₁, hmeet₀, hmeet₁, hbd₀, hbd₁, hP, hPsp, hβK, hβP, hlt,
    N, H₀, H₁, hNfin, hN, hsolid, hf, hends, hKfront, hball, hPfront,
    h₀, h₁, h₀int, h₁int, h₀sub, h₁sub, htargetDis, hKsp.symm ▸ hsepK, hPside.symm ▸ hsepP⟩

end DifferentialGeometry.Topology.PiecewiseLinear
