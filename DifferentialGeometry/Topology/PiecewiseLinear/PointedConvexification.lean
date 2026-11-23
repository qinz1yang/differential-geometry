/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Separation
public import DifferentialGeometry.Topology.PiecewiseLinear.FiberCoordinates
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeAmbientExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightChange
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHeightTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightIndex
public import DifferentialGeometry.Topology.PiecewiseLinear.Homogeneity
public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarSchoenflies

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_linearMap_lt_on_convexHull_sdiff_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : 2 ≤ T.card)
    {a : E} (ha : a ∈ T) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ ∀ x ∈ convexHull ℝ (T : Set E) \ {a}, ℓ a < ℓ x := by
  classical
  let F := T.erase a
  have haF : a ∉ convexHull ℝ (F : Set E) := by
    intro h
    exact Finset.notMem_erase a T (mem_of_mem_convexHull_of_affineIndependent hT
      (Finset.erase_subset a T) ha h)
  obtain ⟨ℓ, u, hau, hu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (F : Set E))
    (F.finite_toSet.isCompact_convexHull ℝ).isClosed haF
  have hFne : F.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [F]
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb⟩ := hFne
  have hℓ : ℓ.toLinearMap ≠ 0 := by
    intro h
    have hlt := hau.trans (hu b (subset_convexHull ℝ _ hb))
    change ℓ.toLinearMap a < ℓ.toLinearMap b at hlt
    simp only [h, LinearMap.zero_apply, lt_self_iff_false] at hlt
  refine ⟨ℓ.toLinearMap, hℓ, ?_⟩
  rintro x ⟨hx, hxa⟩
  rw [← Finset.insert_erase ha] at hx
  rcases exists_combo_of_mem_convexHull_insert (Finset.notMem_erase a T) hx with h | ⟨z, hz, s, hs,
      -, rfl⟩
  · exact (hxa h).elim
  · change ℓ a < ℓ (a + s • (z - a))
    rw [map_add, map_smul, map_sub, smul_eq_mul]
    have hpos := mul_pos hs (sub_pos.mpr (hau.trans (hu z hz)))
    linarith

theorem exists_isPLHomeomorphOn_convex_image_strict_separation
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsPLBall 2 D)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ interior D)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ (h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
      (C : Set (EuclideanSpace ℝ (Fin 2))) (ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ),
      IsPLHomeomorphOn h univ univ ∧ EqOn h id Uᶜ ∧ h '' D = C ∧ Convex ℝ C ∧
        ℓ ≠ 0 ∧ ∀ x ∈ C \ {h p}, ℓ (h p) < ℓ x := by
  classical
  obtain ⟨g, C, hC, hg, hgD, hgfront, hgfix⟩ :=
    exists_isPLHomeomorphOn_straighten_of_isPLBall_two hD hU hDU
  have hCU : C ⊆ U := by
    rintro y hy
    obtain ⟨x, hx, rfl⟩ := hgD.symm ▸ hy
    by_contra hxU
    have hgg : g (g x) = g x := hgfix hxU
    have heq : g x = x := g.injective hgg
    exact hxU (heq.symm ▸ hDU hx)
  by_cases hpD : p ∈ D
  · have hpfront : p ∈ frontier D := by
      rw [hD.isPolyhedron.isCompact.isClosed.frontier_eq]
      exact ⟨hpD, hp⟩
    have hgp : g p ∈ frontier C := hgfront ▸ mem_image_of_mem g hpfront
    obtain ⟨v, hv, rfl⟩ := hC
    let T : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image v
    have hTrange : (T : Set (EuclideanSpace ℝ (Fin 2))) = Set.range v := by simp [T]
    have hT : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 2)) :=
      AffineIndependent.mono (t := Set.range v) hv.range (by rw [hTrange])
    have hcard : T.card = 3 := by
      rw [Finset.card_image_of_injective _ hv.injective]
      simp
    have hspan : affineSpan ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
      have h := hT.affineSpan_eq_top_iff_card_eq_finrank_add_one
      rw [Subtype.range_coe] at h
      exact h.mpr (by simpa using hcard)
    have hboundary : (simplexBoundary T hT).space = frontier (convexHull ℝ (T : Set _)) := by
      rw [simplexBoundary_space T hT (by omega), frontier_convexHull_eq_biUnion_erase T hT hspan]
    obtain ⟨k, hk, hkC, hkp, hkfix⟩ := exists_isPLHomeomorphOn_simplex_boundary_mem_vertices T hT
      (by omega) hspan (by rwa [hboundary, hTrange]) hU (by rwa [hTrange])
    obtain ⟨ℓ, hℓ, hsep⟩ := exists_linearMap_lt_on_convexHull_sdiff_singleton T hT (by omega) hkp
    have himage : (g.trans k) '' D = convexHull ℝ (T : Set _) := by
      change (k ∘ g) '' D = _
      rw [image_comp, hgD, ← hTrange, hkC]
    refine ⟨g.trans k, convexHull ℝ (T : Set _), ℓ, hg.trans hk, ?_, himage,
      convex_convexHull ℝ _, hℓ, hsep⟩
    intro x hx
    change k (g x) = x
    rw [hgfix hx, id_eq, hkfix hx, id_eq]
  · have hgp : g p ∉ C := by
      rw [← hgD]
      exact fun ⟨x, hx, hxp⟩ => hpD (g.injective hxp ▸ hx)
    obtain ⟨ℓ, u, hpu, hu⟩ := geometric_hahn_banach_point_closed hC.convex hC.isCompact.isClosed hgp
    have hCne : C.Nonempty := by
      obtain ⟨v, -, rfl⟩ := hC
      exact ⟨v 0, subset_convexHull ℝ _ (mem_range_self 0)⟩
    have hℓ : ℓ.toLinearMap ≠ 0 := by
      intro h
      obtain ⟨y, hy⟩ := hCne
      have hlt := hpu.trans (hu y hy)
      change ℓ.toLinearMap (g p) < ℓ.toLinearMap y at hlt
      simp only [h, LinearMap.zero_apply, lt_self_iff_false] at hlt
    exact ⟨g, C, ℓ.toLinearMap, hg, hgfix, hgD, hC.convex, hℓ,
      fun x hx => hpu.trans (hu x hx.1)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLHomeomorphOn_convex_image_strict_separation_of_subset_fiber
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {D : Set E} (hD : IsPLBall 2 D) {r : ℝ} (hDr : D ⊆ {x | ℓ x = r})
    {p : E} (hpr : ℓ p = r) (hp : D ∉ 𝓝[{x | ℓ x = r}] p)
    {W : Set E} (hW : Convex ℝ W) (hWopen : IsOpen W) (hDW : D ⊆ W) :
    ∃ (h : E ≃ₜ E) (m : E →ₗ[ℝ] ℝ), IsPLHomeomorphOn h univ univ ∧ EqOn h id Wᶜ ∧
      (∀ x, ℓ (h x) = ℓ x) ∧ Convex ℝ (h '' D) ∧
      m ≠ 0 ∧ (∀ x ∈ h '' D \ {h p}, m (h p) < m x) ∧
      (∀ S : Set E, heightIndex (h '' S) ℓ = heightIndex S ℓ) := by
  classical
  obtain ⟨e, π, hleft, hfixed, -⟩ := exists_affine_coordinates_of_linear_fiber hdimE ℓ hℓ r
  obtain ⟨T, hT, hTcard, hDpT, hTr, hTspan⟩ :=
    exists_affineIndependent_openSimplex_superset_of_subset_fiber hdimE ℓ hℓ
      (hD.isPolyhedron.isCompact.insert p).isBounded (by
        rintro x (rfl | hx)
        · exact hpr
        · exact hDr hx)
  have hDT : D ⊆ Analysis.Convex.openSimplex T := fun x hx => hDpT (mem_insert_of_mem p hx)
  have hpT : p ∈ Analysis.Convex.openSimplex T := hDpT (mem_insert p D)
  let P : Set E := convexHull ℝ (T : Set E)
  let Q : Finset (EuclideanSpace ℝ (Fin 2)) := T.image π
  let C₀ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (Q : Set _)
  have hP : IsPolyhedron P := isPolyhedron_convexHull_of_affineIndependent T hT
  have hDP : D ⊆ P := hDT.trans (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull T)
  have hπinj : InjOn π P := by
    intro x hx y hy hxy
    exact ((hfixed x).mpr (hTr hx)).symm.trans ((congrArg e hxy).trans ((hfixed y).mpr (hTr hy)))
  have hQ : AffineIndependent ℝ ((↑) : Q → EuclideanSpace ℝ (Fin 2)) :=
    affineIndependent_image_of_injOn_convexHull π.toAffineMap hT hπinj
  have hQcard : Q.card = 3 := by
    rw [Finset.card_image_of_injOn (hπinj.mono (subset_convexHull ℝ _)), hTcard]
  have hQint : interior C₀ = Analysis.Convex.openSimplex Q := interior_convexHull_eq_openSimplex hQ (by
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using hQcard)
  have hC₀ : IsPolyhedron C₀ := isPolyhedron_convexHull_of_affineIndependent Q hQ
  have hπP : π '' P = C₀ := by
    change π.toAffineMap '' convexHull ℝ (T : Set E) = convexHull ℝ ((T.image π : Finset _) : Set _)
    rw [AffineMap.image_convexHull, Finset.coe_image]
    rfl
  have hπpl : IsPLHomeomorphOn π P C₀ :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
      ((isPiecewiseAffineOn_of_affine π.toAffineMap isOpen_univ).mono_of_isPolyhedron hP
          (subset_univ _))
      ⟨fun x hx => hπP ▸ mem_image_of_mem π hx, hπinj, fun y hy => hπP.symm ▸ hy⟩
  have hepl : IsPLHomeomorphOn e C₀ P := hπpl.symm.congr (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hπpl.bijOn.surjOn hy
    exact ((hfixed x).mpr (hTr hx)).trans (hπpl.bijOn.invOn_invFunOn.1 hx).symm)
  have hπopen : π '' Analysis.Convex.openSimplex T = Analysis.Convex.openSimplex Q := by
    have h := image_openSimplex_affineMap π.toAffineMap T (hπinj.mono (subset_convexHull ℝ _))
    simp only [LinearMap.coe_toAffineMap] at h
    convert h using 1
    congr 1
    ext y
    simp only [Q, Finset.mem_image]
  have hDπ : IsPLBall 2 (π '' D) :=
    hD.of_isPLHomeomorphOn (hπpl.restrict hD.isPolyhedron hDP)
  let U := interior C₀ ∩ e ⁻¹' W
  have hU : IsOpen U := isOpen_interior.inter
    (hWopen.preimage e.continuous_of_finiteDimensional)
  have hDU : π '' D ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hQint, ← hπopen]
      exact mem_image_of_mem π (hDT hx)
    · change e (π x) ∈ W
      rw [(hfixed x).mpr (hDr hx)]
      exact hDW hx
  have hπp : π p ∉ interior (π '' D) := by
    intro hπp
    apply hp
    have hcont : Filter.Tendsto π (𝓝[{x | ℓ x = r}] p) (𝓝 (π p)) :=
      π.continuous_of_finiteDimensional.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hcont (mem_interior_iff_mem_nhds.mp hπp), self_mem_nhdsWithin] with y hy hyr
    obtain ⟨x, hx, hxy⟩ := hy
    have heq := congrArg e hxy
    rw [(hfixed x).mpr (hDr hx), (hfixed y).mpr hyr] at heq
    exact heq ▸ hx
  obtain ⟨g, C, m, hg, hgfix, hgD, hC, hm, hsep⟩ :=
    exists_isPLHomeomorphOn_convex_image_strict_separation hDπ hπp hU hDU
  have hgfixC : EqOn g id C₀ᶜ := hgfix.mono
    (compl_subset_compl.mpr (inter_subset_left.trans interior_subset))
  have hgCbij : BijOn g C₀ C₀ := by
    simpa only [compl_compl] using ((bijOn_id C₀ᶜ).congr hgfixC.symm).compl g.bijective
  have hgC : IsPLHomeomorphOn g C₀ C₀ := by
    have h := hg.restrict hC₀ (subset_univ _)
    rwa [hgCbij.image_eq] at h
  let f : E → E := fun x => e (g (π x))
  have hf : IsPLHomeomorphOn f P P := hπpl.trans (hgC.trans hepl)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let L := simplexComplex T hT
  let B := simplexBoundary T hT
  have hLspace : L.space = P := simplexComplex_space T hT hTne
  let _ : Finite L.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hB : B.faces ⊆ L.faces := simplexBoundary_faces_subset_simplexComplex T hT
  have hBP : B.space ⊆ P := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := B.mem_space_iff.mp hx
    exact convexHull_mono (Finset.coe_subset.mpr hs.1) hxs
  have hfix : EqOn f id B.space := by
    intro x hx
    have hxP := hBP hx
    have hxU : π x ∉ U := by
      rintro ⟨hxint, -⟩
      rw [hQint, ← hπopen] at hxint
      obtain ⟨y, hy, hyx⟩ := hxint
      have heq := hπinj (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull T hy) hxP hyx
      have hxopen : x ∈ Analysis.Convex.openSimplex T := heq ▸ hy
      rw [openSimplex_eq_sdiff_simplexBoundary T hT] at hxopen
      exact hxopen.2 hx
    change e (g (π x)) = x
    rw [hgfix hxU, id_eq]
    exact (hfixed x).mpr (hTr hxP)
  have hfW : EqOn f id (L.space \ W) := by
    rintro x ⟨hx, hxW⟩
    have hxP : x ∈ P := hLspace ▸ hx
    have hxU : π x ∉ U := by
      rintro ⟨-, hyW⟩
      apply hxW
      change e (π x) ∈ W at hyW
      rwa [(hfixed x).mpr (hTr hxP)] at hyW
    change e (g (π x)) = x
    rw [hgfix hxU, id_eq]
    exact (hfixed x).mpr (hTr hxP)
  have hbase : ∀ x ∈ L.space, x ∉ B.space → L.space ∈ 𝓝[{y | ℓ y = r}] x := by
    intro x hx hxB
    have hxP : x ∈ P := hLspace ▸ hx
    have hxopen : x ∈ Analysis.Convex.openSimplex T := by
      rw [openSimplex_eq_sdiff_simplexBoundary T hT]
      exact ⟨hxP, hxB⟩
    have hgerm := (eventually_mem_convexHull_iff_sub_mem_vectorSpan hT hxopen).filter_mono
      (nhdsWithin_le_nhds (s := {y | ℓ y = r}))
    filter_upwards [hgerm, self_mem_nhdsWithin] with y hy hyl
    rw [hLspace]
    apply hy.mpr
    rw [hTspan, LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr (hyl.trans (hTr hxP).symm)
  have hfL : IsPLHomeomorphOn f L.space L.space := by rwa [hLspace]
  obtain ⟨h, hh, hhf, hhfix, hhℓ, hhInd⟩ :=
    exists_isPLHomeomorphOn_extension_preserving_height_of_eqOn_compl ℓ hℓ hB
      (hLspace.trans_le hTr) hbase hfL hfix hW hWopen hfW
  have himage : h '' D = e '' C := by
    rw [(hhf.mono (hDP.trans_eq hLspace.symm)).image_eq]
    change (e ∘ g ∘ π) '' D = e '' C
    rw [image_comp, image_comp, hgD]
  have hhp : h p = e (g (π p)) := hhf (hLspace.symm ▸ DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull T hpT)
  have hmπ : m.comp π ≠ 0 := by
    intro hzero
    apply hm
    ext y
    have h := congrArg (fun l : E →ₗ[ℝ] ℝ => l (e y)) hzero
    simpa only [LinearMap.comp_apply, hleft y, LinearMap.zero_apply] using h
  refine ⟨h, m.comp π, hh, hhfix, hhℓ, ?_, hmπ, ?_, hhInd⟩
  · rw [himage]
    exact hC.affine_image e
  · rintro x ⟨hx, hxp⟩
    rw [himage] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyp : y ≠ g (π p) := by
      intro heq
      apply hxp
      change e y = h p
      rw [heq, hhp]
    change m (π (h p)) < m (π (e y))
    rw [hhp, hleft, hleft]
    exact hsep y ⟨hy, hyp⟩

end DifferentialGeometry.Topology.PiecewiseLinear
