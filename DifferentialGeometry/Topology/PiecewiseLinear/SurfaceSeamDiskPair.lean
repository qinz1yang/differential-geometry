/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCircleCollar

public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_disk_pair_of_circle_collar {T L Δ U : Set E3}
    (hT : IsPLTorus T) (hL : IsClosed L)
    {r : (Fin 3 → ℝ) → E3} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ)
    (hΔT : Δ ⊆ T) (hmeet : Δ ∩ L = r '' stdSimplexBoundary 2)
    (hcollar : HasPLCircleCollar L (r '' stdSimplexBoundary 2))
    (hU : IsOpen U) (hΔU : Δ ⊆ U)
    (htrace : U ∩ L ∩ T ⊆ r '' stdSimplexBoundary 2) :
    ∃ (D₁ D₂ : Set E3) (q₁ q₂ : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁ ∧
      IsPLHomeomorphOn q₂ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₂ ∧
      Δ ⊆ D₁ \ q₁ '' stdSimplexBoundary 2 ∧ Δ ⊆ D₂ \ q₂ '' stdSimplexBoundary 2 ∧
      D₁ ∩ D₂ = Δ ∧ D₁ ∩ T = Δ ∧ D₂ ⊆ T ∧ D₁ \ Δ ⊆ L ∧
      D₁ ∪ D₂ ⊆ (T ∪ L) ∩ U ∧ D₁ ∪ D₂ ∈ 𝓝ˢ[T ∪ L] Δ := by
  let G := r '' stdSimplexBoundary 2
  have hGΔ : G ⊆ Δ := (image_mono (fun _ hx => by exact hx.1)).trans hr.image_eq.subset
  obtain ⟨W, ρ, hρ, hρ0, hW, hWnear⟩ := hcollar.2 U hU (hGΔ.trans hΔU)
  have hGW : G ⊆ W := fun x hx => hρ0 x hx ▸ hρ.bijOn.mapsTo ⟨hx, by norm_num⟩
  have hWΔ : W ∩ Δ = G := Subset.antisymm
    (fun x hx => hmeet.subset ⟨hx.2, (hW hx.1).1⟩)
    (fun x hx => ⟨hGW hx, hGΔ hx⟩)
  obtain ⟨q₁, hq₁, -, hq₁D⟩ :=
    hr.exists_isPLHomeomorphOn_union_collar zero_lt_one hρ hρ0 hWΔ
  obtain ⟨D₂, q₂, hq₂, hD₂, hΔ₂, hD₂near⟩ := hT.exists_disk_neighborhood hr hΔT
    (mem_nhdsSetWithin.mpr ⟨U, hU, hΔU, inter_subset_left⟩)
  have hD₁T : (Δ ∪ W) ∩ T = Δ := by
    refine Subset.antisymm ?_ (fun x hx => ⟨Or.inl hx, hΔT hx⟩)
    rintro x ⟨hx | hx, hxT⟩
    · exact hx
    · exact hGΔ (htrace ⟨⟨(hW hx).2, (hW hx).1⟩, hxT⟩)
  have hpair : (Δ ∪ W) ∩ D₂ = Δ := Subset.antisymm
    (fun x hx => hD₁T.subset ⟨hx.1, (hD₂ hx.2).1⟩)
    (fun x hx => ⟨Or.inl hx, (hΔ₂ hx).1⟩)
  have hD₁near : Δ ∪ W ∈ 𝓝ˢ[L ∪ Δ] Δ := by
    obtain ⟨O, hO, hGO, hOW⟩ := mem_nhdsSetWithin.mp hWnear
    refine mem_nhdsSetWithin.mpr ⟨O ∪ Lᶜ, hO.union hL.isOpen_compl, ?_, ?_⟩
    · intro x hxΔ
      by_cases hxL : x ∈ L
      · exact Or.inl (hGO (hmeet.subset ⟨hxΔ, hxL⟩))
      · exact Or.inr hxL
    · rintro x ⟨hxO | hxL, hxL' | hxΔ⟩
      · exact Or.inr (hOW ⟨hxO, hxL'⟩)
      · exact Or.inl hxΔ
      · exact (hxL hxL').elim
      · exact Or.inl hxΔ
  refine ⟨Δ ∪ W, D₂, q₁, q₂, hq₁, hq₂,
    fun x hx => ⟨Or.inl hx, fun hxb => disjoint_left.mp hq₁D hx hxb⟩,
    hΔ₂, hpair, hD₁T, fun x hx => (hD₂ hx).1, ?_, ?_, ?_⟩
  · rintro x ⟨hx | hx, hxn⟩
    · exact (hxn hx).elim
    · exact (hW hx).1
  · rintro x ((hx | hx) | hx)
    · exact ⟨Or.inl (hΔT hx), hΔU hx⟩
    · exact ⟨Or.inr (hW hx).1, (hW hx).2⟩
    · exact ⟨Or.inl (hD₂ hx).1, (hD₂ hx).2⟩
  · obtain ⟨O₁, hO₁, hΔO₁, hO₁D⟩ := mem_nhdsSetWithin.mp hD₁near
    obtain ⟨O₂, hO₂, hΔO₂, hO₂D⟩ := mem_nhdsSetWithin.mp hD₂near
    refine mem_nhdsSetWithin.mpr ⟨O₁ ∩ O₂, hO₁.inter hO₂,
      fun x hx => ⟨hΔO₁ hx, hΔO₂ hx⟩, ?_⟩
    rintro x ⟨hxO, hxT | hxL⟩
    · exact Or.inr (hO₂D ⟨hxO.2, hxT⟩)
    · exact Or.inl (hO₁D ⟨hxO.1, Or.inl hxL⟩)

end DifferentialGeometry.Topology.PiecewiseLinear

section SurfaceCircleBoundary

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifold.exists_surface_of_circle_collars
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {P B : Set E}
    (hP : IsPolyhedron P) (hPK : P ⊆ K.space)
    (hnear : ∀ x ∈ P \ B, P ∈ 𝓝[K.space] x)
    (hcollar : ∀ x ∈ B, ∃ G : Set E, x ∈ G ∧ HasPLCircleCollar P G) :
    ∃ (Q : Geometry.SimplicialComplex ℝ E) (hQfin : Q.faces.Finite),
      letI := hQfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 Q ∧ Q.space = P ∧
      (boundaryComplex 2 Q).space = B := by
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  obtain ⟨Q, hQfin, hQspace⟩ := hP.exists_simplicialComplex
  let _ : Finite Q.faces := hQfin.to_subtype
  have hmodel : ∀ x ∈ B, ∃ (A : Geometry.SimplicialComplex ℝ E) (hAfin : A.faces.Finite),
      letI := hAfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 A ∧ A.space ⊆ P ∧
        A.space ∈ 𝓝[P] x ∧ x ∈ (boundaryComplex 2 A).space := by
    intro x hx
    obtain ⟨G, hxG, hG⟩ := hcollar x hx
    obtain ⟨W, ρ, hρ, hρ0, hW, hWnear⟩ := hG.2 univ isOpen_univ (subset_univ _)
    obtain ⟨A, hAfin, hA, -, hAspace, hAb⟩ := hρ.exists_annulus_complex hG.1 zero_lt_one
    let _ : Finite A.faces := hAfin.to_subtype
    refine ⟨A, hAfin, hA, hAspace.subset.trans (hW.trans inter_subset_left), ?_, ?_⟩
    · obtain ⟨O, hO, hGO, hOW⟩ := mem_nhdsSetWithin.mp hWnear
      rw [hAspace]
      exact mem_nhdsWithin.mpr ⟨O, hO, hGO hxG, hOW⟩
    · rw [hAb]
      exact ⟨(x, 0), ⟨hxG, Or.inl rfl⟩, hρ0 x hxG⟩
  have hQ : IsCombinatorialManifoldWithBoundary 2 Q := by
    intro x hx
    have hxP : x ∈ P := hQspace ▸ Q.subset_space hx (Finset.mem_singleton_self x)
    by_cases hxB : x ∈ B
    · obtain ⟨A, hAfin, hA, hAP, hAnear, -⟩ := hmodel x hxB
      let _ : Finite A.faces := hAfin.to_subtype
      exact isPLSphere_or_isPLBall_geometricLink_of_manifold_neighborhood Q A hA
        (hAP.trans hQspace.symm.subset) hx (hQspace.symm ▸ hAnear)
    · obtain ⟨D, hD, hDKP, hDnear⟩ :=
        hK.isCombinatorialManifoldWithBoundary.exists_isPLBall_subset_of_mem_nhdsWithin
          (hPK hxP) (hnear x ⟨hxP, hxB⟩)
      obtain ⟨A, hAfin, hAspace⟩ := hD.isPolyhedron.exists_simplicialComplex
      let _ : Finite A.faces := hAfin.to_subtype
      have hA : IsPLBall 2 A.space := hAspace.symm ▸ hD
      have hAP := hAspace.subset.trans (hDKP.trans inter_subset_right)
      have hAnear : A.space ∈ 𝓝[P] x :=
        hAspace.symm ▸ (nhdsWithin_mono x hPK) hDnear
      exact isPLSphere_or_isPLBall_geometricLink_of_manifold_neighborhood Q A
        hA.isCombinatorialManifoldWithBoundary (hAP.trans hQspace.symm.subset) hx
        (hQspace.symm ▸ hAnear)
  have hKb : (boundaryComplex 2 K).space = ∅ := by
    rw [Geometry.SimplicialComplex.space, hK.boundaryComplex_faces_eq_empty K]
    simp
  refine ⟨Q, hQfin, hQ, hQspace, ?_⟩
  ext x
  constructor
  · intro hxB
    by_contra hxnot
    have hxQ := boundaryComplex_space_subset 2 Q hxB
    have hxP : x ∈ P := hQspace ▸ hxQ
    have hxK := (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin (n := 1) K Q
      hK.isCombinatorialManifoldWithBoundary hQ (hQspace.subset.trans hPK) hxQ
      (hQspace.symm ▸ hnear x ⟨hxP, hxnot⟩)).mp hxB
    rw [hKb] at hxK
    exact hxK
  · intro hxB
    obtain ⟨A, hAfin, hA, hAP, hAnear, hxA⟩ := hmodel x hxB
    let _ : Finite A.faces := hAfin.to_subtype
    exact (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin (n := 1) Q A hQ hA
      (hAP.trans hQspace.symm.subset) (boundaryComplex_space_subset 2 A hxA)
      (hQspace.symm ▸ hAnear)).mp hxA

end DifferentialGeometry.Topology.PiecewiseLinear

end SurfaceCircleBoundary

section TorusSeamDiskPair

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCombinatorialSolidTorus.subset_closure_interior {X : Set E3}
    (hX : IsCombinatorialSolidTorus X) : X ⊆ closure (interior X) := by
  obtain ⟨-, n, -, C, -, hcover, hball, -⟩ := hX
  intro x hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover.symm ▸ hx)
  have hsub : (C i).space ⊆ X := (subset_iUnion (fun j => (C j).space) i).trans hcover.subset
  apply closure_mono (interior_mono hsub)
  rw [(hball i).closure_interior_of_finrank (by simp)]
  exact hxi

theorem exists_disk_pair_of_crossing_torus_seam {X T Δ U : Set E3}
    (hX : IsCombinatorialSolidTorus X) (hT : IsPLTorus T)
    {r : (Fin 3 → ℝ) → E3} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ)
    (hΔX : Δ ⊆ frontier X) (hmeet : Δ ∩ T = r '' stdSimplexBoundary 2)
    (hU : IsOpen U) (hΔU : Δ ⊆ U)
    (htrace : U ∩ T ∩ frontier X ⊆ r '' stdSimplexBoundary 2)
    (hcross : ∀ x ∈ r '' stdSimplexBoundary 2, HasPLCrossingAt T (frontier X) x) :
    ∃ (D₁ D₂ : Set E3) (q₁ q₂ : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁ ∧
      IsPLHomeomorphOn q₂ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₂ ∧
      Δ ⊆ D₁ \ q₁ '' stdSimplexBoundary 2 ∧ Δ ⊆ D₂ \ q₂ '' stdSimplexBoundary 2 ∧
      D₁ ∩ D₂ = Δ ∧ D₁ ∩ frontier X = Δ ∧ D₂ ⊆ frontier X ∧
      D₁ \ Δ ⊆ T \ interior X ∧
      D₁ ∪ D₂ ⊆ (frontier X ∪ (T \ interior X)) ∩ U ∧
      D₁ ∪ D₂ ∈ 𝓝ˢ[frontier X ∪ (T \ interior X)] Δ := by
  let J := r '' stdSimplexBoundary 2
  let L := T \ interior X
  have hJ : IsPLSphere 1 J := hr.isPLSphere_image_stdSimplexBoundary
  have hJΔ : J ⊆ Δ := (image_mono (fun _ hx => by exact hx.1)).trans hr.image_eq.subset
  have hJT : J ⊆ T := hmeet.symm.subset.trans inter_subset_right
  have hJfr : J ⊆ frontier X := hJΔ.trans hΔX
  obtain ⟨x, hxJ⟩ := hJ.nonempty
  have hcollar : HasPLCircleCollar L J := by
    refine ⟨hJ, ?_⟩
    intro V hV hJV
    obtain ⟨W, ρ, hρ, hρ0, hW, hnear, -⟩ := hT.exists_exterior_collar_of_crossing
      hJ hJT hJfr hX.isPolyhedron.isClosed (hU.inter hV)
      (fun y hy => ⟨hΔU (hJΔ hy), hJV hy⟩)
      (fun y hy => htrace ⟨⟨hy.1.1.1, hy.1.2⟩, hy.2⟩) hxJ (hcross x hxJ)
      (hX.subset_closure_interior (hX.isPolyhedron.isClosed.frontier_subset (hJfr hxJ)))
    exact ⟨W, ρ, hρ, hρ0, fun y hy => ⟨(hW hy).1, (hW hy).2.2⟩, hnear⟩
  have hΔL : Δ ∩ L = J := Subset.antisymm
    (fun y hy => hmeet.subset ⟨hy.1, hy.2.1⟩)
    (fun y hy => ⟨hJΔ hy, hJT hy, (hJfr hy).2⟩)
  exact exists_disk_pair_of_circle_collar hX.isPLTorus_frontier
    (hT.1.isClosed.sdiff isOpen_interior) hr hΔX hΔL hcollar hU hΔU
    (fun y hy => htrace ⟨⟨hy.1.1, hy.1.2.1⟩, hy.2⟩)

end DifferentialGeometry.Topology.PiecewiseLinear

end TorusSeamDiskPair
