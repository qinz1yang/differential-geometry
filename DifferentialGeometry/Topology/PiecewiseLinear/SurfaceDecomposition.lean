/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Copyright (c) 2026 Yuan Liao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors, Yuan Liao
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInteriorConnected
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldRelativeTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitDiskNeighborhood

@[expose] public section

section SubsurfaceInteriorComponent

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifoldWithBoundary.connectedComponentIn_sdiff_boundaryComplex_eq
    [d : DecidableEq E] {n : ℕ}
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary (n + 1) R)
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hconn : IsPreconnected R.space) (hRK : R.space ⊆ K.space)
    (hdis : Disjoint R.space (boundaryComplex (n + 1) K).space)
    {x : E} (hx : x ∈ R.space \ (boundaryComplex (n + 1) R).space) :
    connectedComponentIn (K.space \ (boundaryComplex (n + 1) R).space) x =
      R.space \ (boundaryComplex (n + 1) R).space := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  have hmeet := inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary K R hK hR hRK hdis
  let C := connectedComponentIn (K.space \ (boundaryComplex (n + 1) R).space) x
  have hCsub : C ⊆ K.space \ (boundaryComplex (n + 1) R).space :=
    connectedComponentIn_subset _ _
  have hcover : C ⊆ R.space ∪ closure (K.space \ R.space) := by
    intro y hy
    by_cases hyR : y ∈ R.space
    · exact Or.inl hyR
    · exact Or.inr (subset_closure ⟨(hCsub hy).1, hyR⟩)
  have hempty : C ∩ (R.space ∩ closure (K.space \ R.space)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact (hCsub hy.1).2 (hmeet.subset hy.2)
  have hCR : C ⊆ R.space := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn
        R.space (closure (K.space \ R.space)) (isPolyhedron_space R).isClosed isClosed_closure
        hcover hempty with hin | hout
    · exact hin
    · exact (hx.2 (hmeet.subset ⟨hx.1, hout (mem_connectedComponentIn ⟨hRK hx.1, hx.2⟩)⟩)).elim
  refine Subset.antisymm (fun y hy => ⟨hCR hy, (hCsub hy).2⟩) ?_
  exact (hR.isPreconnected_sdiff_boundaryComplex_space hconn).subset_connectedComponentIn hx
    (fun y hy => ⟨hRK hy.1, hy.2⟩)

theorem IsCombinatorialManifoldWithBoundary.closure_connectedComponentIn_sdiff_boundaryComplex_eq
    [DecidableEq E] {n : ℕ}
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary (n + 1) R)
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hconn : IsPreconnected R.space) (hRK : R.space ⊆ K.space)
    (hdis : Disjoint R.space (boundaryComplex (n + 1) K).space)
    {x : E} (hx : x ∈ R.space \ (boundaryComplex (n + 1) R).space) :
    closure (connectedComponentIn (K.space \ (boundaryComplex (n + 1) R).space) x) = R.space := by
  rw [hR.connectedComponentIn_sdiff_boundaryComplex_eq K R hK hconn hRK hdis hx]
  exact Subset.antisymm (closure_minimal sdiff_subset (isPolyhedron_space R).isClosed)
    hR.space_subset_closure_sdiff_boundaryComplex_space

end DifferentialGeometry.Topology.PiecewiseLinear

end SubsurfaceInteriorComponent

section SurfaceGeneralPosition

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCombinatorialManifold.exists_relative_general_position_circles
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifold 2 K) (hL : IsCombinatorialManifold 2 L)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) (hKΩ : K.space ⊆ Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
      (N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (n : ℕ) (J : Fin n → Set (EuclideanSpace ℝ (Fin 3))),
      IsPLHomeomorphOn H univ univ ∧ EqOn H id Ωᶜ ∧
      (∀ x, dist (H x) x < ε) ∧ N.faces.Finite ∧ IsCombinatorialManifold 2 N ∧
      N.space = H '' K.space ∧ N.space ⊆ Ω ∧
      (∀ x ∈ N.space ∩ L.space, HasPLCrossingAt N.space L.space x) ∧
      (∀ i, IsPLSphere 1 (J i)) ∧ (Pairwise fun i j => Disjoint (J i) (J j)) ∧
      N.space ∩ L.space = ⋃ i, J i := by
  classical
  obtain ⟨a, h, -, hh, hclose, hfix, hspace, htrans⟩ :=
    exists_small_homeomorph_transverse_affineImage K L hΩ hKΩ hε
  let H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := h
      invFun := Function.invFunOn h univ
      left_inv := fun x => hh.bijOn.invOn_invFunOn.1 (mem_univ x)
      right_inv := fun x => hh.bijOn.invOn_invFunOn.2 (mem_univ x)
      continuous_toFun := continuousOn_univ.mp hh.isPiecewiseAffineOn.continuousOn
      continuous_invFun := continuousOn_univ.mp hh.isPiecewiseAffineOn_invFunOn.continuousOn }
  let N := affineImage K (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) a)
  have hNfin : N.faces.Finite := affineImage_faces_finite K _
  let _ : Finite N.faces := hNfin.to_subtype
  have hN : IsCombinatorialManifold 2 N :=
    hK.of_isPLHomeomorphOn (isPLHomeomorphOn_affineImage K _)
  have hNΩ : N.space ⊆ Ω := by
    rw [hspace]
    rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    have heq : h x = x := hh.bijOn.injOn (mem_univ (h x)) (mem_univ x) (hfix hn)
    exact hn (heq.symm ▸ hKΩ hx)
  obtain ⟨hcross, ι, hι, C, hC, hdis, hcover⟩ :=
    exists_isPLSphere_cover_inter_of_transverse_faces (by simp) N L hN hL htrans
  let _ : Finite ι := hι
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨H, N, n, fun i => C (e.symm i), hh, hfix, hclose, hNfin, hN,
    hspace, hNΩ, hcross, fun i => hC (e.symm i), ?_, ?_⟩
  · intro i j hij
    exact hdis (fun heq => hij (e.symm.injective heq))
  · rw [hcover]
    exact e.symm.surjective.iUnion_comp C |>.symm

end DifferentialGeometry.Topology.PiecewiseLinear

end SurfaceGeneralPosition

section SurfaceSplitCompatibleSubdivision

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isSubdivision_disk_pair_with_derivedNeighborhood
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {Δ D₁ D₂ U : Set E}
    (hΔ : IsPLBall 2 Δ) (hD₁ : IsPLBall 2 D₁) (hD₂ : IsPLBall 2 D₂)
    (hΔD₁ : Δ ⊆ D₁) (hΔD₂ : Δ ⊆ D₂) (hD₁D₂ : D₁ ∩ D₂ = Δ)
    (hD₁K : D₁ ⊆ K.space) (hD₂K : D₂ ⊆ K.space) (hU : U ∈ 𝓝ˢ[K.space] Δ) :
    ∃ (R A A₁ A₂ : Geometry.SimplicialComplex ℝ E)
      (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
      (φ : E → EuclideanSpace ℝ (Fin 2)) (ψ : EuclideanSpace ℝ (Fin 2) → E),
      IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ A.faces.Finite ∧ A.space = Δ ∧
      A₁.faces ⊆ R.faces ∧ A₁.faces.Finite ∧ A₁.space = D₁ ∧
      A₂.faces ⊆ R.faces ∧ A₂.faces.Finite ∧ A₂.space = D₂ ∧
      A.faces ⊆ A₁.faces ∧ A.faces ⊆ A₂.faces ∧ A₁.space ∩ A₂.space = A.space ∧
      L.faces.Finite ∧ IsPLBall 2 L.space ∧ IsGlueIso A L φ ψ ∧
      IsPLBall 3 (PiecewiseLinear.derivedNeighborhood R A).space ∧
      Δ ⊆ (PiecewiseLinear.derivedNeighborhood R A).space ∧
      (PiecewiseLinear.derivedNeighborhood R A).space ⊆ K.space ∧
      (PiecewiseLinear.derivedNeighborhood R A).space ⊆ U ∧
      ∀ x ∈ Δ, (PiecewiseLinear.derivedNeighborhood R A).space ∈ 𝓝[K.space] x := by
  classical
  have hΔK : Δ ⊆ K.space := hΔD₁.trans hD₁K
  obtain ⟨O, hO, hΔO, hOU⟩ := mem_nhdsSetWithin.mp hU
  let Q : Option Bool → Set E
    | none => Δ
    | some false => D₁
    | some true => D₂
  have hQ : ∀ j, IsPolyhedron (Q j) := by
    intro j
    cases j with
    | none => exact hΔ.isPolyhedron
    | some j =>
      cases j with
      | false => simpa only [Q] using hD₁.isPolyhedron
      | true => simpa only [Q] using hD₂.isPolyhedron
  have hQK : ∀ j, Q j ⊆ K.space := by
    intro j
    cases j with
    | none => exact hΔK
    | some j => cases j <;> simp only [Q] <;> assumption
  let V : Bool → Set E
    | false => O
    | true => Δᶜ
  have hVo : ∀ i, IsOpen (((↑) : K.space → E) ⁻¹' V i) := by
    intro i
    cases i
    · exact hO.preimage continuous_subtype_val
    · exact hΔ.isPolyhedron.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hcover : K.space ⊆ ⋃ i, V i := by
    intro x _
    by_cases hx : x ∈ Δ
    · exact mem_iUnion.mpr ⟨false, hΔO hx⟩
    · exact mem_iUnion.mpr ⟨true, hx⟩
  obtain ⟨R₀, hR₀, hR₀fin, hQR₀, hstars₀⟩ :=
    exists_isSubdivision_subcomplexes_closedStars_subset_cover K Q hQ hQK V hVo hcover
  let _ : Finite R₀.faces := hR₀fin.to_subtype
  have hΔR₀ : Δ ⊆ R₀.space := hΔK.trans hR₀.space_eq.symm.subset
  obtain ⟨R, A, L, φ, ψ, hR, hRfin, hAR, hAfin, hAΔ, hLfin, hL, hIso, -⟩ :=
    exists_isSubdivision_subcomplex_isGlueIso_planar R₀ hΔ hΔR₀
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  let A₁ := restrict R D₁
  let A₂ := restrict R D₂
  have hD₁R₀ : (restrict R₀ D₁).space = D₁ := by
    simpa only [Q] using hQR₀ (some false)
  have hD₂R₀ : (restrict R₀ D₂).space = D₂ := by
    simpa only [Q] using hQR₀ (some true)
  have hsub₁ := hR.restrict (restrict R₀ D₁) (restrict_faces_subset R₀ D₁)
  have hsub₂ := hR.restrict (restrict R₀ D₂) (restrict_faces_subset R₀ D₂)
  rw [hD₁R₀] at hsub₁
  rw [hD₂R₀] at hsub₂
  have hA₁D₁ : A₁.space = D₁ := hsub₁.space_eq.trans hD₁R₀
  have hA₂D₂ : A₂.space = D₂ := hsub₂.space_eq.trans hD₂R₀
  have hA₁R : A₁.faces ⊆ R.faces := restrict_faces_subset R D₁
  have hA₂R : A₂.faces ⊆ R.faces := restrict_faces_subset R D₂
  have hA₁fin : A₁.faces.Finite := restrict_faces_finite R D₁
  have hA₂fin : A₂.faces.Finite := restrict_faces_finite R D₂
  have hAA₁ : A.faces ⊆ A₁.faces := by
    intro s hs
    exact ⟨hAR hs, fun x hx => hΔD₁ (hAΔ ▸ A.convexHull_subset_space hs hx)⟩
  have hAA₂ : A.faces ⊆ A₂.faces := by
    intro s hs
    exact ⟨hAR hs, fun x hx => hΔD₂ (hAΔ ▸ A.convexHull_subset_space hs hx)⟩
  have hmeet : A₁.space ∩ A₂.space = A.space := by
    rw [hA₁D₁, hA₂D₂, hD₁D₂, hAΔ]
  have hstarsR : ∀ s ∈ R.faces, ∃ i, (⋃ v ∈ s, closedStar R v) ⊆ V i :=
    hR.closedStars_subset_cover hstars₀
  have hstars₂ : ∀ s ∈ (PiecewiseLinear.secondDerived R).faces,
      ∃ i, (⋃ v ∈ s, closedStar (PiecewiseLinear.secondDerived R) v) ⊆ V i :=
    (secondDerived_isSubdivision R).closedStars_subset_cover hstarsR
  have hcellO (s : Finset E) (hs : s ∈ A.faces) :
      (derivedNeighborhoodCell R s).space ⊆ O := by
    have hsR := hAR hs
    have hc : {s.centroid ℝ id} ∈ (PiecewiseLinear.secondDerived R).faces :=
      (barycentricSubdivision_isSubdivision
        (PiecewiseLinear.barycentricSubdivision R)).singleton_mem
          (singleton_centroid_mem_barycentricSubdivision R hsR)
    obtain ⟨i, hi⟩ := hstars₂ _ hc
    have hi' : closedStar (PiecewiseLinear.secondDerived R) (s.centroid ℝ id) ⊆ V i := by
      simpa only [Finset.set_biUnion_singleton] using hi
    cases i
    · rwa [derivedNeighborhoodCell_space_eq_closedStar R hsR]
    · have hcentroidA : s.centroid ℝ id ∈ A.space :=
        A.convexHull_subset_space hs
          (s.centroid_mem_convexHull (A.nonempty_of_mem_faces hs))
      have hcentroidΔ : s.centroid ℝ id ∈ Δ := hAΔ ▸ hcentroidA
      have hcentroidNot : s.centroid ℝ id ∉ Δ := by
        simpa only [V, mem_compl_iff] using hi' (mem_closedStar_of_singleton_mem _ hc)
      exact (hcentroidNot hcentroidΔ).elim
  have hNO : (PiecewiseLinear.derivedNeighborhood R A).space ⊆ O := by
    rw [← iUnion_derivedNeighborhoodCell_space R A hAR]
    exact iUnion₂_subset hcellO
  have hRK : IsSubdivision R K := hR.trans hR₀
  have hNK : (PiecewiseLinear.derivedNeighborhood R A).space ⊆ K.space :=
    (derivedNeighborhood_space_subset R A).trans hRK.space_eq.subset
  have hNU : (PiecewiseLinear.derivedNeighborhood R A).space ⊆ U := by
    intro x hx
    exact hOU ⟨hNO hx, hNK hx⟩
  have hball :=
    (hK.of_isSubdivision hRK).isPLBall_derivedNeighborhood_of_isGlueIso_planar_subcomplex
      hAR hL hIso
  have hcontains : A.space ⊆ (PiecewiseLinear.derivedNeighborhood R A).space := by
    rw [← iUnion_derivedNeighborhoodCell_space R A hAR]
    exact space_subset_iUnion_derivedNeighborhoodCell_space R A hAR
  refine ⟨R, A, A₁, A₂, L, φ, ψ, hRK, hRfin, hAR, hAfin, hAΔ,
    hA₁R, hA₁fin, hA₁D₁, hA₂R, hA₂fin, hA₂D₂, hAA₁, hAA₂, hmeet,
    hLfin, hL, hIso, hball, hAΔ ▸ hcontains, hNK, hNU, ?_⟩
  intro x hxΔ
  have hxA : x ∈ A.space := hAΔ.symm ▸ hxΔ
  have hx := derivedNeighborhood_mem_nhdsWithin hAR hxA
  rwa [hRK.space_eq] at hx

end DifferentialGeometry.Topology.PiecewiseLinear

end SurfaceSplitCompatibleSubdivision
