/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.BallComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
public import DifferentialGeometry.Topology.PiecewiseLinear.ComplexUnion
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryGluing
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldDisjointUnion

@[expose] public section

section BoundedSurfaceComponent

open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifold.exists_bounded_connectedComponentIn_pair_compl
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdim : Module.finrank ℝ E = 3)
    (hconn : IsConnected K.space) :
    ∃ a ∈ K.spaceᶜ, ∃ b ∈ K.spaceᶜ,
      let A := connectedComponentIn K.spaceᶜ a
      let B := connectedComponentIn K.spaceᶜ b
      Bornology.IsBounded A ∧ Disjoint A B ∧ A ∪ B = K.spaceᶜ ∧
        closure A ∩ closure B = K.space ∧ frontier A = K.space ∧ frontier B = K.space := by
  obtain ⟨a, ha, b, hb, hdis, hcover, -, hmeet, hfrontA, hfrontB⟩ :=
    hK.exists_connectedComponentIn_pair_compl K hdim hconn
  obtain ⟨r, hr, hKr⟩ := (isPolyhedron_space K).isCompact.isBounded.exists_pos_norm_lt
  have hdimrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank', hdim]
    norm_num
  have hext := (Topology.isPathConnected_compl_closedBall hdimrank (0 : E) r).isConnected
  have hextK : (closedBall (0 : E) r)ᶜ ⊆ K.spaceᶜ := by
    intro x hx hxK
    exact hx (mem_closedBall_zero_iff.mpr (hKr x hxK).le)
  obtain ⟨c, hc⟩ := hext.nonempty
  have hsub := hext.isPreconnected.subset_connectedComponentIn hc hextK
  have hbounded : Bornology.IsBounded (connectedComponentIn K.spaceᶜ a) ∨
      Bornology.IsBounded (connectedComponentIn K.spaceᶜ b) := by
    rcases hcover.symm.subset (hextK hc) with hcA | hcB
    · rw [← connectedComponentIn_eq hcA] at hsub
      refine Or.inr ((isBounded_closedBall (x := (0 : E)) (r := r)).subset ?_)
      intro x hx
      by_contra hnot
      exact disjoint_left.mp hdis (hsub hnot) hx
    · rw [← connectedComponentIn_eq hcB] at hsub
      refine Or.inl ((isBounded_closedBall (x := (0 : E)) (r := r)).subset ?_)
      intro x hx
      by_contra hnot
      exact disjoint_left.mp hdis hx (hsub hnot)
  rcases hbounded with hA | hB
  · exact ⟨a, ha, b, hb, hA, hdis, hcover, hmeet, hfrontA, hfrontB⟩
  · exact ⟨b, hb, a, ha, hB, hdis.symm, (union_comm _ _).trans hcover,
      (inter_comm _ _).trans hmeet, hfrontB, hfrontA⟩

theorem IsCombinatorialManifold.exists_isOpen_isBounded_frontier
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdim : Module.finrank ℝ E = 3)
    (hconn : IsConnected K.space) :
    ∃ U : Set E, IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧
      frontier U = K.space ∧ IsPolyhedron (closure U) ∧
      interior (closure U) = U ∧ frontier (closure U) = K.space ∧
      IsConnected (closure U)ᶜ := by
  obtain ⟨a, ha, b, hb, hbounded, hdis, hcover, -, hfrontA, hfrontB⟩ :=
    hK.exists_bounded_connectedComponentIn_pair_compl K hdim hconn
  let A := connectedComponentIn K.spaceᶜ a
  let B := connectedComponentIn K.spaceᶜ b
  have hAopen : IsOpen A := (isPolyhedron_space K).isClosed.isOpen_compl.connectedComponentIn
  have hBopen : IsOpen B := (isPolyhedron_space K).isClosed.isOpen_compl.connectedComponentIn
  have hAB : closure A = Bᶜ := by
    rw [closure_eq_interior_union_frontier, hAopen.interior_eq, hfrontA]
    ext x
    constructor
    · rintro (hxA | hxK) hxB
      · exact disjoint_left.mp hdis hxA hxB
      · exact connectedComponentIn_subset _ _ hxB hxK
    · intro hxB
      by_cases hxK : x ∈ K.space
      · exact Or.inr hxK
      · exact Or.inl ((hcover.symm.subset hxK).resolve_right hxB)
  have hBA : closure B = Aᶜ := by
    rw [closure_eq_interior_union_frontier, hBopen.interior_eq, hfrontB]
    ext x
    constructor
    · rintro (hxB | hxK) hxA
      · exact disjoint_left.mp hdis hxA hxB
      · exact connectedComponentIn_subset _ _ hxA hxK
    · intro hxA
      by_cases hxK : x ∈ K.space
      · exact Or.inr hxK
      · exact Or.inl ((hcover.symm.subset hxK).resolve_left hxA)
  have hinter : interior (closure A) = A := by rw [hAB, interior_compl, hBA, compl_compl]
  have hfront : frontier (closure A) = K.space := by rw [hAB, frontier_compl, hfrontB]
  refine ⟨A, hAopen, isConnected_connectedComponentIn_iff.mpr ha, hbounded, hfrontA,
    isPolyhedron_closure_of_isPolyhedron_frontier hAopen hbounded
      (hfrontA.symm ▸ isPolyhedron_space K), hinter, hfront, ?_⟩
  rw [hAB, compl_compl]
  exact isConnected_connectedComponentIn_iff.mpr hb

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundedSurfaceComponent

section SurfaceBoundaryCapping

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_closed_of_disk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hconn : IsConnected K.space)
    {D : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hmeet : K.space ∩ D = r '' stdSimplexBoundary 2)
    (hboundary : (boundaryComplex 2 K).space = r '' stdSimplexBoundary 2) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
      letI := hRfin.to_subtype
      IsCombinatorialManifold 2 R ∧ IsConnected R.space ∧
      eulerChar R = eulerChar K + 1 ∧ R.space = K.space ∪ D := by
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hJ : IsPLSphere 1 (r '' stdSimplexBoundary 2) := hr.isPLSphere_image_stdSimplexBoundary
  obtain ⟨R, hRfin, hR, hRspace⟩ :=
    hK.exists_isCombinatorialManifold_union_ball K hr hmeet hboundary
  let _ : Finite R.faces := hRfin.to_subtype
  have hRc : IsConnected R.space := by
    rw [hRspace]
    exact IsConnected.union (hmeet.symm ▸ hJ.nonempty) hconn hD.isConnected
  obtain ⟨A, hAfin, hAspace⟩ := hD.isPolyhedron.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  have hAχ := eulerChar_of_isPLBall A (hAspace.symm ▸ hD)
  have hRχ := eulerChar_eq_add_of_space_union_of_isPLSphere_one R K A
    (by rw [hRspace, hAspace]) (by rw [hAspace, hmeet]; exact hJ)
  exact ⟨R, hRfin, hR, hRc, by simpa only [hAχ] using hRχ, hRspace⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_closed_of_disk_pair
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hconn : IsConnected K.space)
    {D₀ D₁ : Set E} {r₀ r₁ : (Fin 3 → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁) (hdis : Disjoint D₀ D₁)
    (hmeet₀ : K.space ∩ D₀ = r₀ '' stdSimplexBoundary 2)
    (hmeet₁ : K.space ∩ D₁ = r₁ '' stdSimplexBoundary 2)
    (hboundary : (boundaryComplex 2 K).space =
      r₀ '' stdSimplexBoundary 2 ∪ r₁ '' stdSimplexBoundary 2) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
      letI := hRfin.to_subtype
      IsCombinatorialManifold 2 R ∧ IsConnected R.space ∧
      eulerChar R = eulerChar K + 2 ∧ R.space = K.space ∪ D₀ ∪ D₁ := by
  have hD₀ : IsPLBall 2 D₀ := ⟨r₀, hr₀⟩
  have hD₁ : IsPLBall 2 D₁ := ⟨r₁, hr₁⟩
  have hJ₀ : IsPLSphere 1 (r₀ '' stdSimplexBoundary 2) := hr₀.isPLSphere_image_stdSimplexBoundary
  have hJ₁ : IsPLSphere 1 (r₁ '' stdSimplexBoundary 2) := hr₁.isPLSphere_image_stdSimplexBoundary
  obtain ⟨R, hRfin, hR, hRspace⟩ :=
    hK.exists_isCombinatorialManifold_union_ball_pair K hr₀ hr₁ hdis hmeet₀ hmeet₁ hboundary
  let _ : Finite R.faces := hRfin.to_subtype
  have hinter : (K.space ∪ D₀) ∩ D₁ = r₁ '' stdSimplexBoundary 2 := by
    rw [union_inter_distrib_right, hmeet₁, hdis.inter_eq, union_empty]
  have hRc : IsConnected R.space := by
    rw [hRspace]
    exact IsConnected.union (hinter.symm ▸ hJ₁.nonempty)
      (IsConnected.union (hmeet₀.symm ▸ hJ₀.nonempty) hconn hD₀.isConnected) hD₁.isConnected
  obtain ⟨A, hAfin, hAspace⟩ := hD₀.isPolyhedron.exists_simplicialComplex
  obtain ⟨B, hBfin, hBspace⟩ := hD₁.isPolyhedron.exists_simplicialComplex
  obtain ⟨P, hPfin, hPspace⟩ :=
    ((isPolyhedron_space K).union hD₀.isPolyhedron).exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  let _ : Finite P.faces := hPfin.to_subtype
  have hAχ := eulerChar_of_isPLBall A (hAspace.symm ▸ hD₀)
  have hBχ := eulerChar_of_isPLBall B (hBspace.symm ▸ hD₁)
  have hPχ := eulerChar_eq_add_of_space_union_of_isPLSphere_one P K A
    (by rw [hPspace, hAspace]) (by rw [hAspace, hmeet₀]; exact hJ₀)
  have hRχ := eulerChar_eq_add_of_space_union_of_isPLSphere_one R P B
    (by rw [hRspace, hPspace, hBspace]) (by rw [hPspace, hBspace, hinter]; exact hJ₁)
  exact ⟨R, hRfin, hR, hRc, by
    have htwo : (1 : ℤ) + 1 = 2 := (two_mul (1 : ℤ)).symm.trans (mul_one 2)
    simpa only [hPχ, hAχ, hBχ, add_assoc, htwo] using hRχ, hRspace⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_closed_pair_of_disks
    (A B : Geometry.SimplicialComplex ℝ E) [Finite A.faces] [Finite B.faces]
    (hA : IsCombinatorialManifoldWithBoundary 2 A)
    (hB : IsCombinatorialManifoldWithBoundary 2 B)
    (hAc : IsConnected A.space) (hBc : IsConnected B.space) (hAB : Disjoint A.space B.space)
    {D₀ D₁ : Set E} {r₀ r₁ : (Fin 3 → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁) (hdis : Disjoint D₀ D₁)
    (hmeet₀ : (A.space ∪ B.space) ∩ D₀ = r₀ '' stdSimplexBoundary 2)
    (hmeet₁ : (A.space ∪ B.space) ∩ D₁ = r₁ '' stdSimplexBoundary 2)
    (hboundary₀ : (boundaryComplex 2 A).space = r₀ '' stdSimplexBoundary 2)
    (hboundary₁ : (boundaryComplex 2 B).space = r₁ '' stdSimplexBoundary 2) :
    ∃ (P Q : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite) (hQfin : Q.faces.Finite),
      letI := hPfin.to_subtype
      letI := hQfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsCombinatorialManifold 2 Q ∧
      IsConnected P.space ∧ IsConnected Q.space ∧ Disjoint P.space Q.space ∧
      eulerChar P + eulerChar Q = eulerChar A + eulerChar B + 2 ∧
      P.space = A.space ∪ D₀ ∧ Q.space = B.space ∪ D₁ := by
  have hJ₀A : r₀ '' stdSimplexBoundary 2 ⊆ A.space :=
    hboundary₀.symm.subset.trans (boundaryComplex_space_subset 2 A)
  have hJ₁B : r₁ '' stdSimplexBoundary 2 ⊆ B.space :=
    hboundary₁.symm.subset.trans (boundaryComplex_space_subset 2 B)
  have hAD : A.space ∩ D₀ = r₀ '' stdSimplexBoundary 2 :=
    Subset.antisymm (fun _ hx => hmeet₀.subset ⟨Or.inl hx.1, hx.2⟩)
      (fun _ hx => ⟨hJ₀A hx, (hmeet₀.symm.subset hx).2⟩)
  have hBD : B.space ∩ D₁ = r₁ '' stdSimplexBoundary 2 :=
    Subset.antisymm (fun _ hx => hmeet₁.subset ⟨Or.inr hx.1, hx.2⟩)
      (fun _ hx => ⟨hJ₁B hx, (hmeet₁.symm.subset hx).2⟩)
  obtain ⟨P, hPfin, hP, hPc, hPχ, hPspace⟩ :=
    hA.exists_closed_of_disk A hAc hr₀ hAD hboundary₀
  obtain ⟨Q, hQfin, hQ, hQc, hQχ, hQspace⟩ :=
    hB.exists_closed_of_disk B hBc hr₁ hBD hboundary₁
  let _ : Finite P.faces := hPfin.to_subtype
  let _ : Finite Q.faces := hQfin.to_subtype
  refine ⟨P, Q, hPfin, hQfin, hP, hQ, hPc, hQc, ?_, by omega, hPspace, hQspace⟩
  rw [hPspace, hQspace]
  apply disjoint_left.mpr
  rintro x (hxA | hxD₀) (hxB | hxD₁)
  · exact disjoint_left.mp hAB hxA hxB
  · exact disjoint_left.mp hAB hxA (hJ₁B (hmeet₁.subset ⟨Or.inl hxA, hxD₁⟩))
  · exact disjoint_left.mp hAB (hJ₀A (hmeet₀.subset ⟨Or.inr hxB, hxD₀⟩)) hxB
  · exact disjoint_left.mp hdis hxD₀ hxD₁

end DifferentialGeometry.Topology.PiecewiseLinear

end SurfaceBoundaryCapping
