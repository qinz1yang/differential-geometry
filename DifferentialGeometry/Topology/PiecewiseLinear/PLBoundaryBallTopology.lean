/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallStarring
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryBall
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryMonotonicity

@[expose] public section

section BoundaryBallTransportBody

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_isPLBall_subset_inter_boundaryComplex {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLBall (n + 1) K.space) {D : Set E} (hD : IsPLBall n D)
    (hDK : D ⊆ (boundaryComplex (n + 1) K).space) :
    ∃ L : Geometry.SimplicialComplex ℝ E, L.faces.Finite ∧ IsPLBall (n + 1) L.space ∧
      L.space ⊆ K.space ∧ L.space ∩ (boundaryComplex (n + 1) K).space = D ∧
      D ⊆ (boundaryComplex (n + 1) L).space := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin (n + 1))) := Classical.decEq _
  obtain ⟨T, hT, hcard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
    (n := n) (by simp) (0 : EuclideanSpace ℝ (Fin (n + 1))) Filter.univ_mem
  let R := simplexComplex T hT
  let _ : Finite R.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hRspace : R.space = convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  have hR : IsPLBall (n + 1) R.space := hRspace.symm ▸
    isPLBall_convexHull_of_affineIndependent T hT hcard
  obtain ⟨u, hu⟩ := hR
  obtain ⟨v, hv⟩ := hK
  have hK : IsPLBall (n + 1) K.space := ⟨v, hv⟩
  have hR : IsPLBall (n + 1) R.space := ⟨u, hu⟩
  let f := v ∘ Function.invFunOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)))
  have hf : IsPLHomeomorphOn f R.space K.space := hu.symm.trans hv
  let g := Function.invFunOn f R.space
  have hD0 : IsPLBall n (g '' D) := hD.of_isPLHomeomorphOn
    (hf.symm.restrict hD.isPolyhedron (hDK.trans (boundaryComplex_space_subset (n + 1) K)))
  have hfrontR : frontier R.space = (boundaryComplex (n + 1) R).space :=
    frontier_space_eq_boundaryComplex_space hR.isCombinatorialManifoldWithBoundary
  have hgB : g '' (boundaryComplex (n + 1) K).space = frontier R.space :=
    (boundaryComplex_space_of_isPLHomeomorphOn K R hK.isCombinatorialManifoldWithBoundary
      hf.symm).symm.trans hfrontR.symm
  have hfB : (boundaryComplex (n + 1) K).space = f '' frontier R.space := by
    rw [hfrontR]
    exact boundaryComplex_space_of_isPLHomeomorphOn R K hR.isCombinatorialManifoldWithBoundary hf
  have hD0R : g '' D ⊆ frontier R.space := hgB ▸ image_mono hDK
  obtain ⟨Q, hQ, hQR, hQD, hDQ⟩ := exists_isPLBall_subset_inter_frontier (by simp) hR hD0 hD0R
  have hCQ : IsPLBall (n + 1) (f '' Q) :=
    hQ.of_isPLHomeomorphOn (hf.restrict hQ.isPolyhedron hQR)
  obtain ⟨L, hLfin, hLspace⟩ := hCQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsPLBall (n + 1) L.space := hLspace.symm ▸ hCQ
  have hback : f '' (g '' D) = D := by
    rw [image_image]
    have hfix : EqOn (f ∘ g) id D := fun x hx =>
      hf.bijOn.invOn_invFunOn.2 (boundaryComplex_space_subset (n + 1) K (hDK hx))
    exact hfix.image_eq.trans (image_id _)
  have hmeet : L.space ∩ (boundaryComplex (n + 1) K).space = D := by
    rw [hLspace, hfB, ← hf.bijOn.injOn.image_inter hQR hR.isPolyhedron.isClosed.frontier_subset,
      hQD, hback]
  have hLsub : L.space ⊆ K.space := hLspace ▸ (image_mono hQR).trans hf.image_eq.le
  obtain ⟨J, hJfin, hJspace⟩ := hQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite J.faces := hJfin.to_subtype
  have hJ : IsPLBall (n + 1) J.space := hJspace.symm ▸ hQ
  have hfJL : IsPLHomeomorphOn f J.space L.space := by
    rw [hJspace, hLspace]
    exact hf.restrict hQ.isPolyhedron hQR
  have hLB : (boundaryComplex (n + 1) L).space = f '' frontier Q := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn J L hJ.isCombinatorialManifoldWithBoundary hfJL,
      ← frontier_space_eq_boundaryComplex_space hJ.isCombinatorialManifoldWithBoundary, hJspace]
  refine ⟨L, hLfin, hL, hLsub, hmeet, ?_⟩
  rw [hLB, ← hback]
  exact image_mono hDQ

open Classical in
theorem exists_isPLBall_inter_boundaryComplex_eq_of_subset {n : ℕ}
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hA : IsPLBall (n + 1) A.space) (hAK : A.space ⊆ K.space)
    {D : Set E} (hD : IsPLBall n D) (hDA : D ⊆ A.space)
    (hDK : D ⊆ (boundaryComplex (n + 1) K).space) :
    ∃ L : Geometry.SimplicialComplex ℝ E, L.faces.Finite ∧ IsPLBall (n + 1) L.space ∧
      L.space ⊆ K.space ∧ L.space ∩ (boundaryComplex (n + 1) K).space = D ∧
      D ⊆ (boundaryComplex (n + 1) L).space := by
  classical
  have hfront := inter_boundaryComplex_space_subset_of_subset K A hK
    hA.isCombinatorialManifoldWithBoundary hAK
  obtain ⟨L, hfin, hL, hLA, hLD, hDL⟩ := exists_isPLBall_subset_inter_boundaryComplex A hA hD
    (fun x hx => hfront ⟨hDA hx, hDK hx⟩)
  refine ⟨L, hfin, hL, hLA.trans hAK, ?_, hDL⟩
  apply Subset.antisymm
  · rintro x ⟨hxL, hxK⟩
    exact hLD ▸ ⟨hxL, hfront ⟨hLA hxL, hxK⟩⟩
  · intro x hx
    exact ⟨(hLD.symm ▸ hx).1, hDK hx⟩
end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryBallTransportBody

section BallMarkedExtensionBody

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_extension_marked {m : ℕ} {A : Set E} {A' : Set F}
    {f : (Fin (m + 2) → ℝ) → E} (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) A)
    {f' : (Fin (m + 2) → ℝ) → F} (hf' : IsPLHomeomorphOn f' (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) A')
    {φ : E → F}
    (hφ : IsPLHomeomorphOn φ
      (f '' (simplexBoundary (stdVertices m) (stdVertices_affineIndependent m)).space)
      (f' '' (simplexBoundary (stdVertices m) (stdVertices_affineIndependent m)).space)) :
    ∃ G : E → F, IsPLHomeomorphOn G A A' ∧
      EqOn G φ (f '' (simplexBoundary (stdVertices m) (stdVertices_affineIndependent m)).space) ∧
      G (f (stdCenter m)) = f' (stdCenter m) := by
  classical
  have hBfin : Finite (simplexBoundary (stdVertices m) (stdVertices_affineIndependent m)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  have hBsub :
      (simplexBoundary (stdVertices m) (stdVertices_affineIndependent m)).space ⊆
        Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2)) := simplexBoundary_stdVertices_space_subset m
  have hBpoly :=
    isPolyhedron_space (simplexBoundary (stdVertices m) (stdVertices_affineIndependent m))
  have hfB := hf.restrict hBpoly hBsub
  have hf'B := hf'.restrict hBpoly hBsub
  have hψ := (hfB.trans hφ).trans hf'B.symm
  obtain ⟨Φ, hΦ, hΦeq, hΦc, -⟩ :=
    exists_isPLHomeomorphOn_coneComplex (isConeBase_std m) (isConeBase_std m) hψ
  rw [coneComplex_std_space] at hΦ
  have hcS : stdCenter m ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2)) :=
    openSimplex_stdVertices_subset_stdSimplex (stdCenter_mem_openSimplex m)
  refine ⟨f' ∘ (Φ ∘ Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2)))),
    (hf.symm.trans hΦ).trans hf', ?_, ?_⟩
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := hx
    have hbS : b ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2)) := hBsub hb
    change f' (Φ (Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) (f b))) = φ (f b)
    rw [hf.bijOn.invOn_invFunOn.1 hbS, hΦeq hb]
    exact hf'B.bijOn.invOn_invFunOn.2 (hφ.bijOn.mapsTo (mem_image_of_mem f hb))
  · change
      f' (Φ (Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) (f (stdCenter m)))) =
        f' (stdCenter m)
    rw [hf.bijOn.invOn_invFunOn.1 hcS, hΦc]

theorem IsPLHomeomorphOn.image_stdSimplexBoundary_congr {m : ℕ} {P : Set E}
    {f₁ f₂ : (Fin (m + 2) → ℝ) → E}
    (h₁ : IsPLHomeomorphOn f₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) P)
    (h₂ : IsPLHomeomorphOn f₂ (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) P) :
    f₁ '' stdSimplexBoundary (m + 1) = f₂ '' stdSimplexBoundary (m + 1) := by
  classical
  obtain ⟨K, hKfin, hKP⟩ := (IsPLBall.isPolyhedron ⟨f₁, h₁⟩).exists_simplicialComplex
  have : Finite K.faces := hKfin.to_subtype
  rw [h₁.image_stdSimplexBoundary_eq_boundaryComplex K hKP,
    h₂.image_stdSimplexBoundary_eq_boundaryComplex K hKP]

end DifferentialGeometry.Topology.PiecewiseLinear

end BallMarkedExtensionBody
