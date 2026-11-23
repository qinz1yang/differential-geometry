/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryOfBall

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_convexHull_erase_iff_weights_eq_zero [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {v : E} (hv : v ∈ T) {x : E}
    (hx : x ∈ convexHull ℝ (T : Set E)) :
    x ∈ convexHull ℝ ((T.erase v : Finset E) : Set E) ↔ weights T x v = 0 := by
  constructor
  · intro hxv
    exact weights_eq_zero_of_subset_of_notMem hT (Finset.erase_subset v T) hxv hv
      (Finset.notMem_erase v T)
  · intro hv0
    refine mem_convexHull_iff_exists_weights.mpr ⟨weights T x,
      fun w hw => weights_nonneg hx (Finset.mem_of_mem_erase hw), ?_, ?_⟩
    · have h := sum_weights hx
      rw [← Finset.add_sum_erase T _ hv, hv0, zero_add] at h
      exact h
    · have h := sum_weights_smul hx
      rw [← Finset.add_sum_erase T _ hv, hv0, zero_smul, zero_add] at h
      exact h

theorem weights_stdVertices {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) (i : Fin (n + 2)) :
    weights (stdVertices n) x (Pi.single i (1 : ℝ)) = x i := by
  classical
  have hx' : x ∈ convexHull ℝ ((stdVertices n : Finset _) : Set _) := by
    rwa [convexHull_stdVertices]
  have h := congrFun (sum_weights_smul hx') i
  rw [stdVertices, Finset.sum_image (fun j _ k _ h => stdVertex_injective n h)] at h
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, stdVertices, Finset.mem_univ, ite_true] using h

theorem simplexBoundary_stdVertices_space (n : ℕ) :
    (simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)).space =
      stdSimplexBoundary (n + 1) := by
  classical
  rw [simplexBoundary_space _ _ (two_le_card_stdVertices n)]
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
    have hxT := convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v (stdVertices n))) hxv
    rw [convexHull_stdVertices] at hxT
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨hxT, i, ?_⟩
    rw [← weights_stdVertices hxT i]
    exact weights_eq_zero_of_subset_of_notMem (stdVertices_affineIndependent n)
      (Finset.erase_subset _ _) hxv (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (Finset.notMem_erase _ _)
  · rintro ⟨hx, i, hi⟩
    refine mem_iUnion₂.mpr ⟨Pi.single i (1 : ℝ), Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
    apply (mem_convexHull_erase_iff_weights_eq_zero (stdVertices_affineIndependent n)
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (by rwa [convexHull_stdVertices])).mpr
    rwa [weights_stdVertices hx i]

open Classical in
theorem image_stdSimplexBoundary_of_isPLHomeomorphOn_convexHull [FiniteDimensional ℝ E]
    {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E)) {n : ℕ}
    (hcard : T.card = n + 2) {f : (Fin (n + 2) → ℝ) → E}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) (convexHull ℝ (T : Set E))) :
    f '' stdSimplexBoundary (n + 1) = (simplexBoundary T hT).space := by
  have : Finite (simplexComplex T hT).faces := (simplexComplex_faces_finite T hT).to_subtype
  have hspace : (simplexComplex T hT).space = convexHull ℝ (T : Set E) :=
    simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  have hf' : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) (simplexComplex T hT).space := by
    rwa [hspace]
  have h := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex (simplexComplex T hT) hf'
  rw [boundaryComplex_simplexComplex hT hcard, simplexBoundary_stdVertices_space] at h
  exact h.symm

theorem image_simplexBoundary_of_isPLHomeomorphOn {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {S : Finset E} {T : Finset F} (hS : AffineIndependent ℝ ((↑) : S → E))
    (hT : AffineIndependent ℝ ((↑) : T → F)) {n : ℕ}
    (hScard : S.card = n + 2) (hTcard : T.card = n + 2) {f : E → F}
    (hf : IsPLHomeomorphOn f (convexHull ℝ (S : Set E)) (convexHull ℝ (T : Set F))) :
    f '' (simplexBoundary S hS).space = (simplexBoundary T hT).space := by
  obtain ⟨g, hg⟩ := isPLBall_convexHull_of_affineIndependent S hS hScard
  have hsource := image_stdSimplexBoundary_of_isPLHomeomorphOn_convexHull hS hScard hg
  have htarget := image_stdSimplexBoundary_of_isPLHomeomorphOn_convexHull hT hTcard (hg.trans hf)
  rw [← hsource, image_image]
  exact htarget

end DifferentialGeometry.Topology.PiecewiseLinear

section BoundaryExtension

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
theorem exists_isPLHomeomorphOn_of_boundaryComplex [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [DecidableEq E] [DecidableEq F]
    {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    (hK : IsPLBall (n + 1) K.space) (hL : IsPLBall (n + 1) L.space) {g : E → F}
    (hg : IsPLHomeomorphOn g (boundaryComplex (n + 1) K).space (boundaryComplex (n + 1) L).space) :
    ∃ G : E → F, IsPLHomeomorphOn G K.space L.space ∧ EqOn G g (boundaryComplex (n + 1) K).space :=
        by
  obtain ⟨f₁, hf₁⟩ := hK
  obtain ⟨f₂, hf₂⟩ := hL
  let B := simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)
  have : Finite B.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have hBsub : B.space ⊆ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) := simplexBoundary_stdVertices_space_subset n
  have hBK := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K hf₁
  have hBL := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex L hf₂
  have hf₁B : IsPLHomeomorphOn f₁ B.space (boundaryComplex (n + 1) K).space := by
    rw [hBK]
    exact hf₁.restrict (isPolyhedron_space B) hBsub
  have hf₂B : IsPLHomeomorphOn f₂ B.space (boundaryComplex (n + 1) L).space := by
    rw [hBL]
    exact hf₂.restrict (isPolyhedron_space B) hBsub
  have hb := (hf₁B.trans hg).trans hf₂B.symm
  obtain ⟨H, hH, hHb, -, -⟩ := exists_isPLHomeomorphOn_coneComplex
    (isConeBase_std n) (isConeBase_std n) hb
  rw [coneComplex_std_space] at hH
  refine ⟨_, (hf₁.symm.trans hH).trans hf₂, ?_⟩
  intro x hx
  rw [hBK] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  change f₂ (H (Function.invFunOn f₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) (f₁ z))) = g (f₁ z)
  rw [hf₁.bijOn.invOn_invFunOn.1 (hBsub hz), hHb hz]
  exact hf₂B.bijOn.invOn_invFunOn.2 (hg.bijOn.mapsTo (hf₁B.bijOn.mapsTo hz))

theorem exists_isPLHomeomorphOn_of_stdSimplexBoundary
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {n : ℕ} {P : Set E} {Q : Set F}
    {fP : (Fin (n + 2) → ℝ) → E} {fQ : (Fin (n + 2) → ℝ) → F}
    (hfP : IsPLHomeomorphOn fP (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) P)
    (hfQ : IsPLHomeomorphOn fQ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) Q) {g : E → F}
    (hg : IsPLHomeomorphOn g (fP '' stdSimplexBoundary (n + 1))
      (fQ '' stdSimplexBoundary (n + 1))) :
    ∃ G : E → F, IsPLHomeomorphOn G P Q ∧ EqOn G g (fP '' stdSimplexBoundary (n + 1)) := by
  classical
  let _ : DecidableEq E := Classical.decEq _
  let _ : DecidableEq F := Classical.decEq _
  have hP : IsPLBall (n + 1) P := ⟨fP, hfP⟩
  have hQ : IsPLBall (n + 1) Q := ⟨fQ, hfQ⟩
  obtain ⟨K, hfinK, hKspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  obtain ⟨L, hfinL, hLspace⟩ := hQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hfinK.to_subtype
  let _ : Finite L.faces := hfinL.to_subtype
  have hfK : IsPLHomeomorphOn fP (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) K.space := hKspace.symm ▸ hfP
  have hfL : IsPLHomeomorphOn fQ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) L.space := hLspace.symm ▸ hfQ
  have hBK := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K hfK
  have hBL := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex L hfL
  rw [simplexBoundary_stdVertices_space] at hBK hBL
  have hg' : IsPLHomeomorphOn g (boundaryComplex (n + 1) K).space
      (boundaryComplex (n + 1) L).space := by rw [hBK, hBL]; exact hg
  obtain ⟨G, hG, hGg⟩ := exists_isPLHomeomorphOn_of_boundaryComplex K L ⟨fP, hfK⟩ ⟨fQ, hfL⟩ hg'
  rw [hKspace, hLspace] at hG
  rw [hBK] at hGg
  exact ⟨G, hG, hGg⟩

theorem exists_isPLHomeomorphOn_extension_of_threeCell
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set E} {Q : Set F}
    {fP : (Fin 4 → ℝ) → E} {fQ : (Fin 4 → ℝ) → F}
    (hfP : IsPLHomeomorphOn fP (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) P)
    (hfQ : IsPLHomeomorphOn fQ (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) Q) {g : E → F}
    (hg : IsPLHomeomorphOn g (fP '' stdSimplexBoundary 3) (fQ '' stdSimplexBoundary 3)) :
    ∃ G : E → F, IsPLHomeomorphOn G P Q ∧ EqOn G g (fP '' stdSimplexBoundary 3) :=
  exists_isPLHomeomorphOn_of_stdSimplexBoundary (n := 2) hfP hfQ hg

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryExtension
