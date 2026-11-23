/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundaryImage
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphGluing

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsPLHomeomorphOn.isPLSphere_image_stdSimplexBoundary {n : ℕ} {P : Set E}
    {f : (Fin (n + 2) → ℝ) → E}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) P) :
    IsPLSphere n (f '' stdSimplexBoundary (n + 1)) := by
  classical
  let B := simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)
  let _ : Finite B.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have h := (isPLSphere_simplexBoundary_std n).of_isPLHomeomorphOn
    (hf.restrict (isPolyhedron_space B) (simplexBoundary_stdVertices_space_subset n))
  rwa [simplexBoundary_stdVertices_space] at h

theorem exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary {n : ℕ} {P : Set E} {Q : Set F}
    {f : (Fin (n + 2) → ℝ) → E} {g : (Fin (n + 2) → ℝ) → F}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) P)
    (hg : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) Q) {b : E → F}
    (hb : IsPLHomeomorphOn b (f '' stdSimplexBoundary (n + 1)) (g '' stdSimplexBoundary (n + 1))) :
    ∃ H : E → F, IsPLHomeomorphOn H P Q ∧ EqOn H b (f '' stdSimplexBoundary (n + 1)) := by
  exact exists_isPLHomeomorphOn_of_stdSimplexBoundary hf hg hb

theorem exists_isPLHomeomorphOn_replace_ball {n : ℕ} {P Q R J : Set E}
    (hP : IsPolyhedron P) {f g : (Fin (n + 2) → ℝ) → E}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) Q)
    (hg : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) R)
    (hfJ : f '' stdSimplexBoundary (n + 1) = J) (hgJ : g '' stdSimplexBoundary (n + 1) = J)
    (hPQ : P ∩ Q = J) (hPR : P ∩ R = J) :
    ∃ H : E → E, IsPLHomeomorphOn H (P ∪ Q) (P ∪ R) ∧ EqOn H id P := by
  have hQ : IsPLBall (n + 1) Q := ⟨f, hf⟩
  have hJ : IsPolyhedron J := hPQ ▸ hP.inter hQ.isPolyhedron
  have hJid : IsPLHomeomorphOn (id : E → E)
      (f '' stdSimplexBoundary (n + 1)) (g '' stdSimplexBoundary (n + 1)) := by
    rw [hfJ, hgJ]
    exact hJ.isPLHomeomorphOn_id
  obtain ⟨G, hG, hGJ⟩ := exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary hf hg hJid
  rw [hfJ] at hGJ
  have hfg : EqOn id G (P ∩ Q) := by
    rw [hPQ]
    exact hGJ.symm
  have hinter : SurjOn (id : E → E) (P ∩ Q) (P ∩ R) := by
    rw [hPQ, hPR]
    exact surjOn_id J
  obtain ⟨H, hH, hHP, -⟩ := exists_isPLHomeomorphOn_union hP hQ.isPolyhedron
    hP.isPLHomeomorphOn_id hG hfg hinter
  exact ⟨H, hH, hHP⟩

end DifferentialGeometry.Topology.PiecewiseLinear
