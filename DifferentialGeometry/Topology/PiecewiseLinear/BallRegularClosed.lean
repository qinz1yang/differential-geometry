/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallInterior
public import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLBall.isConnected_interior_of_finrank {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {P : Set E} (hP : IsPLBall (n + 1) P) :
    IsConnected (interior P) := by
  classical
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall (n + 1) K.space := hKP.symm ▸ hP
  have hKM := hK.isCombinatorialManifoldWithBoundary
  obtain ⟨f, hf⟩ := hK
  have hboundary : f '' stdSimplexBoundary (n + 1) = frontier K.space := by
    rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim K hKM,
      boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K hf,
      simplexBoundary_stdVertices_space]
  have hconn := hf.isConnected_sdiff_image_stdSimplexBoundary
  rw [hboundary, (isPolyhedron_space K).isClosed.frontier_eq,
    sdiff_sdiff_cancel_left interior_subset, hKP] at hconn
  exact hconn

theorem IsPLBall.closure_interior_of_finrank {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {P : Set E} (hP : IsPLBall (n + 1) P) :
    closure (interior P) = P := by
  classical
  obtain ⟨f, hf⟩ := hP
  have hP' : IsPLBall (n + 1) P := ⟨f, hf⟩
  obtain ⟨K, hKfin, hKP⟩ := hP'.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall (n + 1) K.space := hKP.symm ▸ hP'
  have hfK : IsPLHomeomorphOn f
      (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) K.space := hKP.symm ▸ hf
  have hfrK : f '' stdSimplexBoundary (n + 1) = frontier K.space := by
    rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim K
        hK.isCombinatorialManifoldWithBoundary,
      boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K hfK,
      simplexBoundary_stdVertices_space]
  have hfr : f '' stdSimplexBoundary (n + 1) = frontier P := by
    rw [← hKP, hfrK]
  have hclosed : IsClosed P := hP'.isPolyhedron.isClosed
  have hdiff : P \ f '' stdSimplexBoundary (n + 1) = interior P := by
    rw [hfr, hclosed.frontier_eq, sdiff_sdiff_cancel_left interior_subset]
  rw [← hdiff]
  exact hf.closure_sdiff_image_stdSimplexBoundary

end DifferentialGeometry.Topology.PiecewiseLinear
