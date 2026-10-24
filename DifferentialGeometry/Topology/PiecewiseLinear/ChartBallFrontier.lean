/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.ChartComplexPiece
import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralBallTopology
import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images
import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronIn

open Set
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X] [HasGroupoid X (plGroupoid (n + 1))]

theorem frontier_chart_symm_image_of_isPLBall
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (n + 1))))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) X)
    {C : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hC : IsPLBall (n + 1) C) (hCe : C ⊆ e.target) :
    frontier (e.symm '' C) = e.symm '' frontier C := by
  have _ : e ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) X := he
  have _ : HasGroupoid X (plGroupoid (n + 1)) := inferInstance
  have hCclosed : IsClosed C := hC.isPolyhedron.isClosed
  have hCcompact : IsCompact C := hC.isPolyhedron.isCompact
  have himageCompact : IsCompact (e.symm '' C) :=
    hCcompact.image_of_continuousOn (e.continuousOn_symm.mono hCe)
  exact (OpenPartialHomeomorph.image_frontier_of_subset_source e.symm hCe hCclosed
    himageCompact.isClosed).symm

theorem IsPolyhedralBall.image_frontier_chart
    {C : Set X} (hC : IsPolyhedralBall (n := n + 1) (n + 1) C)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (n + 1))))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) X) (hCe : C ⊆ e.source) :
    e '' frontier C = frontier (e '' C) := by
  have hCt : e '' C ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hCe hx)
  have hball := hC.isPLBall_chart_image e he hCe
  have hfront := frontier_chart_symm_image_of_isPLBall e he hball hCt
  have hback : e.symm '' (e '' C) = C := e.symm_image_image_of_subset_source hCe
  rw [hback] at hfront
  rw [hfront]
  exact e.image_symm_image_of_subset_target (hball.isPolyhedron.isClosed.frontier_subset.trans hCt)

end DifferentialGeometry.Topology.PiecewiseLinear
