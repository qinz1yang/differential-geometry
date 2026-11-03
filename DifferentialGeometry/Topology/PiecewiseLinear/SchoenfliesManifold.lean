/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ChartBallFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSchoenflies
public import DifferentialGeometry.Topology.PiecewiseLinear.ChartComplexPiece

@[expose] public section

open Set
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [HasGroupoid X (plGroupoid 3)]

theorem exists_isPolyhedralBall_of_isPolyhedralSphere_in_chart
    {S : Set X} (hS : IsPolyhedralSphere (n := 3) 2 S)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) X) (hconv : Convex ℝ e.target) (hSe : S ⊆ e.source) :
    ∃ C : Set X, IsPolyhedralBall (n := 3) 3 C ∧ frontier C = S ∧ C ⊆ e.source := by
  obtain ⟨B, hB, hfront, hBt⟩ := exists_hasPushProperty_subset_of_isSimplyEmbedded
    (hS.isPLSphere_chart_image e he hSe).isSimplyEmbedded hconv e.open_target
    (fun _ ⟨x, hx, hxa⟩ => hxa ▸ e.map_source (hSe hx))
  exact ⟨e.symm '' B, isPolyhedralBall_chart_symm_image e he hB.1 hBt,
    (frontier_chart_symm_image_of_isPLBall e he hB.1 hBt).trans
      ((congrArg (fun t => e.symm '' t) hfront).trans (e.symm_image_image_of_subset_source hSe)),
    fun _ ⟨x, hx, hxa⟩ => hxa ▸ e.map_target (hBt hx)⟩

theorem exists_isPolyhedralBall_of_isPolyhedralSphere_in_openStar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 3 K)
    {p : E} (hp : {p} ∈ K.faces) :
    letI := combinatorialChartedSpace K hK
    ∀ {S : Set K.space}, IsPolyhedralSphere (n := 3) 2 S → S ⊆ Subtype.val ⁻¹' openStar K p →
      ∃ C : Set K.space, IsPolyhedralBall (n := 3) 3 C ∧ frontier C = S ∧
        C ⊆ Subtype.val ⁻¹' openStar K p := by
  let _ := combinatorialChartedSpace K hK
  let _ := combinatorialChartedSpace_hasGroupoid K hK
  exact fun {S} hS hSe =>
    exists_isPolyhedralBall_of_isPolyhedralSphere_in_chart hS
      (vertexChart K hp (hK.isPLSphere_link hp)) ⟨⟨p, hp⟩, rfl⟩ (convex_stdTarget 2) hSe

end DifferentialGeometry.Topology.PiecewiseLinear
