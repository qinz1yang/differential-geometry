/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronIn
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPolyhedralPieceTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSchoenflies

@[expose] public section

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

section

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

end
