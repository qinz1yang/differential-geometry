module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeDiskComposition
public import DifferentialGeometry.Topology.Embedding.CrossModelInstances
public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
public import DifferentialGeometry.Topology.Manifold.ProductSectionEmbedding
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingCompositionBoundarySource
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingSlice

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem isSmoothEmbedding_diskSlice :
    IsSmoothEmbedding (𝓡∂ 2) ((𝓡 1).prod (𝓡∂ 2)) ∞ (fun z : ClosedCell 2 => ((0 : ℝ¹), z)) :=
  isSmoothEmbedding_const_prodMk_of_centered_chart (0 : ℝ¹) (chartAt ℝ¹ (0 : ℝ¹))
    (mem_chart_source ℝ¹ (0 : ℝ¹)) (IsManifold.chart_mem_maximalAtlas (0 : ℝ¹)) (by simp)

theorem isSmoothEmbedding_slice_halfSpace {N N₀ : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [TopologicalSpace N₀]
    (cs : ChartedSpace ℝ³ N₀) (hN₀ : IsManifold (𝓡 3) ∞ N₀) (U : TopologicalSpace.Opens N)
    (e : Diffeomorph (𝓡∂ 3) 𝓘(ℝ, ℝ³) U N₀ ∞) (ι : N₀ → N)
    (hι : IsLocalDiffeomorph 𝓘(ℝ, ℝ³) (𝓡∂ 3) ∞ ι) (hιe : IsEmbedding ι)
    (hιU : ∀ x : U, ι (e x) = (x : N)) (φ : ℝ¹ × ClosedCell 2 → N)
    (hφ : IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ φ) (hr : ∀ p, φ p ∈ U) :
    IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ (fun z : ClosedCell 2 => φ (0, z)) := by
  let Φ₀ : ℝ¹ × ClosedCell 2 → U := fun p => ⟨φ p, hr p⟩
  have hopen : IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ Φ₀ :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen _ _ U Φ₀ hφ
  have hΦ : IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ³) ∞ (e ∘ Φ₀) :=
    hopen.diffeomorph_comp_fromHalfSpace e
  have hslice : IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, ℝ³) ∞ ((e ∘ Φ₀) ∘ fun z : ClosedCell 2 =>
      ((0 : ℝ¹), z)) :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_slice_of_isSmoothEmbedding_prod hΦ
  have hfinal : IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ (ι ∘ ((e ∘ Φ₀) ∘ fun z : ClosedCell 2 =>
      ((0 : ℝ¹), z))) :=
    DifferentialGeometry.Topology.Manifold.IsSmoothEmbedding.comp_local_diffeomorph_to_half_space
      (halfSpaceBoundaryShift 0) halfSpaceBoundaryShift_two.1 halfSpaceBoundaryShift_two.2
      hslice hι hιe
  convert hfinal using 1
  funext z
  exact (hιU (Φ₀ (0, z))).symm

section Carrier

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup

attribute [local instance] interiorCharted interiorManifold

theorem isSmoothEmbedding_slice_of_interior (W : CompactCarrier.{0})
    (φ : ℝ¹ × ClosedCell 2 → W.Carrier)
    (hφ : IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 2)) W.model ∞ φ)
    (hr : range φ ⊆ (W.interior : Set W.Carrier)) :
    IsSmoothEmbedding (𝓡∂ 2) W.model ∞ (fun z : ClosedCell 2 => φ (0, z)) := by
  have hr' : ∀ p, φ p ∈ (W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) := fun p =>
    ⟨trivial, hr (mem_range_self p)⟩
  have hloc := isLocalDiffeomorph_pieceInterior_val W ⊤
  obtain ⟨D, hD⟩ : ∃ D : (W.pieceInterior ⊤) ≃ₘ⟮W.model, 𝓡 3⟯ (W.pieceInterior ⊤),
      ∀ x, D x = x :=
    ⟨DifferentialGeometry.Manifold.interiorAtlasDiffeomorph W.model ∞, fun _ => rfl⟩
  cases W with
  | mk k C o =>
    cases k
    · exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_slice_of_isSmoothEmbedding_prod hφ
    · exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_slice_of_isSmoothEmbedding_prod_halfSpace
        hφ hr

end Carrier

end DifferentialGeometry.Geometry.Collapse
