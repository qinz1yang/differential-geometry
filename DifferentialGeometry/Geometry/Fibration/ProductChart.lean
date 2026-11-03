module

public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingComposition
public import DifferentialGeometry.Topology.Manifold.ProductSectionEmbedding

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Fibration

universe u

theorem isSmoothEmbedding_slice_of_productChart
    {EF EM : Type u} {HF HM F M : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    [CompleteSpace EF] [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
    [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    {φ : EuclideanSpace ℝ (Fin 1) × F → M} (hφ : IsSmoothEmbedding ((𝓡 1).prod IF) IM ∞ φ) :
    IsSmoothEmbedding IF IM ∞ (fun z => φ (0, z)) := by
  have hslice : IsSmoothEmbedding IF ((𝓡 1).prod IF) ∞
      (fun z : F => ((0 : EuclideanSpace ℝ (Fin 1)), z)) :=
    isSmoothEmbedding_const_prodMk_of_centered_chart (I := IF) (J := 𝓡 1)
      (M := F) (N := EuclideanSpace ℝ (Fin 1)) 0
      (chartAt (EuclideanSpace ℝ (Fin 1)) (0 : EuclideanSpace ℝ (Fin 1)))
      (mem_chart_source (EuclideanSpace ℝ (Fin 1)) 0)
      (IsManifold.chart_mem_maximalAtlas (0 : EuclideanSpace ℝ (Fin 1))) (by simp)
  exact hφ.comp hslice (by simp)

end DifferentialGeometry.Geometry.Fibration
