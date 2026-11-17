module

public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
public import DifferentialGeometry.Topology.Attachment.Defs
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.Manifold.Embedding.CrossModel
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Topology.Manifold.ProductSectionEmbedding
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingCompositionBoundarySource
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem isSmoothEmbedding_const_prodMk_zero :
    IsSmoothEmbedding (𝓡∂ 2) ((𝓡 1).prod (𝓡∂ 2)) ∞
      (fun z : ClosedCell 2 => ((0 : ℝ¹), z)) :=
  isSmoothEmbedding_const_prodMk_of_centered_chart (0 : ℝ¹) (chartAt ℝ¹ (0 : ℝ¹))
    (mem_chart_source ℝ¹ (0 : ℝ¹)) (IsManifold.chart_mem_maximalAtlas (0 : ℝ¹)) (by simp)

theorem isSmoothEmbedding_slice_of_isSmoothEmbedding_prod
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {φ : ℝ¹ × ClosedCell 2 → N}
    (hφ : IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 2)) I ∞ φ) :
    IsSmoothEmbedding (𝓡∂ 2) I ∞ (fun z : ClosedCell 2 => φ (0, z)) :=
  Manifold.IsSmoothEmbedding.comp_of_smoothBoundary
    (I := (𝓡∂ 2)) (J := (𝓡 1).prod (𝓡∂ 2)) (J' := I)
    (g := φ) (f := fun z : ClosedCell 2 => ((0 : ℝ¹), z))
    hφ (isSmoothEmbedding_const_prodMk_zero :
      IsSmoothEmbedding (𝓡∂ 2) ((𝓡 1).prod (𝓡∂ 2)) ∞
        (fun z : ClosedCell 2 => ((0 : ℝ¹), z)))

theorem isSmoothEmbedding_slice_of_isSmoothEmbedding_prod_halfSpace
    {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
    {φ : ℝ¹ × ClosedCell 2 → N}
    (hφ : IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ n) ∞ φ)
    (hr : range φ ⊆ (𝓡∂ n).interior N) :
    IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ n) ∞ (fun z : ClosedCell 2 => φ (0, z)) := by
  let U : TopologicalSpace.Opens N :=
    DifferentialGeometry.Manifold.intrinsicInterior (𝓡∂ n) ∞ (by simp)
  let Φ₀ : ℝ¹ × ClosedCell 2 → U := fun p => ⟨φ p, hr (mem_range_self p)⟩
  have hopen : IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ n) ∞ Φ₀ :=
    isSmoothEmbedding_intoOpen _ _ U Φ₀ hφ
  let := DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ n) ∞ (M := U)
  have := DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ n) ∞ (M := U)
  let e : Diffeomorph (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) U U ∞ :=
    DifferentialGeometry.Manifold.interiorAtlasDiffeomorph (𝓡∂ n) ∞ (M := U)
  have hΦ : IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (e ∘ Φ₀) :=
    hopen.diffeomorph_comp_fromHalfSpace e
  have hslice : IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      ((e ∘ Φ₀) ∘ fun z : ClosedCell 2 => ((0 : ℝ¹), z)) :=
    isSmoothEmbedding_slice_of_isSmoothEmbedding_prod hΦ
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞
      (Subtype.val : U → N) :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val (I := 𝓡∂ n) U)
      e.symm.isLocalDiffeomorph
  have hfinal : IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ n) ∞
      ((Subtype.val : U → N) ∘ (e.symm ∘ ((e ∘ Φ₀) ∘ fun z : ClosedCell 2 =>
        ((0 : ℝ¹), z)))) :=
    IsSmoothEmbedding.comp_local_diffeomorph_to_half_space (halfSpaceBoundaryShift 0)
      (halfSpaceBoundaryShift_ne_zero 0) (fun _ => halfSpaceBoundaryShift_range (d := 0))
      hslice hloc IsEmbedding.subtypeVal
  convert hfinal using 1
  funext z
  rfl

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
    isSmoothEmbedding_intoOpen _ _ U Φ₀ hφ
  have hΦ : IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ³) ∞ (e ∘ Φ₀) :=
    hopen.diffeomorph_comp_fromHalfSpace e
  have hslice : IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, ℝ³) ∞ ((e ∘ Φ₀) ∘ fun z : ClosedCell 2 =>
      ((0 : ℝ¹), z)) :=
    isSmoothEmbedding_slice_of_isSmoothEmbedding_prod hΦ
  have hfinal : IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ (ι ∘ ((e ∘ Φ₀) ∘ fun z : ClosedCell 2 =>
      ((0 : ℝ¹), z))) :=
    IsSmoothEmbedding.comp_local_diffeomorph_to_half_space (halfSpaceBoundaryShift 0)
      (halfSpaceBoundaryShift_ne_zero 0) (fun _ => halfSpaceBoundaryShift_range (d := 0))
      hslice hι hιe
  convert hfinal using 1
  funext z
  exact (hιU (Φ₀ (0, z))).symm

end DifferentialGeometry.Topology.Manifold
