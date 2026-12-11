module

public import DifferentialGeometry.Topology.Embedding.CrossModelHalfSpace
public import DifferentialGeometry.Geometry.Boundary.InteriorCompletion
public import DifferentialGeometry.Topology.Embedding.LocalDiffeomorph
public import DifferentialGeometry.Topology.Handle.Manifold
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Neighborhoods
public import DifferentialGeometry.Topology.Manifold.Embedding.CrossModel

public section

set_option autoImplicit false

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Geometry.Collapse

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

section LocalDiffeomorph

variable {n : ℕ} [NeZero n]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₀]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold I ∞ M] [IsManifold (𝓡∂ n) ∞ N]

end LocalDiffeomorph

section DiskChart

theorem diskChart_shift_ne_zero :
    ((EuclideanSpace.single 0 1 : ℝ¹), (0 : ℝ²)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : ℝ¹ × ℝ² => v.1 0) h
  simp at h1

theorem diskChart_shift_range {v : ℝ¹ × ℝ²} :
    v + ((EuclideanSpace.single 0 1 : ℝ¹), (0 : ℝ²)) ∈ range ((𝓡 1).prod (𝓡∂ 2)) ↔
      v ∈ range ((𝓡 1).prod (𝓡∂ 2)) :=
  prod_shift_range (fun _ => modelWithCornersSelf_shift_range _)

theorem isSmoothEmbedding_comp_diskChart_toHalfSpace {n : ℕ} [NeZero n]
    {N₀ : Type*} [TopologicalSpace N₀] (cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) N₀)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
    [IsManifold (𝓡∂ n) ∞ N] {ι : N₀ → N}
    (hι : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ ι) (hιe : IsEmbedding ι)
    (Φ : ℝ¹ × ClosedCell 2 → N₀)
    (hΦ : IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Φ) :
    IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ n) ∞ (ι ∘ Φ) :=
  DifferentialGeometry.Topology.Manifold.IsSmoothEmbedding.comp_local_diffeomorph_to_half_space _ diskChart_shift_ne_zero
    (fun _ => diskChart_shift_range) hΦ hι hιe

theorem isSmoothEmbedding_comp_diskChart_of_localDiffeomorph {F' G₀ G₁ : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace G₀] [TopologicalSpace G₁]
    {J₀ : ModelWithCorners ℝ F' G₀} {J₁ : ModelWithCorners ℝ F' G₁} [J₀.Boundaryless]
    [J₁.Boundaryless] {N₀ : Type*} [TopologicalSpace N₀] (cs : ChartedSpace G₀ N₀)
    {N : Type*} [TopologicalSpace N] [ChartedSpace G₁ N] [IsManifold J₁ ∞ N] {ι : N₀ → N}
    (hι : IsLocalDiffeomorph J₀ J₁ ∞ ι) (hιe : IsEmbedding ι) (Φ : ℝ¹ × ClosedCell 2 → N₀)
    (hΦ : IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 2)) J₀ ∞ Φ) :
    IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 2)) J₁ ∞ (ι ∘ Φ) :=
  DifferentialGeometry.Topology.Manifold.IsSmoothEmbedding.comp_local_diffeomorph_to_boundaryless
    hΦ hι hιe

end DiskChart

section Production

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup

attribute [local instance] interiorCharted interiorManifold

theorem isSmoothEmbedding_val_comp_diskChart (W : CompactCarrier.{0})
    (Φ : ℝ¹ × ClosedCell 2 → W.pieceInterior ⊤)
    (hΦ : IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 2)) (𝓡 3) ∞ Φ) :
    IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 2)) W.model ∞
      ((Subtype.val : W.pieceInterior ⊤ → W.Carrier) ∘ Φ) := by
  have hloc := Comparison.Volume.BishopGromovBoundaryBuffer.isLocalDiffeomorph_pieceInterior_val W ⊤
  cases W with
  | mk k C o =>
    cases k
    · exact isSmoothEmbedding_comp_diskChart_of_localDiffeomorph (interiorCharted _)
        hloc IsEmbedding.subtypeVal Φ hΦ
    · exact isSmoothEmbedding_comp_diskChart_toHalfSpace (interiorCharted _) hloc
        IsEmbedding.subtypeVal Φ hΦ

end Production

end DifferentialGeometry.Geometry.Boundary
