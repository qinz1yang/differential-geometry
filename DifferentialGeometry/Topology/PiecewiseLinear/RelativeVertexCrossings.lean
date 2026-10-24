/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow
-/
import DifferentialGeometry.Topology.PiecewiseLinear.IsPLHomeomorphIntoMonoOfIsPLCellOn
import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundarySphere
import DifferentialGeometry.Topology.PiecewiseLinear.VertexSupportedMoves
import DifferentialGeometry.Topology.PiecewiseLinear.SupportedSurfaceGeneralPosition
import DifferentialGeometry.Topology.PiecewiseLinear.RelativeVertex

open Set Topology Function

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [HasGroupoid M₁ (plGroupoid 3)]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  [HasGroupoid M₂ (plGroupoid 3)]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {h : M₁ → M₂} {src : CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : VertexIndex 𝒦 𝒦' → Set M₂}
  {ends : EdgeIndex 𝒦 𝒦' →
    VertexIndex 𝒦 𝒦' × VertexIndex 𝒦 𝒦'}
  {Cp CpBd Cc CcBd Kcore : VertexIndex 𝒦 𝒦' → Set M₁}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : EdgeIndex 𝒦 𝒦' → Set M₁}
  {ε κ : VertexIndex 𝒦 𝒦' → ℝ}
  {G₀ : VertexIndex 𝒦 𝒦' → M₁ → M₂}
  {c : VertexIndex 𝒦 𝒦' → OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}

theorem exists_section34_relative_vertex_crossings
    (hprep : VertexPreparation U 𝒦 𝒦' h src Q ends
      Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hG₀ : ∀ w, IsPLHomeomorphInto 3 (G₀ w) (Cc w))
    (hclose : ∀ w, ∀ x ∈ Cc w, dist (G₀ w x) (h x) < ε w)
    (hc : ∀ w, c w ∈ (plGroupoid 3).maximalAtlas M₂)
    (hchart : ∀ w, G₀ w '' Cc w ⊆ (c w).source) (hκ : ∀ w, 0 < κ w) :
    ∃ G : VertexIndex 𝒦 𝒦' → M₁ → M₂,
      (∀ w, IsPLHomeomorphInto 3 (G w) (Cc w)) ∧
      (∀ w x, dist (G w x) (G₀ w x) < κ w) ∧
      (∀ w, G w '' Cc w ⊆ (c w).source) ∧
      ∀ e, ∀ y ∈ (G (ends e).1 '' CpBd (ends e).1) ∩
          (G (ends e).2 '' CpBd (ends e).2),
        HasPLCrossingAt
          (c (ends e).1 '' ((G (ends e).1 '' CpBd (ends e).1) ∩ (c (ends e).1).source))
          (c (ends e).1 '' ((G (ends e).2 '' CpBd (ends e).2) ∩ (c (ends e).1).source))
          (c (ends e).1 y) :=
  exists_pl_surface_general_position hprep hG₀ hclose hc hchart hκ

end DifferentialGeometry.Topology.PiecewiseLinear
