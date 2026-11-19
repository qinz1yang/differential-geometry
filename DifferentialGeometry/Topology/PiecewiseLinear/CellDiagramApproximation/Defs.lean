/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphApproximation
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

structure CellDiagramData (M₁ M₂ : Type u) where
  Λ : Type u
  dim : Λ → ℕ
  face : Λ → Set Λ
  P : Λ → Set (EuclideanSpace ℝ (Fin 3))
  Q : Λ → Set (EuclideanSpace ℝ (Fin 3))
  r : (l : Λ) → (Fin (dim l + 1) → ℝ) → EuclideanSpace ℝ (Fin 3)
  s : (l : Λ) → (Fin (dim l + 1) → ℝ) → EuclideanSpace ℝ (Fin 3)
  u : Λ → EuclideanSpace ℝ (Fin 3) → M₁
  v : Λ → EuclideanSpace ℝ (Fin 3) → M₂
  sourceCell : Λ → Set M₁
  targetCell : Λ → Set M₂
  carrier : Λ → Set M₂

namespace CellDiagramData

variable {M₁ M₂ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]

abbrev dimLeThree (d : CellDiagramData M₁ M₂) : Prop :=
  ∀ l, d.dim l ≤ 3

abbrev sourceChartPL (d : CellDiagramData M₁ M₂) : Prop :=
  ∀ l, IsPLHomeomorphOn (d.r l) (Convexity.StdSimplex.coordinateSet ℝ (Fin (d.dim l + 1)))
    (d.P l)

abbrev targetChartPL (d : CellDiagramData M₁ M₂) : Prop :=
  ∀ l, IsPLHomeomorphOn (d.s l) (Convexity.StdSimplex.coordinateSet ℝ (Fin (d.dim l + 1)))
    (d.Q l)

abbrev sourceEmbeddingPL (d : CellDiagramData M₁ M₂) : Prop :=
  ∀ l, IsPLHomeomorphInto 3 (d.u l) (d.P l)

abbrev targetEmbeddingPL (d : CellDiagramData M₁ M₂) : Prop :=
  ∀ l, IsPLHomeomorphInto 3 (d.v l) (d.Q l)

abbrev sourceCellImage (d : CellDiagramData M₁ M₂) : Prop :=
  ∀ l, d.sourceCell l = d.u l '' d.P l

abbrev targetCellImage (d : CellDiagramData M₁ M₂) : Prop :=
  ∀ l, d.targetCell l = d.v l '' d.Q l

abbrev faceDimDecreasing (d : CellDiagramData M₁ M₂) : Prop :=
  ∀ l m, m ∈ d.face l → m = l ∨ d.dim m < d.dim l

abbrev sourceBoundaryImage (d : CellDiagramData M₁ M₂) : Prop :=
  ∀ l, d.u l '' (d.r l '' stdSimplexBoundary (d.dim l)) = ⋃ m ∈ d.face l \ {l}, d.sourceCell m

abbrev targetBoundaryImage (d : CellDiagramData M₁ M₂) : Prop :=
  ∀ l, d.v l '' (d.s l '' stdSimplexBoundary (d.dim l)) = ⋃ m ∈ d.face l \ {l}, d.targetCell m

abbrev sourceCellInter (d : CellDiagramData M₁ M₂) : Prop :=
  ∀ l m, d.sourceCell l ∩ d.sourceCell m = ⋃ k ∈ d.face l ∩ d.face m, d.sourceCell k

abbrev targetCellInter (d : CellDiagramData M₁ M₂) : Prop :=
  ∀ l m, d.targetCell l ∩ d.targetCell m = ⋃ k ∈ d.face l ∩ d.face m, d.targetCell k

abbrev sourceLocallyFinite (d : CellDiagramData M₁ M₂) : Prop :=
  ∀ x ∈ ⋃ l, d.sourceCell l, ∃ W ∈ 𝓝 x, {l | (d.sourceCell l ∩ W).Nonempty}.Finite

abbrev targetLocallyFinite (d : CellDiagramData M₁ M₂) : Prop :=
  ∀ y ∈ ⋃ l, d.targetCell l, ∃ W ∈ 𝓝 y, {l | (d.targetCell l ∩ W).Nonempty}.Finite

abbrev sourceUnionEq (d : CellDiagramData M₁ M₂) (U : Set M₁) : Prop :=
  ⋃ l, d.sourceCell l = U

abbrev imagesSubsetCarrier (d : CellDiagramData M₁ M₂) (h : M₁ → M₂) : Prop :=
  ∀ l, h '' d.sourceCell l ∪ d.targetCell l ⊆ d.carrier l

abbrev carrierDiameterLt (d : CellDiagramData M₁ M₂) (η : M₁ → ℝ) : Prop :=
  ∀ l, ∀ x ∈ d.sourceCell l, ∀ y ∈ d.carrier l, ∀ z ∈ d.carrier l, dist y z < η x

end CellDiagramData

end DifferentialGeometry.Topology.PiecewiseLinear
