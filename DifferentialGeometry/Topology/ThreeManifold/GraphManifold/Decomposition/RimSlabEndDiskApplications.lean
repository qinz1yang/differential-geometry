module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimAxialCoordinateApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimSlabEndDisk

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance diskChartsSEDA : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothSEDA : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

variable {W : CompactCarrier.{u}}

theorem EdgeComponentModels.exists_slabPolarEndDisk {P : EdgeBundle W}
    (M : EdgeComponentModels P) (i : Fin M.intervalCount) :
    ∃ (V : Set P.Base) (hV : IsOpen V) (φ : P.Base → ℝ),
      (∀ t, φ (M.intervalBase i t) = t) ∧
      let _ := DifferentialGeometry.Manifold.interiorChartedSpace W.model ∞
        (M := W.pieceInterior (edgeSlab P V hV))
      ∃ δ : ℝ, 0 < δ ∧ ∃ D : ClosedCell 2 → W.pieceInterior (edgeSlab P V hV),
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ D ∧ Injective D ∧
        (∀ w, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) D w)) ∧
        (∀ w : ClosedCell 2, 1 - δ < ‖(w : EuclideanSpace ℝ (Fin 2))‖ →
          P.height (edgeSlabIncl P V hV (D w)) =
            P.level + (‖(w : EuclideanSpace ℝ (Fin 2))‖ - 1)) ∧
        ∀ w : ClosedCell 2, P.height (edgeSlabIncl P V hV (D w)) = P.level →
          ‖(w : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  obtain ⟨V, φ, ε, h⟩ := M.exists_intervalBase_twoSidedCoordinate i
  have hV := h.1
  have hrange := h.2.2.1
  have hφ := h.2.2.2.1
  have hφβ := h.2.2.2.2.1
  have hφinj := h.2.2.2.2.2.1
  have hφs := h.2.2.2.2.2.2.1
  refine ⟨V, hV, φ, hφβ, ?_⟩
  intro _
  obtain ⟨δ, hδ0, -, D, h₂⟩ :=
    edgeSlab_polarEndDisk M i hV hφ hφs hφinj hφβ hrange one_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
  have hD := h₂.1
  have hDinj := h₂.2.1
  have hDimm := h₂.2.2.1
  have hpol := h₂.2.2.2.2.2.1
  have hrim := h₂.2.2.2.2.2.2.1
  refine ⟨δ, hδ0, D, hD, hDinj, hDimm, fun w hw => ?_, hrim⟩
  rw [hpol w hw, one_mul]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
