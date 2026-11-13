/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.ClosedBallImage
public import DifferentialGeometry.Topology.PiecewiseLinear.MoiseChain
public import DifferentialGeometry.Topology.PiecewiseLinear.SphereNesting

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

def BicollaredCellComplementConnected : Prop :=
  ∀ C : Set (EuclideanSpace ℝ (Fin 3)),
    IsTopologicalCell 3 C → IsBicollared (frontier C) → IsConnected Cᶜ

theorem bicollared_cell_complement_connected : BicollaredCellComplementConnected := by
  intro C ⟨φ⟩ hbi
  exact isConnected_compl_of_homeomorphClosedBall_of_isBicollared
    (by rw [← Module.finrank_eq_rank']; norm_num) φ hbi

def BicollaredNestedCellsContainPLBall : Prop :=
  ∀ C₁ C₂ : Set (EuclideanSpace ℝ (Fin 3)),
    IsTopologicalCell 3 C₁ → IsTopologicalCell 3 C₂ → C₁ ⊆ interior C₂ →
    IsSphericalShell (closure (C₂ \ C₁)) (frontier C₁) (frontier C₂) →
    IsBicollared (frontier C₂) →
    ∃ C, IsPLBall 3 C ∧ C₁ ⊆ interior C ∧ C ⊆ interior C₂

theorem bicollared_nested_cells_contain_pl_ball_of_spherical_shell (h304 : SphericalShellContainsSeparatingPLSphere) : BicollaredNestedCellsContainPLBall := by
  intro C₁ C₂ ⟨φ₁⟩ ⟨φ₂⟩ _ hshell hbi
  obtain ⟨B, hB, hBX, hsep⟩ := h304 _ _ _ hshell
  have hconn₁ : IsConnected C₁ := by
    have : ConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isConnected_iff_connectedSpace.mp (Metric.isConnected_closedBall (by norm_num))
    rw [← range_closedBallParam φ₁]
    exact isConnected_range (continuous_closedBallParam φ₁)
  obtain ⟨D, hD, -, h₁D, hD₂⟩ := hB.exists_isPLBall_between_of_separates
    (isCompact_of_homeomorphClosedBall φ₁).isClosed
    (isCompact_of_homeomorphClosedBall φ₂) hconn₁
    (bicollared_cell_complement_connected C₂ ⟨φ₂⟩ hbi).isPreconnected hBX hsep
  exact ⟨D, hD, h₁D, hD₂⟩

end DifferentialGeometry.Topology.PiecewiseLinear
