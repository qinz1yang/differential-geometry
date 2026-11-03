/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphApproximation

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

section GeneralDimension

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

def IsPLCellIn (d : ℕ) (S B : Set M) : Prop :=
  ∃ (P : Set (EuclideanSpace ℝ (Fin n))) (r : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → M),
    IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1))) P ∧ IsPLHomeomorphInto n u P ∧
      S = u '' P ∧ B = u '' (r '' stdSimplexBoundary d)

theorem IsPLCellIn.isConnected {d : ℕ} {S B : Set M} (hS : IsPLCellIn (n := n) d S B) :
    IsConnected S := by
  obtain ⟨P, r, v, hr, hv, rfl, -⟩ := hS
  have hP : IsConnected P := by
    have h1 : IsConnected (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1))) :=
      (Convexity.StdSimplex.convex_coordinateSet ℝ _).isConnected
        ⟨_, Convexity.StdSimplex.single_mem_coordinateSet ℝ (0 : Fin (d + 1))⟩
    have h2 := h1.image r hr.isPiecewiseAffineOn.continuousOn
    rwa [hr.bijOn.image_eq] at h2
  exact hP.image v hv.continuousOn

end GeneralDimension

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

def IsPLCellOn (d : ℕ) (S B : Set M) : Prop :=
  ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (r : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → M),
    IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1))) P ∧ IsPLHomeomorphInto 3 u P ∧
      S = u '' P ∧ B = u '' (r '' stdSimplexBoundary d)

theorem IsPLCellOn.isCompact {d : ℕ} {S B : Set M} (hS : IsPLCellOn d S B) : IsCompact S := by
  obtain ⟨P, r, u, hr, hu, hcell, -⟩ := hS
  rw [hcell]
  exact ((IsPLBall.isPolyhedron ⟨r, hr⟩).isCompact).image_of_continuousOn hu.continuousOn

theorem IsPLCellOn.nonempty {d : ℕ} {S B : Set M} (hS : IsPLCellOn d S B) : S.Nonempty := by
  obtain ⟨P, r, u, hr, -, hcell, -⟩ := hS
  rw [hcell]
  exact (IsPLBall.nonempty ⟨r, hr⟩).image u

end DifferentialGeometry.Topology.PiecewiseLinear
