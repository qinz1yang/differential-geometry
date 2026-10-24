/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import DifferentialGeometry.Topology.Connected.Frontier
import DifferentialGeometry.Topology.Connected.FrontierLevel

open Set Topology

namespace DifferentialGeometry.Topology

theorem continuous_cylinder_frontier_sides
    {Y X : Type*} [TopologicalSpace Y] [ConnectedSpace Y] [TopologicalSpace X]
    {f : Y × Icc (0 : ℝ) 1 → X} (hf : Continuous f) {D : Set X} (hD : IsClosed D)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hfront : ∀ p, f p ∈ frontier D ↔ (p.2 : ℝ) = t)
    (hin : ∃ p, f p ∈ interior D) (hout : ∃ p, f p ∉ D) :
    ((∀ p, f p ∈ interior D ↔ (p.2 : ℝ) < t) ∧
      (∀ p, f p ∈ D ↔ (p.2 : ℝ) ≤ t)) ∨
    ((∀ p, f p ∈ interior D ↔ t < (p.2 : ℝ)) ∧
      ∀ p, f p ∈ D ↔ t ≤ (p.2 : ℝ)) := by
  exact frontier_eq_level_sides isPreconnected_Icc (by rwa [interior_Icc]) hf hD hfront hin hout

theorem isConnected_range_inter_and_sdiff_of_frontier_level
    {Y X : Type*} [TopologicalSpace Y] [ConnectedSpace Y] [TopologicalSpace X]
    {f : Y × Icc (0 : ℝ) 1 → X} (hf : Continuous f) {D : Set X} (hD : IsClosed D)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hfront : ∀ p, f p ∈ frontier D ↔ (p.2 : ℝ) = t)
    (hin : ∃ p, f p ∈ interior D) (hout : ∃ p, f p ∉ D) :
    IsConnected (range f ∩ D) ∧ IsConnected (range f \ D) := by
  exact isConnected_inter_and_sdiff_of_frontier_level isPreconnected_Icc
    (by rwa [interior_Icc]) hf hD hfront hin hout

end DifferentialGeometry.Topology
