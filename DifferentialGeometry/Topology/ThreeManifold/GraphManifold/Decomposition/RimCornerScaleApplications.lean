module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimCornerScale
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Adapted
public import DifferentialGeometry.Topology.Manifold.ChartRadius

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem Rows.exists_cornerScale_safe (Rw : Rows W E)
    (safe : SafeNeighbourhoods Rw) (e : Rw.edge.EdgeEnd) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∀ v : ℝ × ℝ, |v.1| ≤ 3 → |v.2| ≤ 3 →
      l • v ∈ (Rw.labelledTubes.chart e).target ∧
        (Rw.labelledTubes.chart e).toPartialEquiv.symm (l • v) ∈ safe.cornerBase e := by
  have hsrc : Rw.junctions.rimBase e.1 ∈ (Rw.labelledTubes.chart e).source := by
    rw [Rw.labelledTubes.chart_source e]
    exact Rw.labelledTubes.rimBase_mem e
  have hc0 : Rw.labelledTubes.chart e (Rw.junctions.rimBase e.1) = 0 :=
    Rw.labelledTubes.chart_center e
  exact DifferentialGeometry.Topology.Manifold.exists_cornerScale
    (Rw.labelledTubes.chart e) hsrc hc0 (safe.cornerBase e).isOpen
    (safe.rimBase_mem e) zero_lt_three

theorem Rows.exists_scaledCornerChart (Rw : Rows W E)
    (safe : SafeNeighbourhoods Rw) (e : Rw.edge.EdgeEnd) :
    ∃ (l : ℝ) (hl : 0 < l) (hbox : ∀ v ∈ rimBox 3, l • v ∈ (Rw.labelledTubes.chart e).target),
      (scaledChart (Rw.labelledTubes.chart e) l 3 hl hbox).source = rimBox 3 ∧
      ∀ v ∈ rimBox 3,
        Rw.labelledTubes.chart e (scaledChart (Rw.labelledTubes.chart e) l 3 hl hbox v) =
            l • v ∧
          scaledChart (Rw.labelledTubes.chart e) l 3 hl hbox v ∈ safe.cornerBase e := by
  obtain ⟨l₀, hl₀, h⟩ := Rw.exists_cornerScale_safe safe e
  have hbox : ∀ v ∈ rimBox 3, l₀ • v ∈ (Rw.labelledTubes.chart e).target :=
    fun v hv => (h l₀ hl₀ le_rfl v hv.1.le hv.2.le).1
  exact ⟨l₀, hl₀, hbox, rfl, fun v hv =>
    ⟨chart_scaledChart _ l₀ 3 hl₀ hbox hv, (h l₀ hl₀ le_rfl v hv.1.le hv.2.le).2⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
