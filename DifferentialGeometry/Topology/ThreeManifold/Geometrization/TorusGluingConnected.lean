module

public import Mathlib.Topology.Connected.Basic
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

noncomputable section

open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology.ThreeManifold

theorem isPreconnected_signedCollarSource : IsPreconnected signedCollarSource := by
  have h : signedCollarSource = (univ : Set Torus) ×ˢ Ioo (-1 : ℝ) 1 := by
    ext p
    simp [signedCollarSource]
  rw [h]
  exact isPreconnected_univ.prod isPreconnected_Ioo

end DifferentialGeometry.Topology.ThreeManifold
