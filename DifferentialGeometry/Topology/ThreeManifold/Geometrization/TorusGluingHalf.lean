module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing
public import DifferentialGeometry.Topology.Manifold.Collar.InwardHomotopy

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

theorem clampHalf_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    DifferentialGeometry.Topology.Manifold.collarHalfPoint s = halfSpacePoint s hs :=
  Subtype.ext (PiLp.ext fun j => by rw [Subsingleton.elim j 0]; exact max_eq_left hs)

theorem clampHalf_zero : DifferentialGeometry.Topology.Manifold.collarHalfPoint 0 = halfZero :=
  clampHalf_of_nonneg le_rfl

end DifferentialGeometry.Topology.ThreeManifold
