import DifferentialGeometry.Geometry.Collapse.BoundaryScale.BoundaryRowBindingsIdx
import DifferentialGeometry.Geometry.Collapse.BoundarySequenceAssignment

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

attribute [local instance] BoundaryStandingSequence.conn

def BoundaryStandingSequence.mono_BBS {K : ℕ} {A : ℝ → ℝ} {δ₁ δ₂ : ℝ}
    (S : BoundaryStandingSequence K A δ₁) (h : δ₁ ≤ δ₂) :
    BoundaryStandingSequence K A δ₂ :=
  { S with δ₀_le := S.δ₀_le.trans h }

end DifferentialGeometry.Geometry.Collapse
