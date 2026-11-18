module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold

namespace DifferentialGeometry.Topology

theorem isInteriorPoint_torus_prod_Icc {ℓ : ℝ} [Fact (0 < ℓ)] (p : Torus) {r : Icc (0 : ℝ) ℓ}
    (h0 : 0 < r.1) (h1 : r.1 < ℓ) : (torusModel.prod (𝓡∂ 1)).IsInteriorPoint (p, r) := by
  change (p, r) ∈ (torusModel.prod (𝓡∂ 1)).interior (Torus × Icc (0 : ℝ) ℓ)
  rw [ModelWithCorners.interior_prod]
  exact ⟨BoundarylessManifold.isInteriorPoint, Icc_isInteriorPoint_interior ⟨h0, h1⟩⟩

end DifferentialGeometry.Topology
