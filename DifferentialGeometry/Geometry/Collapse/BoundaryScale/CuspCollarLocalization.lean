module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFirstExit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem NearlyCuspidalBoundary.exists_collar_height_lt_eleven {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 100) {q : W.Carrier}
    (hq : distanceToBoundary W g q ≤ ENNReal.ofReal 10) :
    ∃ i, ∃ x : Topology.Torus, ∃ z₁ : ℝ, 0 ≤ z₁ ∧ z₁ < 11 ∧
      (B.collar i).toFun (x, halfSpaceOneLift z₁) = q := by
  have hs : (10 / 11 : ℝ) < Real.sqrt (1 - δ) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hspos : 0 < Real.sqrt (1 - δ) := lt_trans (by norm_num) hs
  have hlt : 10 / Real.sqrt (1 - δ) < 11 := by
    rw [div_lt_iff₀ hspos]
    linarith
  obtain ⟨i, x, z₁, hz0, hz1, hxq⟩ := B.exists_collar_coordinate (by linarith) (by norm_num)
    (lt_trans hlt (by norm_num [cuspDepth])) hq
  exact ⟨i, x, z₁, hz0, lt_of_le_of_lt hz1 hlt, hxq⟩

end DifferentialGeometry.Geometry.Collapse
