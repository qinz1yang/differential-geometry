import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspHeightDifferential
import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspHeightOnePoint

set_option autoImplicit false

noncomputable section

open Set Function DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {δ : ℝ} {X : Set W.Carrier}

theorem CuspEmbedding.mfderiv_height_invFunOn_ne_zero (e : CuspEmbedding W g K δ X)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) :
    mfderiv W.model 𝓘(ℝ, ℝ) (fun y => (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p) ≠ 0 := by
  intro h
  obtain ⟨u, hu, -⟩ := e.exists_mfderiv_height_invFunOn_eq_one hp
  rw [h] at hu
  have hu' : (0 : ℝ) = 1 := hu
  exact absurd hu' (by norm_num)

theorem NearlyCuspidalBoundary.boundary_clause_of_negative_height_one
    (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 100)
    (hneg : ∀ (i : Fin B.count) (x : Topology.Torus)
      (u w : TangentSpace W.model ((B.collar i).toFun (x, halfSpaceOneLift 1))),
      metricRm04StandardAt g ((B.collar i).toFun (x, halfSpaceOneLift 1)) u w w u ≤
        -(1 / 8) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2)) :
    ConnectedSpace W.Carrier → ∀ p, distanceToBoundary W g p < ⊤ ∧
      curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3 := fun _ p =>
  ⟨B.distanceToBoundary_lt_top p, B.curvatureRadius_le_distanceToBoundary_add_three hδ hneg p⟩

end DifferentialGeometry.Geometry.Collapse
