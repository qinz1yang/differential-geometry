module

public import DifferentialGeometry.Geometry.Collapse.CuspBoundary.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def CollarNegativePlane (K : ℕ) : Prop :=
  ∀ (W : CompactCarrier.{u}) (h : SmoothRiemannianMetric W.model W.Carrier)
    (_ : NearlyCuspidalBoundary W h (K + 4) (1 / 10000)) (p : W.Carrier),
    ENNReal.ofReal 10 < distanceToBoundary W h p → distanceToBoundary W h p < ⊤ →
    ∀ η : ℝ, 0 < η → ∃ q ∈ W.model.interior W.Carrier,
      riemannianEDistOf h p q ≤ ENNReal.ofReal ((distanceToBoundary W h p).toReal - 1 + η) ∧
        ¬ SectionalBoundedBelowAt h q (-(1 / 81 : ℝ))

end DifferentialGeometry.RicciFlow.LongTime
