module

public import DifferentialGeometry.Geometry.Collapse.GraphManifold

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem closedCollapseHypotheses_mono_control {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A A' : ℝ → ℝ} {w₀ : ℝ}
    (hAA' : ∀ w, A w ≤ A' w) (h : closedCollapseHypotheses W g K A w₀) :
    closedCollapseHypotheses W g K A' w₀ :=
  ⟨h.1, h.2.1, Riemannian.curvatureDerivativesControlled_mono_control hAA' h.2.2⟩

end DifferentialGeometry.Geometry.Collapse
