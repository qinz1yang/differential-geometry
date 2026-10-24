import DifferentialGeometry.Analysis.Calculus.Interpolation.RadialContraction
import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates
import DifferentialGeometry.Topology.Manifold.Diffeomorph.VerticalCompression

set_option autoImplicit false
noncomputable section

open Set Function Manifold Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem exists_supported_cylinder_compression {r R ε : ℝ}
    (hr : 0 < r) (hrR : r < R) (hε : 0 < ε) :
    ∃ C : SphereCylinder ≃ₘ⟮SphereCylinderModel, SphereCylinderModel⟯ SphereCylinder,
      (∀ p : SphereCylinder, |p.2| ≤ r → |(C p).2| < ε) ∧
      ∃ K : Set SphereCylinder, IsCompact K ∧ K ⊆ univ ×ˢ Ioo (-R) R ∧
        EqOn C id Kᶜ ∧ EqOn C.symm id Kᶜ := by
  simpa only [SphereCylinder, SphereCylinderModel] using
    (DifferentialGeometry.Topology.Manifold.exists_supported_vertical_compression
      (J := 𝓡 2) (N := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) hr hrR hε)

end DifferentialGeometry.Topology.Manifold
