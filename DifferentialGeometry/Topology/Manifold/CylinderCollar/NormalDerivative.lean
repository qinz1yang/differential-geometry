module

public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates
public import DifferentialGeometry.Topology.Manifold.Collar.UniformWidth
import all DifferentialGeometry.Topology.Diffeomorph.Collar

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Manifold Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold




private theorem cylinderAxialDerivative_continuousOn
    (A : PartialDiffeomorph SphereCylinderModel SphereCylinderModel SphereCylinder SphereCylinder ∞) :
    ContinuousOn (fun q : SphereCylinder => deriv (fun t => (A (q.1, t)).2) q.2) A.source := by
  exact (contMDiffOn_deriv_snd A.open_source
    (contMDiff_snd.comp_contMDiffOn A.contMDiffOn_toFun)).continuousOn

theorem exists_uniform_cylinder_width_of_positive_axial_derivative
    (A : PartialDiffeomorph SphereCylinderModel SphereCylinderModel SphereCylinder SphereCylinder ∞)
    (hsource : ∀ p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), (p, 0) ∈ A.source)
    (hzero : ∀ p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), (A (p, 0)).2 = 0)
    (hpos : ∀ p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), 0 < deriv (fun t => (A (p, t)).2) 0)
    (l u : ℝ) (hl : l < 0) (hu : 0 < u) :
    ∃ R : ℝ, 0 < R ∧ R < min (-l) u ∧
      (univ ×ˢ Icc (-R) R ⊆ A.source) ∧
      (∀ q ∈ univ ×ˢ Icc (-R) R, A q ∈ univ ×ˢ Ioo l u) ∧
      ∀ q ∈ univ ×ˢ Ioo (-R) R, q.2 ≤ 0 → (A q).2 ≤ 0 := by
  obtain ⟨R, hR, hRband, hRs, hRi, hRside, -⟩ :=
    exists_uniform_vertical_width_of_pos_axial_derivative A hsource hzero hpos l u hl hu
  exact ⟨R, hR, hRband, hRs, hRi, hRside⟩

end DifferentialGeometry.Topology.Manifold
