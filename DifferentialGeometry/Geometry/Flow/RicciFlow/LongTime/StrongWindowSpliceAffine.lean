module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongWindowSpliceCyl
public import DifferentialGeometry.Geometry.Neck.CylinderAffine

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section AffineInto

variable {ε δ u lam : ℝ} {hlam : lam ≠ 0} {W : TopologicalSpace.Opens (neckBuffer δ)}
  {hW : ∀ z : spatialNeckBuffer ε, ∃ h : cylinderAxialAffine u lam hlam z.val ∈ neckBuffer δ,
    (⟨cylinderAxialAffine u lam hlam z.val, h⟩ : neckBuffer δ) ∈ W}

theorem localPull_affine_cylFam {κ v : ℝ} (hκ : 0 < κ) (hv : v < 1)
    (hσ : 1 - κ * (1 - v) < 1) (hc : 0 < κ * lam ^ 2) :
    localPullMetric (scaleMetric κ hκ
        (((cylFam v).restrictOpen (neckBuffer δ)).restrictOpen W))
        (cylinderAxialAffineInto ε δ u lam hlam W hW) cylinderAxialAffineInto_isLocalDiffeomorph =
      (cyl2 (1 - κ * (1 - v)) (κ * lam ^ 2)).restrictOpen (spatialNeckBuffer ε) := by
  have hline (t p q : ℝ) : DifferentialGeometry.Geometry.Metric.lineMetric.inner t p q = p * q := by
    first
    | rfl
    | exact mul_comm q p
  have hs : sphereScale v = 2 * (1 - v) := ite_eq_left hv
  have hcyl : cyl2 (1 - κ * (1 - v)) (κ * lam ^ 2) =
      (scaleMetric κ hκ (scaleMetric (sphereScale v) (sphereScale_pos v)
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))).prod
        (scaleMetric (κ * lam ^ 2) hc DifferentialGeometry.Geometry.Metric.lineMetric) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x a b
    refine (cyl2_inner hσ hc x a b).trans (Eq.trans ?_
      (SmoothRiemannianMetric.prod_inner _ _ x a b).symm)
    change 2 * (1 - (1 - κ * (1 - v))) *
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x.1 a.1 b.1 +
          κ * lam ^ 2 * (a.2 * b.2) =
      κ * (sphereScale v * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x.1 a.1 b.1) +
        κ * lam ^ 2 * DifferentialGeometry.Geometry.Metric.lineMetric.inner x.2 a.2 b.2
    rw [hs, hline]
    ring
  rw [hcyl]
  exact localPull_affine_cylinderMetric (scaleMetric (sphereScale v) (sphereScale_pos v)
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))) hκ

end AffineInto

end DifferentialGeometry.RicciFlow.Surgery.Topology
