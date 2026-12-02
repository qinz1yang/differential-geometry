module

public import DifferentialGeometry.Geometry.Curvature.PositiveStability
public import DifferentialGeometry.Geometry.Neck.StandardCap.InsertionNorm
public import DifferentialGeometry.Geometry.Neck.StandardCapCurvature
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.Geometry.Coordinates

set_option autoImplicit false
noncomputable section
open Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck.StandardCap
open DifferentialGeometry.RicciFlow.StandardCap
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Neck.StandardCap

abbrev InsertionCurvature.E3 := EuclideanSpace ℝ (Fin 3)

theorem exists_insertedMetric_core_sectionalCurvature_pos (A : ℝ) (hA : 0 < A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (B : ℝ) (hAB : 2 * A < B) (η : ℝ) (hη : 0 < η)
      (h : SmoothRiemannianMetric Geometry.Neck.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B)),
      metricDerivENormSupOn
          {q : DifferentialGeometry.Geometry.Neck.openCylinder B | q.val.2 ∈ Icc (-2 * A) (-A)} 2
          h ((roundCylinderMetric (E := InsertionCurvature.E3) (n := 2)).restrictOpen
            (DifferentialGeometry.Geometry.Neck.openCylinder B))
          ((roundCylinderMetric (E := InsertionCurvature.E3) (n := 2)).restrictOpen
            (DifferentialGeometry.Geometry.Neck.openCylinder B)) + ENNReal.ofReal |η - 1| < ENNReal.ofReal δ →
      ∀ x : Geometry.Neck.insertionBall B, ‖(x : InsertionCurvature.E3)‖ ≤ conformalRadius (-A) →
        ∀ u v : TangentSpace (𝓡 3) x,
        (Geometry.Neck.insertedMetric hA hAB hη h).inner x u u * (Geometry.Neck.insertedMetric hA hAB hη h).inner x v v -
          (Geometry.Neck.insertedMetric hA hAB hη h).inner x u v ^ 2 ≠ 0 →
        0 < sectionalCurvature (Geometry.Neck.insertedMetric hA hAB hη h) x u v := by
  have hK : IsCompact {x : InsertionCurvature.E3 | ‖x‖ ≤ conformalRadius (-A)} := by
    simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : InsertionCurvature.E3) (conformalRadius (-A))
  have hpos : ∀ x ∈ {x : InsertionCurvature.E3 | ‖x‖ ≤ conformalRadius (-A)},
      ∀ u v : TangentSpace (𝓡 3) x,
      Geometry.Neck.StandardCap.metric.inner x u u * Geometry.Neck.StandardCap.metric.inner x v v - Geometry.Neck.StandardCap.metric.inner x u v ^ 2 ≠ 0 →
      0 < sectionalCurvature Geometry.Neck.StandardCap.metric x u v := by
    intro x hx u v hplane
    have hr : conformalRadius (-A) < transitionEnd := by
      simpa only [conformalRadius_zero] using strictMono_conformalRadius (neg_neg_of_pos hA)
    exact Geometry.Neck.StandardCap.sectionalCurvature_pos (lt_of_le_of_lt hx hr) u v hplane
  obtain ⟨ε, hε, hstable⟩ := exists_pos_sectionalCurvature_of_small_metricDerivENormSupOn Geometry.Neck.StandardCap.metric hK hpos
  obtain ⟨C, hC, hnorm⟩ := exists_insertedMetric_core_error_bound A hA 2
  refine ⟨ε / C, div_pos hε hC, ?_⟩
  intro B hAB η hη h hsmall x hx u v hplane
  apply hstable (Geometry.Neck.insertionBall B) (Geometry.Neck.insertedMetric hA hAB hη h) ?_ x hx u v hplane
  apply (hnorm B hAB η hη h).trans_lt
  have hs := ENNReal.mul_lt_mul_right (ne_of_gt (ENNReal.ofReal_pos.mpr hC))
    ENNReal.ofReal_ne_top hsmall
  have he : ENNReal.ofReal C * ENNReal.ofReal (ε / C) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_mul hC.le]
    congr 1
    field_simp
  exact hs.trans_eq he

end DifferentialGeometry.Geometry.Neck.StandardCap
