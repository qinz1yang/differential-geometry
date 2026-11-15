module

public import DifferentialGeometry.Geometry.Curvature.ConformalScalar
public import DifferentialGeometry.Geometry.Curvature.HighCurvatureModelWitnesses
public import DifferentialGeometry.Geometry.Metric.Conformal.OfContDiff
public import DifferentialGeometry.Geometry.Metric.RoundCylinder
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Operator.Cylinder
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksFlip

@[expose] public section

noncomputable section
open scoped Topology

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

def hornHeightProfile (delta : ℝ) : ℝ → ℝ :=
  fun s => -delta * s

theorem contDiff_hornHeightProfile (delta : ℝ) : ContDiff ℝ ∞ (hornHeightProfile delta) := by
  unfold hornHeightProfile
  fun_prop

theorem deriv_hornHeightProfile (delta : ℝ) :
    deriv (hornHeightProfile delta) = fun _ => -delta := by
  funext s
  change deriv (fun t : ℝ => (-delta) * t) s = -delta
  have h := ((hasDerivAt_id s).const_mul (-delta)).deriv
  rw [mul_one] at h
  exact h

def conformalCylinderMetric (delta : ℝ) : SmoothRiemannianMetric Neck.CylinderModel Neck.Cylinder :=
  conformalMetricOfContDiff (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
    (fun y : Neck.Cylinder => hornHeightProfile delta y.2)
    ((contDiff_hornHeightProfile delta).contMDiff.comp contMDiff_snd)

theorem metricScalarAt_conformalCylinderMetric (delta : ℝ) (x : Neck.Cylinder) :
    metricScalarAt (conformalCylinderMetric delta) x =
      Real.exp (2 * delta * x.2) * (1 - 2 * delta ^ 2) := by
  have hcyl : roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2) =
      cylinderMetric (scaleMetric 2 (by norm_num)
        (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))) :=
    rfl
  have hlap : ΔG (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
      ⟨fun y : Neck.Cylinder => hornHeightProfile delta y.2,
        (contDiff_hornHeightProfile delta).contMDiff.comp contMDiff_snd⟩ x = 0 := by
    rw [hcyl]
    rw [laplaceBeltrami_comp_height_cylinderMetric (g := scaleMetric 2 (by norm_num)
      (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
      (hf := contDiff_hornHeightProfile delta) x, deriv_hornHeightProfile delta]
    simp
  have hgrad : (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x
      (gradFun (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
        (fun y : Neck.Cylinder => hornHeightProfile delta y.2) x)
      (gradFun (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
        (fun y : Neck.Cylinder => hornHeightProfile delta y.2) x) = delta ^ 2 := by
    rw [hcyl]
    rw [inner_gradFun_comp_height_cylinderMetric (g := scaleMetric 2 (by norm_num)
      (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
      (hf := contDiff_hornHeightProfile delta) x, deriv_hornHeightProfile delta]
    ring
  rw [conformalCylinderMetric,
    metricScalarAt_conformalMetric_three _ _ _ Topology.ThreeManifold.GraphManifold.finrank_neckSpace x,
    metricScalarAt_roundCylinderModel_eq_one x, hlap, hgrad]
  simp only [hornHeightProfile]
  ring_nf

end DifferentialGeometry.Geometry.Metric

end
