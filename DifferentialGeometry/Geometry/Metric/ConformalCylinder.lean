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
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

def hornHeightProfile (delta : ℝ) : ℝ → ℝ :=
  fun s => -delta * s

theorem contDiff_hornHeightProfile (delta : ℝ) : ContDiff ℝ ∞ (hornHeightProfile delta) := by
  unfold hornHeightProfile
  fun_prop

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
    have hderiv : deriv (hornHeightProfile delta) = fun _ => -delta := by
      change deriv (fun t : ℝ => (-delta) * t) = fun _ => -delta
      exact deriv_const_mul_id' (-delta)
    rw [laplaceBeltrami_comp_height_cylinderMetric (g := scaleMetric 2 (by norm_num)
      (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
      (hf := contDiff_hornHeightProfile delta) x, hderiv]
    simp
  have hgrad : (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x
      (gradFun (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
        (fun y : Neck.Cylinder => hornHeightProfile delta y.2) x)
      (gradFun (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
        (fun y : Neck.Cylinder => hornHeightProfile delta y.2) x) = delta ^ 2 := by
    rw [hcyl]
    have hderiv : deriv (hornHeightProfile delta) = fun _ => -delta := by
      change deriv (fun t : ℝ => (-delta) * t) = fun _ => -delta
      exact deriv_const_mul_id' (-delta)
    rw [inner_gradFun_comp_height_cylinderMetric (g := scaleMetric 2 (by norm_num)
      (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
      (hf := contDiff_hornHeightProfile delta) x, hderiv]
    ring
  rw [conformalCylinderMetric,
    metricScalarAt_conformalMetric_three _ _ _ Real.fact_finrank_euclideanTwoProd.out x,
    metricScalarAt_roundCylinderModel_eq_one x, hlap, hgrad]
  simp only [hornHeightProfile]
  ring_nf

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

theorem metricScalarAt_conformalCylinderMetric_pos {delta : ℝ} (hdelta : delta ^ 2 < 1 / 2)
    (x : Cylinder) : 0 < metricScalarAt (conformalCylinderMetric delta) x := by
  rw [metricScalarAt_conformalCylinderMetric]
  exact mul_pos (Real.exp_pos _) (by linarith)

theorem metricScalarAt_mul_inner_conformalCylinderMetric (delta : ℝ) (x : Cylinder)
    (v w : TangentSpace CylinderModel x) :
    metricScalarAt (conformalCylinderMetric delta) x *
        (conformalCylinderMetric delta).inner x v w =
      (1 - 2 * delta ^ 2) *
        (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w := by
  have hinner : (conformalCylinderMetric delta).inner x v w =
      Real.exp (-(2 * delta * x.2)) *
        (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w := by
    rw [conformalCylinderMetric, conformalMetricOfContDiff_inner]
    simp only [hornHeightProfile]
    rw [show 2 * (-delta * x.2) = -(2 * delta * x.2) by ring]
  have hexp : Real.exp (2 * delta * x.2) * Real.exp (-(2 * delta * x.2)) = 1 := by
    rw [← Real.exp_add, show 2 * delta * x.2 + -(2 * delta * x.2) = 0 by ring, Real.exp_zero]
  rw [metricScalarAt_conformalCylinderMetric, hinner]
  calc Real.exp (2 * delta * x.2) * (1 - 2 * delta ^ 2) *
        (Real.exp (-(2 * delta * x.2)) *
          (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w)
      = (1 - 2 * delta ^ 2) *
          (Real.exp (2 * delta * x.2) * Real.exp (-(2 * delta * x.2))) *
            (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w := by
        ring
    _ = (1 - 2 * delta ^ 2) *
          (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w := by
        rw [hexp]
        ring

theorem exists_metricScalarAt_conformalCylinderMetric_gt {delta : ℝ} (hdelta : 0 < delta)
    (hsmall : delta ^ 2 < 1 / 2) (C : ℝ) :
    ∃ x : Cylinder, C < metricScalarAt (conformalCylinderMetric delta) x := by
  have hpos : 0 < 1 - 2 * delta ^ 2 := by linarith
  obtain ⟨p⟩ : Nonempty (Sphere 2) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  refine ⟨(p, Real.log (max (C / (1 - 2 * delta ^ 2)) 0 + 1) / (2 * delta)), ?_⟩
  rw [metricScalarAt_conformalCylinderMetric]
  have hexp : Real.exp (2 * delta * (Real.log (max (C / (1 - 2 * delta ^ 2)) 0 + 1) /
      (2 * delta))) = max (C / (1 - 2 * delta ^ 2)) 0 + 1 := by
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) * delta ≠ 0), Real.exp_log]
    linarith [le_max_right (C / (1 - 2 * delta ^ 2)) (0 : ℝ)]
  rw [hexp]
  have hlt : C / (1 - 2 * delta ^ 2) < max (C / (1 - 2 * delta ^ 2)) 0 + 1 := by
    linarith [le_max_left (C / (1 - 2 * delta ^ 2)) (0 : ℝ)]
  have := mul_lt_mul_of_pos_right hlt hpos
  rwa [div_mul_cancel₀ C (ne_of_gt hpos)] at this

end DifferentialGeometry.Geometry.Neck

end
