module

public import Mathlib.Topology.MetricSpace.Completion
public import DifferentialGeometry.Geometry.Curvature.ConformalScalar
public import DifferentialGeometry.Geometry.Metric.ConformalCylinder
public import DifferentialGeometry.Geometry.Operator.Cylinder
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornEndFrontier
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksFlip
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapTrim

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Neck.FiniteHorn
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W]
  [SigmaCompactSpace W]

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Neck.not_completeSpace_of_nonempty_finiteHorn {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W}
    (h : Nonempty (FiniteHorn g)) : ¬ CompleteSpace W := by
  rintro hcomplete
  obtain ⟨H⟩ := h
  let e : UniformSpace.Completion W → W := UniformSpace.Completion.extension id
  have hcoe : ∀ x : W, e (x : UniformSpace.Completion W) = x := fun x =>
    UniformSpace.Completion.extension_coe uniformContinuous_id x
  have hfix : (fun z : UniformSpace.Completion W =>
      ((e z : W) : UniformSpace.Completion W)) = id :=
    DenseRange.equalizer UniformSpace.Completion.denseRange_coe
      ((UniformSpace.Completion.uniformContinuous_coe W).continuous.comp
        (UniformSpace.Completion.continuous_extension (f := id)))
      continuous_id (funext fun x => by simpa using hcoe x)
  exact H.endpoint_missing (e H.endpoint) (congrFun hfix H.endpoint)

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Neck.not_nonempty_finiteHorn_of_completeSpace [CompleteSpace W]
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} : ¬ Nonempty (FiniteHorn g) :=
  fun h => not_completeSpace_of_nonempty_finiteHorn h inferInstance

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.exists_axial_metricScalarAt_gt {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} (H : FiniteHorn g)
    (C : ℝ) : ∃ s ∈ Set.Ioc 0 H.axial.length, C < metricScalarAt g (H.axial.point s) := by
  obtain ⟨i, hi⟩ := H.curvature_diverges C
  obtain ⟨d, hd, hdle, htail⟩ := H.cofinal_axial i
  exact ⟨d / 2, ⟨by linarith, by linarith⟩, hi _ (htail _ ⟨by linarith, by linarith⟩)⟩

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Neck.exists_metricScalarAt_gt_of_nonempty_finiteHorn {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W}
    (h : Nonempty (FiniteHorn g)) (C : ℝ) : ∃ x : W, C < metricScalarAt g x := by
  obtain ⟨H⟩ := h
  obtain ⟨s, _hs, hsc⟩ := exists_axial_metricScalarAt_gt H C
  exact ⟨H.axial.point s, hsc⟩

theorem _root_.DifferentialGeometry.Geometry.Neck.metricScalarAt_conformalCylinderMetric_pos {delta : ℝ} (hdelta : delta ^ 2 < 1 / 2)
    (x : Cylinder) : 0 < metricScalarAt (conformalCylinderMetric delta) x := by
  rw [metricScalarAt_conformalCylinderMetric]
  exact mul_pos (Real.exp_pos _) (by linarith)

theorem _root_.DifferentialGeometry.Geometry.Neck.metricScalarAt_mul_inner_conformalCylinderMetric (delta : ℝ) (x : Cylinder)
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

theorem _root_.DifferentialGeometry.Geometry.Neck.exists_metricScalarAt_conformalCylinderMetric_gt {delta : ℝ} (hdelta : 0 < delta)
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

theorem _root_.DifferentialGeometry.Geometry.Neck.not_scalarBoundedAbove_conformalCylinderMetric {delta : ℝ} (hdelta : 0 < delta)
    (hsmall : delta ^ 2 < 1 / 2) : ¬ ScalarBoundedAbove (conformalCylinderMetric delta) := by
  rintro ⟨C, hC⟩
  obtain ⟨x, hx⟩ := exists_metricScalarAt_conformalCylinderMetric_gt hdelta hsmall C
  exact absurd (hC x) (not_le.mpr hx)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
