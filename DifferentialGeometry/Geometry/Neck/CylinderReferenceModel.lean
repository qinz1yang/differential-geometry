module

public import DifferentialGeometry.Geometry.Curvature.Product
public import DifferentialGeometry.Geometry.Curvature.ScalarSectional
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.ConstCurvature
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Metric.RoundCylinder
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Metric.Distance.PathBound
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.BasisPoints

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open scoped Bundle
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Homotopy.LoopModel

def cylinderReferenceMetric (s : ℝ) : SmoothRiemannianMetric CylinderModel Cylinder :=
  cylinderMetric (I := SphereModel)
    (scaleMetric (I := SphereModel) (max (2 * (1 - s)) 1)
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))

theorem cylinderReferenceMetric_inner (s : ℝ) (hs : s ≤ 0) (y : Cylinder)
    (v w : TangentSpace CylinderModel y) :
    (cylinderReferenceMetric s).inner y v w =
      2 * (1 - s) *
        inner ℝ
          (show ThreeSpace from mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) y.1 v.1)
          (show ThreeSpace from mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) y.1 w.1)
      + v.2 * w.2 := by
  have hmax : max (2 * (1 - s)) 1 = 2 * (1 - s) := by
    apply max_eq_left
    linarith
  simp only [cylinderReferenceMetric, cylinderMetric_inner, hmax]
  congr 1

theorem cylinderReferenceMetric_zero_inner (y : Cylinder) (v w : TangentSpace CylinderModel y) :
    (cylinderReferenceMetric 0).inner y v w =
      2 * inner ℝ
          (show ThreeSpace from mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) y.1 v.1)
          (show ThreeSpace from mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) y.1 w.1)
      + v.2 * w.2 := by
  simpa using cylinderReferenceMetric_inner 0 le_rfl y v w

theorem CylinderReference.metric_zero_eq_roundCylinder (C : CylinderReference) :
    C.metric 0 = DifferentialGeometry.Geometry.Metric.roundCylinderMetric
      (E := ThreeSpace) (n := 2) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [C.inner_eq 0 le_rfl, DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner]
  norm_num
  rfl

theorem cylinderReferenceMetric_scalar (s : ℝ) (hs : s ≤ 0) (y : Cylinder) :
    metricScalarAt (cylinderReferenceMetric s) y = (1 - s)⁻¹ := by
  have hmax : max (2 * (1 - s)) 1 = 2 * (1 - s) := by
    apply max_eq_left
    linarith
  have hround : metricScalarAt (I := SphereModel)
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) y.1 = 2 := by
    have h := metricScalarAt_of_constant_sectional
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) y.1 1
      (fun u v => by
        rw [roundMetric_sec_value (E := EuclideanSpace ℝ (Fin 3)) (n := 2) y.1 u v, one_mul]
        ring)
    rw [h, finrank_euclideanSpace_fin]
    norm_num
  rw [cylinderReferenceMetric, cylinderMetric, metricScalarAt_productMetric,
    metricScalarAt_scaleMetric, hmax, hround,
    metricScalarAt_eq_zero_of_finrank_le_one _ (by simp) y.2, add_zero]
  field_simp

theorem cylinderReferenceMetric_zero_scalar (y : Cylinder) :
    metricScalarAt (cylinderReferenceMetric 0) y = 1 := by
  simpa using cylinderReferenceMetric_scalar 0 le_rfl y

def cylinderReference : CylinderReference where
  metric := cylinderReferenceMetric
  inner_eq := fun s hs y v w => cylinderReferenceMetric_inner s hs y v w

theorem nonempty_cylinderReference : Nonempty CylinderReference :=
  ⟨cylinderReference⟩

theorem cylinderReferenceMetric_scalar_pos (s : ℝ) (hs : s ≤ 0) (y : Cylinder) :
    0 < metricScalarAt (cylinderReferenceMetric s) y := by
  rw [cylinderReferenceMetric_scalar s hs y]
  exact inv_pos.mpr (by linarith)

theorem cylinderReferenceMetric_zero_ne_neg_one (y : Cylinder) :
    cylinderReferenceMetric 0 ≠ cylinderReferenceMetric (-1) := by
  intro h
  have h1 : metricScalarAt (cylinderReferenceMetric 0) y = 1 :=
    cylinderReferenceMetric_zero_scalar y
  have h2 : metricScalarAt (cylinderReferenceMetric (-1)) y = 1 / 2 := by
    rw [cylinderReferenceMetric_scalar (-1) (by norm_num) y]
    norm_num
  rw [h] at h1
  rw [h1] at h2
  norm_num at h2

end DifferentialGeometry.Geometry.Neck
