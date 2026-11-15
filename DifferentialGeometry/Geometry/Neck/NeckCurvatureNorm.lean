module

public import DifferentialGeometry.Geometry.Curvature.HighCurvatureModelWitnesses
public import DifferentialGeometry.Geometry.Thurston.SurfaceCurvatureAlgebra
public import DifferentialGeometry.Geometry.Metric.Tensor.Scaling
public import DifferentialGeometry.Geometry.Neck.RecenteringBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Surgery.Topology

section Restrict

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem _root_.DifferentialGeometry.Geometry.Neck.rmNormSq_restrictOpen (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [T2Space U] [IsManifold I 1 U] (y : U) :
    normSq0S (I := I) (M := U) (g.restrictOpen (I := I) U) y 4
        (metricRm04At (I := I) (M := U) (g.restrictOpen (I := I) U) y) =
      normSq0S (I := I) (M := M) g (y : M) 4 (metricRm04At (I := I) (M := M) g (y : M)) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hRm : metricRm04At (I := I) (M := U) (g.restrictOpen (I := I) U) y =
      metricRm04At (I := I) (M := M) g (y : M) := by
    ext w
    have hw : w = vec4 (I := I) (w 0) (w 1) (w 2) (w 3) := by
      funext i
      fin_cases i <;> rfl
    rw [hw]
    have h := metricRm04StandardAt_restrictOpen (I := I) g U y (w 0) (w 1) (w 2) (w 3)
    simp only [mfderiv_subtype_val_apply] at h
    exact h
  rw [normSq0S_restrictOpen_apply (I := I) g U 4 y
    (metricRm04At (I := I) (M := U) (g.restrictOpen (I := I) U) y), hRm]

theorem _root_.DifferentialGeometry.Geometry.Neck.rmNormSq_scaleMetric (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (x : M) :
    normSq0S (I := I) (scaleMetric (I := I) c hc g) x 4
        (metricRm04At (I := I) (scaleMetric (I := I) c hc g) x) =
      (c⁻¹) ^ 2 * normSq0S (I := I) g x 4 (metricRm04At (I := I) g x) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h :=
    DifferentialGeometry.Geometry.Tensor.sqrt_normSq0S_iterCov_metricRm04_scaleMetric_sq
      (I := I) (M := M) g (Real.sqrt c) (Real.sqrt_pos.2 hc) 0 x
  have h' : Real.sqrt
      (normSq0S (I := I) (M := M) (scaleMetric (I := I) c hc g) x 4
        (metricRm04At (I := I) (M := M) (scaleMetric (I := I) c hc g) x)) =
      c⁻¹ * Real.sqrt (normSq0S (I := I) (M := M) g x 4
        (metricRm04At (I := I) (M := M) g x)) := by
    simpa [iterCov, metricRm04At, inv_pow, Real.sq_sqrt hc.le] using h
  have hsquare := congrArg (fun t : ℝ => t ^ 2) h'
  rw [Real.sq_sqrt (normSq0S_nonneg (I := I) (M := M)
      (scaleMetric (I := I) c hc g) x 4
      (metricRm04At (I := I) (M := M) (scaleMetric (I := I) c hc g) x)),
    mul_pow, Real.sq_sqrt (normSq0S_nonneg (I := I) (M := M) g x 4
      (metricRm04At (I := I) (M := M) g x))] at hsquare
  exact hsquare
end Restrict

theorem _root_.DifferentialGeometry.Geometry.Neck.rmNormSq_roundCylinder (y : NeckCylinder) :
    normSq0S roundCylinderMetric y 4 (metricRm04At roundCylinderMetric y) = 1 := by
  have hprod : (roundCylinderMetric : SmoothRiemannianMetric NeckCylinderModel NeckCylinder) =
      (scaleMetric 2 (by norm_num) (Geometry.roundMetric (E := ThreeSpace) (n := 2))).prod
        (euclideanMetric (E := ℝ)) := by
    rw [roundCylinderMetric_eq_geometry]
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [Geometry.Metric.roundCylinderMetric_inner, SmoothRiemannianMetric.prod_inner]
    erw [scaleMetric_inner, Geometry.roundMetric_inner]
    congr 1
    exact mul_comm _ _
  rw [hprod, normSq0S_metricRm04At_productReal,
    DifferentialGeometry.Geometry.normSq0S_metricRm04At_eq_sq_of_finrank_two (by simp), metricScalarAt_scaleMetric,
    metricScalarAt_roundMetric_eq (by norm_num)]
  norm_num

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
