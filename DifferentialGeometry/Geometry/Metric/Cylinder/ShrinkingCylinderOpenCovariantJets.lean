module

public import DifferentialGeometry.Geometry.Curvature.Naturality.OpenSubtype
public import DifferentialGeometry.Geometry.Metric.Cylinder.ShrinkingCylinderConnection
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Cylinder

open _root_.Bundle _root_.Manifold
open DifferentialGeometry.Geometry.Metric.Product
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped _root_.Manifold ContDiff

theorem scalarOneShrinkingCylinderMetric_open_connectionDifference_eq_zero
    (s t : ℝ) (hs : s < 1) (ht : t < 1)
    (U : TopologicalSpace.Opens SpatialNeckCylinder) :
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference
      ((scalarOneShrinkingCylinderMetric s hs).restrictOpen U)
      ((scalarOneShrinkingCylinderMetric t ht).restrictOpen U) = 0 := by
  classical
  funext x
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨sigma, hsigma⟩ := ContMDiffSection.exists_eq_at
    (I := SpatialNeckCylinderModel) (n := (⊤ : ℕ∞))
    (F := CylinderChartMetric.CylinderModel)
    (V := (TangentSpace SpatialNeckCylinderModel : SpatialNeckCylinder → Type _))
    (x : SpatialNeckCylinder) w
  have hdiff := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply
    ((scalarOneShrinkingCylinderMetric s hs).restrictOpen U)
    ((scalarOneShrinkingCylinderMetric t ht).restrictOpen U)
    (mdiffAt_restrictOpen_section U sigma x) v
  have heq :
      metricCov ((scalarOneShrinkingCylinderMetric s hs).restrictOpen U)
        (restrictOpenTangentField U (fun y => sigma y)) x v =
      metricCov ((scalarOneShrinkingCylinderMetric t ht).restrictOpen U)
        (restrictOpenTangentField U (fun y => sigma y)) x v := by
    rw [metricCov_restrictOpen_globalSection, metricCov_restrictOpen_globalSection]
    exact shrinkingCylinder_leviCivita_apply_eq s t hs ht _ _
      sigma.mdifferentiableAt v
  have hzero := hdiff.trans (sub_eq_zero.mpr heq)
  simpa only [restrictOpenTangentField_apply, hsigma, Pi.zero_apply, zero_apply] using hzero

theorem scalarOneShrinkingCylinderMetric_open_leviCivita_apply_eq
    (s t : ℝ) (hs : s < 1) (ht : t < 1)
    (U : TopologicalSpace.Opens SpatialNeckCylinder) (x : U)
    (sigma : (y : U) → TangentSpace SpatialNeckCylinderModel y)
    (hsigma : MDifferentiableAt SpatialNeckCylinderModel SpatialNeckCylinderModel.tangent
      (T% sigma) x) (v : TangentSpace SpatialNeckCylinderModel x) :
    leviCivitaConnection ((scalarOneShrinkingCylinderMetric s hs).restrictOpen U)
        sigma x v =
      leviCivitaConnection ((scalarOneShrinkingCylinderMetric t ht).restrictOpen U)
        sigma x v := by
  have hz := congrArg (fun D => D x (sigma x) v)
    (scalarOneShrinkingCylinderMetric_open_connectionDifference_eq_zero s t hs ht U)
  simp only [Pi.zero_apply, zero_apply] at hz
  have hdiff := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply
    ((scalarOneShrinkingCylinderMetric s hs).restrictOpen U)
    ((scalarOneShrinkingCylinderMetric t ht).restrictOpen U) hsigma v
  exact sub_eq_zero.mp (hdiff.symm.trans hz)

theorem scalarOneShrinkingCylinderMetric_open_connectionEndomorphism_eq
    (s t : ℝ) (hs : s < 1) (ht : t < 1)
    (U : TopologicalSpace.Opens SpatialNeckCylinder) (p : U) (y : CylinderChartMetric.CylinderModel) :
    DifferentialGeometry.Geometry.Connection.TensorNabla.connectionEndomorphismInChartL
      (leviCivitaConnection ((scalarOneShrinkingCylinderMetric s hs).restrictOpen U)) p y =
    DifferentialGeometry.Geometry.Connection.TensorNabla.connectionEndomorphismInChartL
      (leviCivitaConnection ((scalarOneShrinkingCylinderMetric t ht).restrictOpen U)) p y := by
  classical
  let Cs := leviCivitaConnection
    ((scalarOneShrinkingCylinderMetric s hs).restrictOpen U)
  let Ct := leviCivitaConnection
    ((scalarOneShrinkingCylinderMetric t ht).restrictOpen U)
  change DifferentialGeometry.Geometry.Connection.TensorNabla.connectionEndomorphismInChartL Cs p y =
    DifferentialGeometry.Geometry.Connection.TensorNabla.connectionEndomorphismInChartL Ct p y
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro v
  by_cases hy : y ∈ (extChartAt SpatialNeckCylinderModel p).target
  · rw [DifferentialGeometry.Geometry.Connection.TensorNabla.connectionEndomorphismInChartL_apply_of_mem Cs p hy,
      DifferentialGeometry.Geometry.Connection.TensorNabla.connectionEndomorphismInChartL_apply_of_mem Ct p hy]
    have hbase : (extChartAt SpatialNeckCylinderModel p).symm y ∈
        (trivializationAt CylinderChartMetric.CylinderModel (TangentSpace SpatialNeckCylinderModel) p).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt SpatialNeckCylinderModel p).map_target hy
    apply congrArg
    exact scalarOneShrinkingCylinderMetric_open_leviCivita_apply_eq s t hs ht U _ _
      (DifferentialGeometry.Geometry.Connection.TensorNabla.mdifferentiableAt_tangentConstInChart_of_mem
        v hbase) _
  · rw [DifferentialGeometry.Geometry.Connection.TensorNabla.connectionEndomorphismInChartL_apply_of_notMem Cs p hy,
      DifferentialGeometry.Geometry.Connection.TensorNabla.connectionEndomorphismInChartL_apply_of_notMem Ct p hy]

theorem scalarOneShrinkingCylinderMetric_open_metricCovDerivStep_eq
    (s t : ℝ) (hs : s < 1) (ht : t < 1)
    (U : TopologicalSpace.Opens SpatialNeckCylinder) (a : ℕ)
    (A : Tensor0SField (I := SpatialNeckCylinderModel) (M := U) (n := ∞) (a + 2)) :
    metricCovDerivStep ((scalarOneShrinkingCylinderMetric s hs).restrictOpen U) a A =
      metricCovDerivStep ((scalarOneShrinkingCylinderMetric t ht).restrictOpen U) a A := by
  apply ContMDiffSection.ext
  intro x
  rw [metricCovDerivStep_apply, metricCovDerivStep_apply]
  unfold TensorNabla.Iterated.totalNabla0SFun
  rw [scalarOneShrinkingCylinderMetric_open_connectionEndomorphism_eq s t hs ht U]

theorem scalarOneShrinkingCylinderMetric_open_tensor02CovDeriv_eq
    (s t : ℝ) (hs : s < 1) (ht : t < 1)
    (U : TopologicalSpace.Opens SpatialNeckCylinder)
    (A : Tensor0SField (I := SpatialNeckCylinderModel) (M := U) (n := ∞) 2) (a : ℕ) :
    Bounds.tensor02CovDeriv A ((scalarOneShrinkingCylinderMetric s hs).restrictOpen U) a =
      Bounds.tensor02CovDeriv A ((scalarOneShrinkingCylinderMetric t ht).restrictOpen U) a := by
  have hstep :
      (fun (b : ℕ) (B : Tensor0SField (I := SpatialNeckCylinderModel)
        (M := U) (n := ∞) (b + 2)) =>
          metricCovDerivStep ((scalarOneShrinkingCylinderMetric s hs).restrictOpen U) b B) =
      (fun (b : ℕ) (B : Tensor0SField (I := SpatialNeckCylinderModel)
        (M := U) (n := ∞) (b + 2)) =>
          metricCovDerivStep ((scalarOneShrinkingCylinderMetric t ht).restrictOpen U) b B) := by
    funext b B
    exact scalarOneShrinkingCylinderMetric_open_metricCovDerivStep_eq s t hs ht U b B
  unfold Bounds.tensor02CovDeriv
  rw [hstep]

end DifferentialGeometry.Geometry.Metric.Cylinder
