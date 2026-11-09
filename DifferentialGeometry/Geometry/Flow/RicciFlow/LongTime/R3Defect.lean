module

public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DuhamelWindow
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Hyperbolic.CuspCurvatureFields
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.LongTime

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem defectJet0_apply {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 3) (M := M) D)
    (h : SmoothRiemannianMetric (𝓡 3) M) (r : ℝ) (x : M) (slots : Fin 2 → TangentSpace (𝓡 3) x) :
    defectJet S h 0 r x slots =
      (S.base.metric r).inner x (slots 0) (slots 1) +
        2 * r * ricciTensor (S.base.metric r) x (slots 0) (slots 1) := by
  have e1 : CheegerGromovCompactness.metricCovDeriv (I := 𝓡 3) (S.base.metric r) h 0 x slots =
      (S.base.metric r).inner x (slots 0) (slots 1) := by
    simp [CheegerGromovCompactness.metricCovDeriv, Tensor0SBundle.metricTensorField]
  have e2 : nablaRicReal (I := 𝓡 3) (fun _ s => S.base.metric s) h 0 0 r x slots =
      ricciTensor (S.base.metric r) x (slots 0) (slots 1) := by
    rw [← metricRicciAt_apply_eq_ricciTensor]
    unfold nablaRicReal ricCovTower
    have hv : vec2 (slots 0) (slots 1) = slots := by
      funext a; fin_cases a <;> rfl
    rw [hv]
    change ((CovariantDerivative.ricciSection (I := 𝓡 3) (M := M)
      (leviCivitaConnection (S.base.metric r)) _ x).domDomCongr (acEquiv 0)) slots = _
    rw [CovariantDerivative.ricciSection_apply]
    rfl
  have e3 : defectJet S h 0 r x slots = CheegerGromovCompactness.metricCovDeriv (I := 𝓡 3) (S.base.metric r) h 0 x slots +
      (2 * r) * nablaRicReal (I := 𝓡 3) (fun _ s => S.base.metric s) h 0 0 r x slots := rfl
  rw [e3, e1, e2]

end DifferentialGeometry.RicciFlow.LongTime
