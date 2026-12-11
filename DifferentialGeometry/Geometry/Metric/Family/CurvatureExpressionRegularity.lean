module

public import DifferentialGeometry.Analysis.Calculus.Multilinear
public import DifferentialGeometry.Geometry.Curvature.Components.RiemannComponentRegularity
public import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeRealization
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
public import DifferentialGeometry.Geometry.Coordinates.Frame.Coordinate
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Metric.CovariantTimeRegularity
public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantDerivativeFields
public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantDerivativeTrace
public import DifferentialGeometry.Geometry.Metric.SolutionBasic.Defs
public import DifferentialGeometry.Geometry.TensorField.Coordinates.CoordinateBasis
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Defs
public import DifferentialGeometry.Geometry.TensorField.Defs

public section

set_option autoImplicit false
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow Bundle.continuousMultilinearMap
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [CompleteSpace E] [T2Space M] [I.Boundaryless]
section Regularity
variable {D : Analysis.TimeInterval.RealTimeInterval} (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (J : Set ℝ) (hJ : UniqueDiffOn ℝ J)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
include hJ hgram

theorem curvature_tensor_contDiffOn (a : ℕ) (x : M) :
    ContDiffOn ℝ ∞ (fun t => nablaKRm04Field S t a x) J := by
  let basis := coordinateFrameAtToBasis (I := I) x
  apply tensor0S_contDiffOn_of_components basis
  intro m
  have hh := covariantRiemannComponents_contMDiffOn S.metric J hJ hgram x a m
  have hs := hh.comp (contMDiffOn_id.prodMk (contMDiffOn_const (c := x)))
    (fun r hr => ⟨hr, self_mem_chartLeviCivitaGoodSet (I := I) x⟩)
  have he : (fun r => component0S basis (nablaKRm04Field S r a x) m) =
      (fun r => iterCov (S.metric r) 4 (metricRm04 (S.metric r)) a x
        (frameTuple (coordinateFrameAt (I := I) x) x m)) := by
    funext r
    unfold component0S
    rw [nablaKRm_eq_iterCov]
    apply congrArg (iterCov (S.metric r) 4 (metricRm04 (S.metric r)) a x)
    funext q
    exact coordinateFrameAt_toBasis_apply (I := I) x (m q)
  rw [he]
  exact hs.contDiffOn

variable [BoundarylessManifold I M]

end Regularity

variable [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)]

end DifferentialGeometry.Geometry.Metric.Family
