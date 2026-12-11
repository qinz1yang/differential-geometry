module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitUlift
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Manifold.SmallDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Manifold.Background
open Set Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

attribute [local instance] uliftChartedSpace isManifold_ulift

theorem exists_ulift_hyperbolic_model
    (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel) [ConnectedSpace L.M]
    (O : ManifoldOrientation ThreeModel L.M 3)
    (hc : MetricComplete L) (hcurv : hasConstantSectionalCurvature L.metric (-(1 / 4 : ℝ)))
    (hvol : Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure ThreeModel L.M L.metric univ < ⊤) :
    ∃ H : FiniteVolumeHyperbolicModel.{0},
      ∃ e : (uliftModel.{u} H).Carrier ≃ₘ⟮ThreeModel, ThreeModel⟯ L.M,
        e (uliftModel.{u} H).basepoint = L.basepoint ∧
        (uliftModel.{u} H).metric = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric e := by
  obtain ⟨H, e, hp, hg⟩ := exists_small_hyperbolic_model L O hc hcurv hvol
  let d : (uliftModel.{u} H).Carrier ≃ₘ⟮ThreeModel, ThreeModel⟯ H.Carrier :=
    (uliftDiffeomorph ThreeModel H.Carrier).symm
  refine ⟨H, d.trans e, ?_, ?_⟩
  · exact hp
  · change DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross H.metric d = _
    rw [hg, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans]

end DifferentialGeometry.RicciFlow.LongTime
