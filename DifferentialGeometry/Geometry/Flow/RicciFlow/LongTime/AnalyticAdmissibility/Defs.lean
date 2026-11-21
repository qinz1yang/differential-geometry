module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall.Defs

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

@[expose] def hasSmallParabolicCurvature (H : ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ) : Prop :=
  0 < r ∧ ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t),
    (a : ℝ) = (t : ℝ) - r ^ 2 ∧
      ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r,
        ∃ trace : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
            (H.activeStage_mono hat) x,
          trace.isRmControlled (hat := hat) (Real.sqrt 3 * r)

end DifferentialGeometry.RicciFlow.LongTime
