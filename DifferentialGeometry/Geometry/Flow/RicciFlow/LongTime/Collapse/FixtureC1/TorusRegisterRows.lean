import DifferentialGeometry.Geometry.Collapse.FixtureC1.ChainCentreRecords
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusRegularChartFamily
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRegisterBound
import DifferentialGeometry.Geometry.Fibration.StageChainRealization
import DifferentialGeometry.Geometry.Fibration.StageChainEZeroFacesStandard
import DifferentialGeometry.Geometry.Fibration.MarkerCutoffCoordinateBounds
import DifferentialGeometry.Geometry.Fibration.CircleSlimFibreIsotopy
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusRegisterRows
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.CircleSlimLocalTriviality

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] torusMetricSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

section Rows

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  (R : ClosedStaticRegister (earlyDataShared K) T)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hlc : T.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0}) {Kf : ℕ} {δ εr Λz : ℝ}
  (C : StageChainWithAdjustmentBound (torusRegularChartFamily R hT hlc Kf δ εr Λz) K
    (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig R.stage.e R.stage.c
    (stageCwAt R.stage) (registerCadj K))

theorem torus_register_chain_local_charts_and_isotopies (hK : 5 ≤ Kf)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (torRegTorus R) 3) :
    type_of% (C.circle_slim_local_triviality (R.torus_row_numbers hT).1
      (R.torus_row_numbers hT).2 hK oM) :=
  C.circle_slim_local_triviality (R.torus_row_numbers hT).1 (R.torus_row_numbers hT).2 hK oM

end Rows

end DifferentialGeometry.Geometry.Collapse
