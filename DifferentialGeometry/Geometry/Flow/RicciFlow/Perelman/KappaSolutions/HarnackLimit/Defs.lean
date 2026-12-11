module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciUpper
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Predicates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.Interfaces
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.ScalarDifferential
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance harnackLimitTopologyDefs : TopologicalSpace F.M := F.topology
local instance harnackLimitChartedDefs : ChartedSpace H F.M := F.charted
local instance harnackLimitSmoothDefs : IsManifold I ∞ F.M := F.smooth
local instance harnackLimitC1Defs : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance harnackLimitSigmaCompactDefs : SigmaCompactSpace F.M := F.sigmaCompact
local instance harnackLimitT2Defs : T2Space F.M := F.t2

structure KLim (kappa : ℝ) (F : PointedFlowData.{u, uE, uH} (I := I) D) : Prop where
  dimension_ge_two : 2 ≤ Module.finrank ℝ E
  kappa_pos : 0 < kappa
  carrier_eq : D.carrier = Set.Iic 0
  regular_eq : D.regular = Set.Iio 0
  connected : ConnectedSpace F.M
  complete : ∀ t ∈ D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (F.atTime (I := I) t)
  nonnegativeCurvatureOperator :
    ∀ t ∈ D.carrier, PointedFlowNonnegativeCurvatureOperator (I := I) F t
  noncollapsed : PointedFlowNoncollapsedAllScales (I := I) F kappa
  notFlat : PointedFlowNotFlat (I := I) F
  traceHarnack : ∀ t ∈ D.carrier, ∀ (x : F.M) (V : TangentSpace I x),
    0 ≤ derivWithin (fun s : ℝ => F.S.scalar s x) D.carrier t +
      2 * (F.S.metric t).inner x
        (DifferentialGeometry.Geometry.Operator.Family.gradientAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) F.S) t (F.S.scalar t) x) V +
      2 * metricRicci (I := I) (M := F.M) (F.S.metric t) x (vec2 V V)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
