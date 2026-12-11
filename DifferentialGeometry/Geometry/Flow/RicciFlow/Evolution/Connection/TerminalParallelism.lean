module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.ChristoffelConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.ConnectionEvaluation

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Coordinates
open scoped _root_.Topology _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem leviCivitaConnection_eq_zero_right_endpoint
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (R : SmoothRiemannianMetric I M) (α : M)
    {a b B KShi : ℝ} (hab : a < b)
    (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    {K : Set M} (hK : IsCompact K) (hchart : K ⊆ coordinateFrameSet (I := I) α)
    {U : Set E} (hU : IsOpen U) (hUchart : U ⊆ interior (extChartAt I α).target)
    (hUK : MapsTo (extChartAt I α).symm U K)
    (hmetric : ∀ t ∈ Icc a b, MetricUniformEquivalentOn K R (S.metric t) B)
    (hShi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn K a b (fun _ t => S.metric t) 1 KShi)
    {x : M} (hx : x ∈ K) (hxU : extChartAt I α x ∈ U)
    {X : ∀ y : M, TangentSpace I y} (hX : MDiffAt (T% X) x)
    (hparallel : ∀ᶠ t in 𝓝[Ioo a b] b,
      ∀ v : TangentSpace I x, (leviCivitaConnection (S.metric t)) X x v = 0)
    (v : TangentSpace I x) : (leviCivitaConnection (S.metric b)) X x v = 0 := by
  let : NeBot (𝓝[Ioo a b] b) := right_nhdsWithin_Ioo_neBot hab
  have hxgood : x ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source, extChartAt_source]
    exact hchart hx
  apply DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.leviCivitaConnection_eq_zero_of_tendsto_chartChristoffel
    (fun t => S.metric t) (S.metric b) α hxgood hX _ hparallel v
  intro i j k
  exact (tendstoUniformlyOn_chartChristoffel_right_endpoint S hS R α hab hcarrier
    hregular hK hchart hU hUchart hUK hmetric hShi i j k).tendsto_at hxU

end DifferentialGeometry.RicciFlow
