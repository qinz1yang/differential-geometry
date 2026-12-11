module

public import Mathlib.Topology.Algebra.Module.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence.Coordinates

open _root_.Bundle Filter
open scoped _root_.Topology Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem tendsto_LeviCivita_apply_of_tendsto_chartChristoffel
    {ι : Type*} {l : Filter ι} (g : ι → SmoothRiemannianMetric I M)
    (g₀ : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ Connection.chartLeviCivitaGoodSet (I := I) α)
    {X : ∀ y : M, TangentSpace I y} (hX : MDiffAt (T% X) x)
    (hΓ : ∀ i j k, Tendsto
      (fun t => Connection.ChartBridge.Christoffel.chartChristoffel (g t) α i j k (extChartAt I α x)) l
      (𝓝 (Connection.ChartBridge.Christoffel.chartChristoffel g₀ α i j k (extChartAt I α x))))
    (v : TangentSpace I x) :
    Tendsto (fun t => (Connection.leviCivitaConnection (g t)) X x v) l (𝓝 ((Connection.leviCivitaConnection g₀) X x v)) := by
  simp_rw [Connection.leviCivitaConnection_chart_apply _ α hx hX v, Connection.chartLeviCivita_apply _ α X hx v,
    Connection.christoffelCorrection_apply]
  apply ((Connection.trivFromE (I := I) α x).continuous.tendsto _).comp
  apply tendsto_const_nhds.add
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  apply tendsto_finsetSum
  intro k _
  exact (tendsto_const_nhds.mul (hΓ i j k)).smul tendsto_const_nhds

theorem leviCivitaConnection_eq_zero_of_tendsto_chartChristoffel
    {ι : Type*} {l : Filter ι} [l.NeBot] (g : ι → SmoothRiemannianMetric I M)
    (g₀ : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ Connection.chartLeviCivitaGoodSet (I := I) α)
    {X : ∀ y : M, TangentSpace I y} (hX : MDiffAt (T% X) x)
    (hΓ : ∀ i j k, Tendsto
      (fun t => Connection.ChartBridge.Christoffel.chartChristoffel (g t) α i j k (extChartAt I α x)) l
      (𝓝 (Connection.ChartBridge.Christoffel.chartChristoffel g₀ α i j k (extChartAt I α x))))
    (hparallel : ∀ᶠ t in l, ∀ v : TangentSpace I x, (Connection.leviCivitaConnection (g t)) X x v = 0)
    (v : TangentSpace I x) : (Connection.leviCivitaConnection g₀) X x v = 0 := by
  apply tendsto_nhds_unique (tendsto_LeviCivita_apply_of_tendsto_chartChristoffel
    g g₀ α hx hX hΓ v)
  exact tendsto_const_nhds.congr' (hparallel.mono fun t ht => (ht v).symm)

end DifferentialGeometry.Geometry.Metric.Convergence.Coordinates
