module

public import DifferentialGeometry.Analysis.Multilinear.Alternating.Defs
public import DifferentialGeometry.Analysis.ODE.Comparison
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderMetric
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.ODE
open Bundle Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {T : ℝ} {hT : 0 < T}

private local instance gaugeMeasurable : MeasurableSpace M := borel M
private local instance gaugeBorel : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
theorem hasMFDerivAt_add_const_one (t₀ r : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + t₀) r (1 : ℝ →L[ℝ] ℝ) := by
  have h' := ((hasDerivAt_id r).add_const t₀).hasFDerivAt.hasMFDerivAt
  have hone : (1 : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ 1 := by
    ext
    simp
  rw [hone]
  exact h'

omit [CompactSpace M] in
theorem exists_lt_seq_of_lt {t₀ t : ℝ} (ht : t < T) :
    ∃ n : ℕ, t < T - (T - t₀) / ((n : ℝ) + 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|T - t₀| / (T - t))
  refine ⟨n, ?_⟩
  have hgap : 0 < T - t := sub_pos.mpr ht
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : (T - t₀) / ((n : ℝ) + 2) < T - t := by
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hgap] at hn
    nlinarith [le_abs_self (T - t₀), abs_nonneg (T - t₀)]
  linarith

end DifferentialGeometry.Geometry
