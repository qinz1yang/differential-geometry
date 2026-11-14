module

public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Defs
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {T : ℝ} {hT : 0 < T}

theorem flowExtinctionTime_sub_eq_exp (Tst : ℝ) (hTst : 0 < Tst) {t : ℝ} (ht : t < Tst) :
    Tst - t = Tst * Real.exp (-2 * (-(1 / 2) * Real.log (1 - t / Tst))) := by
  have hpos : 0 < 1 - t / Tst := by
    rw [sub_pos, div_lt_one hTst]
    exact ht
  rw [show -2 * (-(1 / 2) * Real.log (1 - t / Tst)) = Real.log (1 - t / Tst) by ring,
    Real.exp_log hpos]
  field_simp

end DifferentialGeometry.Geometry
