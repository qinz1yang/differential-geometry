module

public import DifferentialGeometry.Topology.PuncturedConnected
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

open Set Metric

theorem isPreconnected_ball_sdiff_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : 2 ≤ Module.finrank ℝ E) (c : E) (r : ℝ) :
    IsPreconnected (Metric.ball c r \ {c}) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.mpr hr]
    simpa using (isPreconnected_empty : IsPreconnected (∅ : Set E))
  · have hrank : 1 < Module.rank ℝ E := by
      rw [← Module.finrank_eq_rank']
      exact_mod_cast (show (1 : ℕ) < Module.finrank ℝ E by omega)
    exact (Metric.isPathConnected_ball_sdiff_singleton hrank c hr).isConnected.isPreconnected
