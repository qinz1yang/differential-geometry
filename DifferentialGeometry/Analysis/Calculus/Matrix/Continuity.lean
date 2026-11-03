module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

set_option autoImplicit false

namespace MeasureTheory

open Filter Set
open scoped Topology

theorem ContinuousOn.matrix_trace_inv_mul {α n : Type*} [TopologicalSpace α]
    [Fintype n] [DecidableEq n] {G H : α → Matrix n n ℝ} {S : Set α}
    (hG : ContinuousOn G S) (hH : ContinuousOn H S)
    (hdet : ∀ p ∈ S, (G p).det ≠ 0) :
    ContinuousOn (fun p => Matrix.trace ((G p)⁻¹ * H p)) S := by
  have hinv : ContinuousOn (fun p => (G p)⁻¹) S := by
    intro p hp
    exact (continuousAt_matrix_inv (G p) (by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hdet p hp))).comp_continuousWithinAt
        (hG p hp)
  exact continuous_id.matrix_trace.comp_continuousOn (hinv.mul hH)

end MeasureTheory
