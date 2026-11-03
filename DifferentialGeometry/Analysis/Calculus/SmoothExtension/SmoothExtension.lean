module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Separation.Basic

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_update_of_eventuallyEq [DecidableEq E] {n : ℕ∞ω} (B C : E → F) (p : E)
    (hB : ∀ x, x ≠ p → ContDiffAt ℝ n B x)
    (hC : ContDiffAt ℝ n C p)
    (hmatch : B =ᶠ[𝓝[≠] p] C) :
    ContDiff ℝ n (Function.update B p (C p)) := by
  refine contDiff_iff_contDiffAt.mpr ?_
  intro x
  by_cases hx : x = p
  · subst x
    exact hC.congr_of_eventuallyEq
      (eventuallyEq_nhds_of_eventuallyEq_nhdsNE
        ((Function.update_eventuallyEq_nhdsNE B p p (C p)).trans hmatch)
        (Function.update_self _ _ _))
  · have hEq : Function.update B p (C p) =ᶠ[𝓝 x] B :=
      Filter.Eventually.mono (isOpen_compl_singleton.mem_nhds hx)
        (fun y hy => Function.update_of_ne hy _ _)
    exact (hB x hx).congr_of_eventuallyEq hEq

end DifferentialGeometry.Analysis
