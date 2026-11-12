module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Tactic.NormNum.Basic
public import DifferentialGeometry.Topology.Connected.BallComplement

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem eq_ball_of_frontier_eq_sphere {W : Set E3} (hW : IsOpen W)
    (hbd : Bornology.IsBounded W) (hconn : IsPreconnected W) (hne : W.Nonempty)
    (hfront : frontier W = sphere (0 : E3) 1) : W = ball 0 1 := by
  have hcl : ∀ C : Set E3, Disjoint C (sphere 0 1) → closure W ∩ C ⊆ W := by
    rintro C hC x ⟨hxW, hxC⟩
    rw [closure_eq_self_union_frontier, hfront] at hxW
    rcases hxW with h | h
    · exact h
    · exact absurd h (hC.notMem_of_mem_left hxC)
  have hWS : W ⊆ ball 0 1 ∪ (closedBall 0 1)ᶜ := by
    intro x hx
    have hxs : x ∉ sphere (0 : E3) 1 := by
      rw [← hfront]
      intro h
      have := hW.inter_frontier_eq
      exact this.subset ⟨hx, h⟩
    rcases lt_trichotomy ‖x‖ 1 with h | h | h
    · exact Or.inl (mem_ball_zero_iff.mpr h)
    · exact absurd (mem_sphere_zero_iff_norm.mpr h) hxs
    · exact Or.inr (fun hc => absurd (mem_closedBall_zero_iff.mp hc) (not_le.mpr h))
  rcases hconn.subset_or_subset isOpen_ball isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_right (compl_subset_compl.mpr ball_subset_closedBall) |>.mono_left
        le_rfl) hWS with h | h
  · refine Subset.antisymm h ?_
    refine (convex_ball (0 : E3) 1).isPreconnected.subset_of_closure_inter_subset hW ?_ ?_
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, h hx, hx⟩
    · refine hcl _ ?_
      rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
      rintro x ⟨hb, hs⟩
      exact (ne_of_lt (mem_ball_zero_iff.mp hb)) (mem_sphere_zero_iff_norm.mp hs)
  · exfalso
    have hrank : 1 < Module.rank ℝ E3 := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    have hsub : (closedBall (0 : E3) 1)ᶜ ⊆ W := by
      refine (isPathConnected_compl_closedBall hrank (0 : E3) 1).isConnected.isPreconnected
        |>.subset_of_closure_inter_subset hW ?_ ?_
      · obtain ⟨x, hx⟩ := hne
        exact ⟨x, h hx, hx⟩
      · refine hcl _ ?_
        rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
        rintro x ⟨hb, hs⟩
        exact hb (sphere_subset_closedBall hs)
    have hall : Bornology.IsBounded (univ : Set E3) := by
      rw [← union_compl_self (closedBall (0 : E3) 1)]
      exact (isBounded_closedBall).union (hbd.subset hsub)
    exact NormedSpace.unbounded_univ ℝ E3 hall

end DifferentialGeometry.Topology
