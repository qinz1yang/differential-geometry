module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology

theorem exists_countable_ball_cover_by_shells {X : Type*} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] (p : X) :
    ∃ q : Option (ℕ × ℕ) → X,
      q none = p ∧
      (∀ s j : ℕ, q (some (s, j)) ∈ ball p ((s : ℝ) + 1)) ∧
      ∀ b : ℕ → ℝ, (∀ s, 0 < b s) →
        (⋃ j : Option (ℕ × ℕ), ball (q j) (b (j.elim 0 Prod.fst))) = univ := by
  classical
  have : Nonempty X := ⟨p⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  let q : Option (ℕ × ℕ) → X := fun j => j.elim p
    (fun sj => if dist (d sj.2) p < (sj.1 : ℝ) + 1 then d sj.2 else p)
  refine ⟨q, rfl, ?_, ?_⟩
  · intro s j
    change (if dist (d j) p < (s : ℝ) + 1 then d j else p) ∈ ball p ((s : ℝ) + 1)
    split_ifs with h
    · exact h
    · exact mem_ball_self (by positivity)
  · intro b hb
    apply eq_univ_of_forall
    intro x
    obtain ⟨s, hs⟩ := exists_nat_gt (dist x p)
    have hmargin : 0 < (s : ℝ) + 1 - dist x p := by linarith
    have hδ : 0 < min (b s) ((s : ℝ) + 1 - dist x p) := lt_min (hb s) hmargin
    obtain ⟨j, hj⟩ := hd.exists_dist_lt x hδ
    have hjb : dist x (d j) < b s := hj.trans_le (min_le_left _ _)
    have hjs : dist (d j) p < (s : ℝ) + 1 := by
      have hsmall := hj.trans_le (min_le_right _ _)
      have htri := dist_triangle (d j) x p
      rw [dist_comm (d j) x] at htri
      linarith
    apply mem_iUnion.mpr
    refine ⟨some (s, j), ?_⟩
    change x ∈ ball (if dist (d j) p < (s : ℝ) + 1 then d j else p) (b s)
    rw [ite_eq_left hjs]
    exact hjb

end DifferentialGeometry.Topology
