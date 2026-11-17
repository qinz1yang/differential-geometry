module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry

section PseudoMetric

variable {H : Type*} [PseudoMetricSpace H]

theorem hausdorffEDist_ball_le_of_closedBall {S A : Set H} {x : H} (hxS : x ∈ S)
    (hxA : x ∈ A) {R : ℝ} {E : ENNReal}
    (hE : ∀ r, 0 < r → r < R →
      hausdorffEDist (S ∩ closedBall x r) (A ∩ closedBall x r) ≤ E) :
    hausdorffEDist (S ∩ ball x R) (A ∩ ball x R) ≤ E := by
  have key : ∀ {U W : Set H}, x ∈ W →
      (∀ r, 0 < r → r < R → hausdorffEDist (U ∩ closedBall x r) (W ∩ closedBall x r) ≤ E) →
      ∀ y ∈ U ∩ ball x R, infEDist y (W ∩ ball x R) ≤ E := by
    intro U W hxW hUW y hy
    have hyR : dist y x < R := mem_ball.mp hy.2
    rcases (dist_nonneg (x := y) (y := x)).eq_or_lt with h0 | hpos
    · have hx : x ∈ W ∩ ball x R := ⟨hxW, mem_ball_self (by linarith)⟩
      refine (infEDist_le_edist_of_mem hx).trans ?_
      rw [edist_dist, ← h0, ENNReal.ofReal_zero]
      exact zero_le
    · have hsub : W ∩ closedBall x (dist y x) ⊆ W ∩ ball x R :=
        inter_subset_inter_right _ (closedBall_subset_ball hyR)
      have hyU : y ∈ U ∩ closedBall x (dist y x) := ⟨hy.1, mem_closedBall.mpr le_rfl⟩
      exact (infEDist_anti hsub).trans
        ((infEDist_le_hausdorffEDist_of_mem hyU).trans (hUW _ hpos hyR))
  refine hausdorffEDist_le_of_infEDist (key hxA hE) (key hxS fun r hr hrR => ?_)
  rw [hausdorffEDist_comm]
  exact hE r hr hrR

theorem hausdorffEDist_le_ofReal {S A : Set H} {x : H} (hxS : x ∈ S) (hxA : x ∈ A)
    {R c : ℝ} (hS : S ⊆ closedBall x R) (hA : A ⊆ closedBall x R) (hc : hausdorffDist S A ≤ c) :
    hausdorffEDist S A ≤ ENNReal.ofReal c := by
  have hne : hausdorffEDist S A ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨x, hxS⟩ ⟨x, hxA⟩
      (isBounded_closedBall.subset hS) (isBounded_closedBall.subset hA)
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal hc

end PseudoMetric

theorem exists_dist_lt_of_hausdorffDist_closedBall_lt {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Set H) (x : H) (hx : x ∈ S) (T : E →L[ℝ] H) {R d : ℝ} (hR : 0 ≤ R)
    (hH : hausdorffDist (S ∩ closedBall x R)
      ((fun v => x + T v) '' (univ : Set E) ∩ closedBall x R) < d) :
    (∀ y ∈ S ∩ closedBall x R, ∃ v, ‖T v‖ ≤ R ∧ dist y (x + T v) < d) ∧
      ∀ v, ‖T v‖ ≤ R → ∃ y ∈ S ∩ closedBall x R, dist (x + T v) y < d := by
  have hxS : x ∈ S ∩ closedBall x R := ⟨hx, mem_closedBall_self hR⟩
  have hxL : x ∈ (fun v => x + T v) '' (univ : Set E) ∩ closedBall x R :=
    ⟨⟨0, mem_univ _, by simp⟩, mem_closedBall_self hR⟩
  have hfin : hausdorffEDist (S ∩ closedBall x R)
      ((fun v => x + T v) '' (univ : Set E) ∩ closedBall x R) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨x, hxS⟩ ⟨x, hxL⟩
      (isBounded_closedBall.subset inter_subset_right)
      (isBounded_closedBall.subset inter_subset_right)
  refine ⟨fun y hy => ?_, fun v hv => ?_⟩
  · obtain ⟨z, ⟨⟨v, -, rfl⟩, hz⟩, hyz⟩ := exists_dist_lt_of_hausdorffDist_lt hy hH hfin
    refine ⟨v, ?_, hyz⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hz
    exact hz
  · have hmem : x + T v ∈ (fun v => x + T v) '' (univ : Set E) ∩ closedBall x R := by
      refine ⟨⟨v, mem_univ _, rfl⟩, ?_⟩
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hv
    obtain ⟨y, hy, hdy⟩ := exists_dist_lt_of_hausdorffDist_lt' hmem hH hfin
    exact ⟨y, hy, by rw [dist_comm]; exact hdy⟩

end DifferentialGeometry
