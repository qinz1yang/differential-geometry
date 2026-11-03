module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem norm_sq_le_liminf_of_tendsto_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {x : H} {u : ℕ → H}
    (h : ∀ z : H, Tendsto (fun n => inner ℝ (u n) z) atTop (𝓝 (inner ℝ x z))) :
    ‖x‖ ^ 2 ≤ liminf (fun n => ‖u n‖ ^ 2) atTop := by
  have hpt : ∀ z : H, ∃ C : ℝ, ∀ n, ‖(innerSL ℝ (u n)) z‖ ≤ C := by
    intro z
    have hz : Tendsto (fun n => (innerSL ℝ (u n)) z) atTop (𝓝 (inner ℝ x z)) := by
      simpa only [innerSL_apply_apply] using h z
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hz).exists_norm_le
    exact ⟨C, fun n => hC ((innerSL ℝ (u n)) z) ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  have hCnn : 0 ≤ C := (norm_nonneg (u 0)).trans (by
    simpa only [innerSL_apply_norm] using hC 0)
  have hnorm : ∀ n, ‖u n‖ ≤ C := by
    intro n
    simpa only [innerSL_apply_norm] using hC n
  have hq_le : ∀ n : ℕ, ‖u n‖ ^ 2 ≤ C ^ 2 := fun n =>
    pow_le_pow_left₀ (norm_nonneg (u n)) (hnorm n) 2
  have hq_upper : atTop.IsCoboundedUnder (· ≥ ·) (fun n : ℕ => ‖u n‖ ^ 2) :=
    isCoboundedUnder_ge_of_eventually_le (l := atTop)
      (f := fun n : ℕ => ‖u n‖ ^ 2) (x := C ^ 2) (Eventually.of_forall hq_le)
  have hq_lower : atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ => ‖u n‖ ^ 2) := by
    refine isBoundedUnder_of_eventually_ge (a := 0) ?_
    exact Eventually.of_forall fun n : ℕ => sq_nonneg (‖u n‖)
  have hmap : (liminf (fun n => ‖u n‖ ^ 2) atTop + ‖x‖ ^ 2) / 2 =
      liminf (fun n => (‖u n‖ ^ 2 + ‖x‖ ^ 2) / 2) atTop := by
    have hc : ContinuousAt (fun t : ℝ => (t + ‖x‖ ^ 2) / 2)
        (liminf (fun n => ‖u n‖ ^ 2) atTop) := by fun_prop
    have hm := Monotone.map_liminf_of_continuousAt (F := atTop)
      (f := fun t : ℝ => (t + ‖x‖ ^ 2) / 2) (fun a b hab => by linarith)
      (fun n => ‖u n‖ ^ 2) hc hq_upper hq_lower
    have hfun : (fun n => (‖u n‖ ^ 2 + ‖x‖ ^ 2) / 2) =
        (fun t : ℝ => (t + ‖x‖ ^ 2) / 2) ∘ (fun n => ‖u n‖ ^ 2) := rfl
    rw [hfun]
    exact hm
  have hinner : Tendsto (fun n => inner ℝ (u n) x) atTop (𝓝 (‖x‖ ^ 2)) := by
    simpa only [real_inner_self_eq_norm_sq] using h x
  have hlim : liminf (fun n => inner ℝ (u n) x) atTop = ‖x‖ ^ 2 := hinner.liminf_eq
  have hle : liminf (fun n => inner ℝ (u n) x) atTop ≤
      liminf (fun n => (‖u n‖ ^ 2 + ‖x‖ ^ 2) / 2) atTop := by
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_) hinner.isBoundedUnder_ge ?_
    · have h1 : inner ℝ (u n) x ≤ ‖u n‖ * ‖x‖ := real_inner_le_norm _ _
      have h2 : 2 * (‖u n‖ * ‖x‖) ≤ ‖u n‖ ^ 2 + ‖x‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖u n‖ - ‖x‖)]
      linarith
    · refine isCoboundedUnder_ge_of_eventually_le (l := atTop)
        (f := fun n : ℕ => (‖u n‖ ^ 2 + ‖x‖ ^ 2) / 2)
        (x := (C ^ 2 + ‖x‖ ^ 2) / 2) (Eventually.of_forall fun n => ?_)
      nlinarith only [hq_le n]
  rw [hlim, ← hmap] at hle
  linarith

end DifferentialGeometry.Analysis.InnerProductSpace

end
