module

public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace DifferentialGeometry.Topology

theorem exists_lipschitzOnWith_comp_near_of_dist_lt_one
    {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    {V : Set X} {x : X} {f : Z → ℝ} {g : X → Z} {B C : ℝ≥0}
    (hV : IsOpen V) (hx : x ∈ V) (hg : LipschitzOnWith B g (closure V))
    (hf : ∀ u ∈ closure V, ∀ v ∈ closure V, dist (g u) (g v) < 1 →
      dist (f (g u)) (f (g v)) ≤ (C : ℝ) * dist (g u) (g v)) :
    ∃ s : Set X, s ∈ 𝓝 x ∧ LipschitzOnWith (C * B) (fun v => f (g v)) s := by
  let r : ℝ := (2 * ((B : ℝ) + 1))⁻¹
  have hr : 0 < r := by dsimp only [r]; positivity
  let s : Set X := V ∩ Metric.ball x r
  have hs : s ∈ 𝓝 x := inter_mem (hV.mem_nhds hx) (Metric.ball_mem_nhds _ hr)
  refine ⟨s, hs, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro u hu v hv
  have huV : u ∈ closure V := subset_closure hu.1
  have hvV : v ∈ closure V := subset_closure hv.1
  have hd : dist (g u) (g v) ≤ (B : ℝ) * dist u v := hg.dist_le_mul u huV v hvV
  have huv : dist u v < 2 * r := by
    calc
      dist u v ≤ dist u x + dist x v := dist_triangle _ _ _
      _ < 2 * r := by
        have hu' : dist u x < r := hu.2
        have hv' : dist v x < r := hv.2
        rw [dist_comm x v]
        linarith
  have hscale : 2 * ((B : ℝ) + 1) * r = 1 := by
    dsimp only [r]
    exact mul_inv_cancel₀ (by positivity)
  have hsmall : dist (g u) (g v) < 1 := by
    have hmul := mul_le_mul_of_nonneg_left huv.le B.coe_nonneg
    nlinarith only [hd, hmul, hscale, hr]
  have hfinal := (hf u huV v hvV hsmall).trans (mul_le_mul_of_nonneg_left hd C.coe_nonneg)
  change _ ≤ (C : ℝ) * (B : ℝ) * dist u v
  simpa only [mul_assoc] using hfinal

end DifferentialGeometry.Topology
