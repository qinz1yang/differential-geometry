import DifferentialGeometry.Geometry.Collapse.CirclePacketFamily

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped Topology

namespace DifferentialGeometry.Geometry.Collapse

theorem tsupport_subset_of_circle_packet {M F : Type*} [MetricSpace M] [NormedAddCommGroup F]
    {q : M} {η : M → F} {ζ : M → ℝ} (hη : ContinuousOn η (ball q 200))
    (h102 : ∀ x ∈ ball q 200, ‖η x‖ < 100 → x ∈ ball q 102)
    (hζ : ∀ x, ζ x ≠ 0 → x ∈ ball q 200 ∧ ‖η x‖ < 9) :
    tsupport ζ ⊆ {x | x ∈ ball q 200 ∧ ‖η x‖ ≤ 9} := by
  have hsupp : support ζ ⊆ ball q 102 ∩ {x | ‖η x‖ ≤ 9} := by
    intro x hx
    obtain ⟨h200, h9⟩ := hζ x hx
    exact ⟨h102 x h200 (by linarith), h9.le⟩
  intro x hx
  have hcl : x ∈ closure (ball q 102 ∩ {x | ‖η x‖ ≤ 9}) := closure_mono hsupp hx
  have hx102 : x ∈ closedBall q 102 :=
    closure_ball_subset_closedBall (closure_mono inter_subset_left hcl)
  have hx200 : x ∈ ball q 200 := mem_ball.mpr ((mem_closedBall.mp hx102).trans_lt (by norm_num))
  refine ⟨hx200, ?_⟩
  have hcont : ContinuousAt (fun y => ‖η y‖) x :=
    (hη.continuousAt (isOpen_ball.mem_nhds hx200)).norm
  have hfreq : ∃ᶠ y in 𝓝 x, ‖η y‖ ≤ 9 :=
    (mem_closure_iff_frequently.mp (closure_mono inter_subset_right hcl))
  exact le_of_tendsto_of_frequently hcont.tendsto hfreq

end DifferentialGeometry.Geometry.Collapse
