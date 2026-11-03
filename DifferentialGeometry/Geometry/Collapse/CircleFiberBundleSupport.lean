module

public import DifferentialGeometry.Topology.MetricSpace.Support

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped Topology

namespace DifferentialGeometry.Geometry.Collapse

theorem tsupport_subset_of_ball_enclosure {M F : Type*} [MetricSpace M] [NormedAddCommGroup F]
    {q : M} {η : M → F} {ζ : M → ℝ} (hη : ContinuousOn η (ball q 200))
    (h102 : ∀ x ∈ ball q 200, ‖η x‖ < 100 → x ∈ ball q 102)
    (hζ : ∀ x, ζ x ≠ 0 → x ∈ ball q 200 ∧ ‖η x‖ < 9) :
    tsupport ζ ⊆ {x | x ∈ ball q 200 ∧ ‖η x‖ ≤ 9} := by
  exact DifferentialGeometry.Topology.tsupport_subset_of_continuousOn_norm_lt
    (q := q) (eta := η) (zeta := ζ) (R := 200) (R' := 102) (r := 100) (s := 9)
    hη h102 hζ (by norm_num) (by norm_num)

end DifferentialGeometry.Geometry.Collapse
