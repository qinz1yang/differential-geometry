module

public import Mathlib.Topology.EMetricSpace.Lipschitz

@[expose] public section

section

set_option autoImplicit false

open Set

open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Topology

theorem lipschitzWith_comp_of_lipschitzOn_range {X Y Z : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]
    {r : X → Y} {s : Set Y} {L : ℝ≥0} (hr : LipschitzWith L r)
    (hrs : MapsTo r Set.univ s) {f : Y → Z} {K : ℝ≥0}
    (hf : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist x y) :
    LipschitzWith (K * L) (f ∘ r) := by
  intro x y
  calc
    edist (f (r x)) (f (r y)) ≤ (K : ℝ≥0∞) * edist (r x) (r y) :=
      hf (r x) (hrs (Set.mem_univ x)) (r y) (hrs (Set.mem_univ y))
    _ ≤ (K : ℝ≥0∞) * ((L : ℝ≥0∞) * edist x y) :=
      mul_le_mul_of_nonneg_left (hr x y) zero_le
    _ = ((K * L : ℝ≥0) : ℝ≥0∞) * edist x y := by
      rw [ENNReal.coe_mul, mul_assoc]

end Topology
end DifferentialGeometry

end
