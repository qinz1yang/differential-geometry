module

public import Mathlib.Topology.MetricSpace.Cover

@[expose] public section

open scoped NNReal ENNReal

namespace DifferentialGeometry
namespace Topology

theorem not_infinite_uniformly_separated_of_totally_bounded
    {X : Type*} [PseudoEMetricSpace X] {K : Set X} (hK : TotallyBounded K)
    {p : ℕ → X} (hp : ∀ n, p n ∈ K) {r : ℝ≥0} (hr : 0 < r)
    (hsep : ∀ i j, i ≠ j → (r : ℝ≥0∞) ≤ edist (p i) (p j)) : False := by
  classical
  obtain ⟨T, _, hT, hcover⟩ := Metric.exists_finite_isCover_of_totallyBounded
    (show r / 4 ≠ 0 by positivity) hK
  let f : ℕ → T := fun n => ⟨(hcover (hp n)).choose, (hcover (hp n)).choose_spec.1⟩
  have hf (n : ℕ) : edist (p n) (f n) ≤ (r / 4 : ℝ≥0) :=
    (hcover (hp n)).choose_spec.2
  let : Finite T := hT.to_subtype
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hdist : edist (p i) (p j) ≤ (r / 4 : ℝ≥0) + (r / 4 : ℝ≥0) := by
    apply (edist_triangle (p i) (f i) (p j)).trans
    rw [heq, edist_comm (f j : X) (p j)]
    exact add_le_add (by simpa only [heq] using hf i) (hf j)
  have hsmall : ((r / 4 : ℝ≥0) : ℝ≥0∞) + (r / 4 : ℝ≥0) < (r : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]
    exact_mod_cast (show r / 4 + r / 4 < r by
      have hrR : (0 : ℝ) < r := hr
      change (r : ℝ) / 4 + (r : ℝ) / 4 < r
      linarith)
  exact (not_lt_of_ge (hsep i j hij)) (hdist.trans_lt hsmall)

end Topology
end DifferentialGeometry
