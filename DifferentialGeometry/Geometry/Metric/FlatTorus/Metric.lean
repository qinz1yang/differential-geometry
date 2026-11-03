module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped BigOperators

namespace DifferentialGeometry.FlatTorus

variable {ι : Type*} [Fintype ι]

theorem norm_le_sum_of_abs_coord_le {x : EuclideanSpace ℝ ι} {L : ι → ℝ}
    (hL : ∀ i, 0 ≤ L i) (hx : ∀ i, |x i| ≤ L i) :
    ‖x‖ ≤ ∑ i, L i := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => hL i, ?_⟩
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ i, L i ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ ≤ (∑ i, L i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hL i

theorem diam_le_sum_periods {X : Type*} [MetricSpace X] {L : ι → ℝ}
    (hL : ∀ i, 0 < L i) (π : EuclideanSpace ℝ ι → X)
    (hπ1 : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hbox : ∀ x, ∃ y, ‖y‖ ≤ ∑ i, L i ∧ π y = x) :
    Metric.diam (univ : Set X) ≤ 2 * ∑ i, L i := by
  have hLsum : 0 ≤ ∑ i, L i := Finset.sum_nonneg fun i _ => (hL i).le
  refine Metric.diam_le_of_forall_dist_le (by linarith) fun x _ y _ => ?_
  obtain ⟨x', hx', hx'x⟩ := hbox x
  obtain ⟨y', hy', hy'y⟩ := hbox y
  rw [← hx'x, ← hy'y]
  refine (hπ1 x' y').trans ?_
  rw [dist_eq_norm]
  calc ‖x' - y'‖ ≤ ‖x'‖ + ‖y'‖ := norm_sub_le _ _
    _ ≤ ∑ i, L i + ∑ i, L i := add_le_add hx' hy'
    _ = 2 * ∑ i, L i := by ring

end DifferentialGeometry.FlatTorus
