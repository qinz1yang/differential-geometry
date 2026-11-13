module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Bounded
public import DifferentialGeometry.Geometry.Metric.FlatTorus.RiemannianMetric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped BigOperators ENNReal

namespace DifferentialGeometry.FlatTorus

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] torusMetricSpace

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


theorem latticeVec_norm_ge (Λ : LatticePeriods) {f : ℝ} (hf0 : 0 < f)
    (hf : ∀ i, f ≤ Λ.L i) (n : TorusGroup Λ) (hn : n ≠ 1) :
    f ≤ ‖LatticePeriods.latticeVec Λ n‖ := by
  by_contra hlt0
  have hlt := not_le.mp hlt0
  apply hn
  apply LatticePeriods.latticeVec_injective Λ
  rw [LatticePeriods.latticeVec_one]
  ext i
  have h1 := abs_toInts_mul_le_norm Λ n i
  by_contra hne
  have hz : (n.toInts i : ℤ) ≠ 0 := by
    intro h0
    apply hne
    simp [LatticePeriods.latticeVec_apply, h0]
  have h2 : (1 : ℝ) ≤ |((n.toInts i : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have h3 := hf i
  nlinarith [Λ.pos i]

theorem dist_torPi_eq (Λ : LatticePeriods) {f : ℝ} (hf0 : 0 < f) (hf : ∀ i, f ≤ Λ.L i)
    {y y' : E3} (h : ‖y - y'‖ < f / 2) :
    dist (torPi Λ y) (torPi Λ y') = ‖y - y'‖ := by
  refine le_antisymm (dist_le_of_edist_le Λ _ _ _ (norm_nonneg _)
    (edist_torPi_le Λ y y')) ?_
  refine le_dist_of_ofReal_le Λ _ _ _ (le_edist_torPi Λ y y' _ fun n => ?_)
  by_cases h1 : n = 1
  · subst h1
    rw [LatticePeriods.latticeVec_one, add_zero]
  · have h2 := latticeVec_norm_ge Λ hf0 hf n h1
    have e : LatticePeriods.latticeVec Λ n =
        (y - y') - (y - (y' + LatticePeriods.latticeVec Λ n)) := by abel
    have h3 := norm_sub_le (y - y') (y - (y' + LatticePeriods.latticeVec Λ n))
    rw [← e] at h3
    linarith

end DifferentialGeometry.FlatTorus
