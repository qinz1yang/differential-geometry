module

public import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotient

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem tsupport_sub_shift_subset_union {X : Type*} [AddGroup X] [TopologicalSpace X]
    [ContinuousAdd X] (v : X) (F : X → ℝ) :
    tsupport (fun x : X => F (x + v) - F x) ⊆
      tsupport F ∪ {x : X | x + v ∈ tsupport F} := by
  have hclosed : IsClosed (tsupport F ∪ {x : X | x + v ∈ tsupport F}) :=
    (isClosed_tsupport F).union
      ((isClosed_tsupport F).preimage (continuous_id.add continuous_const))
  refine closure_minimal ?_ hclosed
  intro x hx
  rw [Function.mem_support] at hx
  by_cases hx0 : F x = 0
  · right
    by_contra hxv
    apply hx
    have hxv0 : F (x + v) = 0 := by
      by_contra h
      exact hxv (subset_tsupport F (by
        rw [Function.mem_support]
        exact h))
    rw [hxv0, hx0, sub_zero]
  · left
    exact subset_tsupport F (by
      rw [Function.mem_support]
      exact hx0)

theorem tsupport_sub_shift_subset_cthickening {X : Type*} [NormedAddCommGroup X]
    (v : X) (F : X → ℝ) :
    tsupport (fun x : X => F (x + v) - F x) ⊆ Metric.cthickening ‖v‖ (tsupport F) := by
  refine (tsupport_sub_shift_subset_union v F).trans ?_
  intro x hx
  rcases hx with hx | hx
  · exact Metric.self_subset_cthickening (tsupport F) hx
  · exact Metric.mem_cthickening_of_dist_le x (x + v) ‖v‖ (tsupport F) hx (by
      rw [dist_eq_norm]
      have hsub : x - (x + v) = -v := by abel
      rw [hsub, norm_neg])

omit [NeZero d] in
theorem hasCompactSupport_translate_of_hasCompactSupport
    {v : E → ℝ} (hv : HasCompactSupport v) (k : Fin d) (h : ℝ) :
    HasCompactSupport
      (DifferentialGeometry.Analysis.Sobolev.translate k h v) := by
  let φ : E ≃ₜ E := Homeomorph.addRight (h • EuclideanSpace.single k 1)
  have heq :
      DifferentialGeometry.Analysis.Sobolev.translate k h v = v ∘ φ := by
    funext x
    rfl
  rw [heq]
  exact hv.comp_homeomorph φ

omit [NeZero d] in
theorem hasCompactSupport_diffQuot_of_hasCompactSupport
    {v : E → ℝ} (hv : HasCompactSupport v) (k : Fin d) (h : ℝ) :
    HasCompactSupport
      (DifferentialGeometry.Analysis.Sobolev.diffQuot k h v) := by
  by_cases hh : h = 0
  · subst hh
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_zero_h]
    exact HasCompactSupport.zero
  · have heq :
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h v =
          (h⁻¹ : ℝ) •
            (DifferentialGeometry.Analysis.Sobolev.translate k h v - v) := by
      funext x
      rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := d) k hh v x]
      change (v (x + h • EuclideanSpace.single k 1) - v x) / h =
        h⁻¹ • (v (x + h • EuclideanSpace.single k 1) - v x)
      rw [div_eq_inv_mul, smul_eq_mul]
    rw [heq]
    have h_translate :
        HasCompactSupport
          (DifferentialGeometry.Analysis.Sobolev.translate k h v) :=
      hasCompactSupport_translate_of_hasCompactSupport (d := d) hv k h
    have h_diff :
        HasCompactSupport
          (DifferentialGeometry.Analysis.Sobolev.translate k h v - v) :=
      h_translate.sub hv
    exact h_diff.smul_left

end DifferentialGeometry.Analysis.Sobolev
