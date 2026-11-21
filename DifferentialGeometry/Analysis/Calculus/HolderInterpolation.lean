module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Holder
public import DifferentialGeometry.Analysis.Schauder.Holder.Basic

@[expose] public section

section

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis.Calculus

theorem norm_taylor_remainder_le_of_holderOnWith_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : Convex ℝ s) {f : E → F} {C α : ℝ≥0}
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) (hDf : HolderOnWith C α (fderiv ℝ f) s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ ^ (1 + (α : ℝ)) := by
  by_cases hxy : y = x
  · subst y
    simp only [sub_self, map_zero, norm_zero]
    positivity
  have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hbound : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤
        C * ‖y - x‖ ^ (α : ℝ) := by
    intro z hz
    have hz' : z ∈ s := hs.segment_subset hx hy hz
    have hdist : dist z x ≤ ‖y - x‖ := by
      simpa only [dist_eq_norm] using norm_sub_le_of_mem_segment hz
    simpa only [dist_eq_norm] using hDf.dist_le_of_le hz' hx hdist
  have hmean := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (s := segment ℝ x y) (x := x) (y := y) (f := f)
    (C := (C : ℝ) * ‖y - x‖ ^ (α : ℝ))
    (φ := fderiv ℝ f x) (fun z hz => hf z (hs.segment_subset hx hy hz)) hbound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  calc
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤
        ((C : ℝ) * ‖y - x‖ ^ (α : ℝ)) * ‖y - x‖ := hmean
    _ = C * ‖y - x‖ ^ (1 + (α : ℝ)) := by
      rw [add_comm, Real.rpow_add hnorm, Real.rpow_one]
      ring

end DifferentialGeometry.Analysis.Calculus

end
end

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis.Calculus

theorem holderWith_iteratedFDeriv_of_norm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {u : E → F} (hu : ContDiff ℝ (m + 1) u) {C M : ℝ≥0}
    (hC : ∀ x, ‖iteratedFDeriv ℝ (m + 1) u x‖ ≤ C)
    (hM : ∀ x, ‖iteratedFDeriv ℝ m u x‖ ≤ M) {α : ℝ≥0}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    HolderWith (max (2 * M) C) α (iteratedFDeriv ℝ m u) := by
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ m u) :=
    hu.differentiable_iteratedFDeriv (n := ((m + 1 : ℕ) : ℕ∞))
      (by exact_mod_cast Nat.lt_succ_self m)
  have hlip : LipschitzWith C (iteratedFDeriv ℝ m u) := by
    refine lipschitzWith_of_nnnorm_fderiv_le hdiff ?_
    intro x
    change ‖fderiv ℝ (iteratedFDeriv ℝ m u) x‖ ≤ (C : ℝ)
    rw [norm_fderiv_iteratedFDeriv]
    exact hC x
  have hzero : HolderWith (2 * M) 0 (iteratedFDeriv ℝ m u) :=
    DifferentialGeometry.Analysis.Schauder.holderWith_zero_of_norm_le hM
  exact hzero.of_le_of_le hlip.holderWith hα0 hα1

theorem norm_fderiv_le_add_rpow_of_holderOnWith_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : Convex ℝ s) {f : E → F} {M C α : ℝ≥0}
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z) (hDf : HolderOnWith C α (fderiv ℝ f) s)
    (hfnorm : ∀ z ∈ s, ‖f z‖ ≤ M) {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ∈ s)
    (hstep : ∀ v : E, ‖v‖ = 1 → x + ε • v ∈ s) :
    ‖fderiv ℝ f x‖ ≤ 2 * M / ε + C * ε ^ (α : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
  · positivity
  intro v hv
  let y := x + ε • v
  have hy : y ∈ s := hstep v hv
  have hstepEq : y - x = ε • v := by simp [y]
  have hstepnorm : ‖y - x‖ = ε := by
    rw [hstepEq, norm_smul, Real.norm_of_nonneg hε.le, hv, mul_one]
  have htaylor :=
    norm_taylor_remainder_le_of_holderOnWith_fderiv hs hf hDf hx hy
  have hfunction : ‖f y - f x‖ ≤ 2 * M := by
    calc
      ‖f y - f x‖ ≤ ‖f y‖ + ‖f x‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hfnorm y hy) (hfnorm x hx)
      _ = 2 * M := by ring
  have hderivstep : ‖fderiv ℝ f x (y - x)‖ ≤
      2 * M + C * ε ^ (1 + (α : ℝ)) := by
    calc
      ‖fderiv ℝ f x (y - x)‖ ≤
          ‖f y - f x‖ + ‖(f y - f x) - fderiv ℝ f x (y - x)‖ :=
        norm_le_norm_add_norm_sub (f y - f x) (fderiv ℝ f x (y - x))
      _ ≤ 2 * M + C * ‖y - x‖ ^ (1 + (α : ℝ)) :=
        add_le_add hfunction htaylor
      _ = 2 * M + C * ε ^ (1 + (α : ℝ)) := by rw [hstepnorm]
  have hleft : ‖fderiv ℝ f x (y - x)‖ =
      ε * ‖fderiv ℝ f x v‖ := by
    rw [hstepEq, map_smul, norm_smul, Real.norm_of_nonneg hε.le]
  have hright : ε * (2 * M / ε + C * ε ^ (α : ℝ)) =
      2 * M + C * ε ^ (1 + (α : ℝ)) := by
    rw [mul_add, mul_div_cancel₀ _ hε.ne']
    congr 1
    calc
      ε * (C * ε ^ (α : ℝ)) =
          C * (ε ^ (1 : ℝ) * ε ^ (α : ℝ)) := by
        rw [Real.rpow_one]
        ring
      _ = C * ε ^ (1 + (α : ℝ)) := by
        rw [Real.rpow_add hε]
  have hmul : ε * ‖fderiv ℝ f x v‖ ≤
      ε * (2 * M / ε + C * ε ^ (α : ℝ)) := by
    rw [hright]
    simpa only [hleft] using hderivstep
  exact le_of_mul_le_mul_left hmul hε

end DifferentialGeometry.Analysis.Calculus
