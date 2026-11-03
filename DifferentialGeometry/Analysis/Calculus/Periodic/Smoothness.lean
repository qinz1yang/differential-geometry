module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Function.Periodic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_of_contDiffAt_Ico {f : ℝ → F} {T : ℝ} {n : ℕ∞ω}
    (hper : Function.Periodic f T) (hT : 0 < T)
    (hlocal : ∀ x ∈ Ico (0 : ℝ) T, ContDiffAt ℝ n f x) :
    ContDiff ℝ n f := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hmem : x - (⌊x / T⌋ : ℝ) * T ∈ Ico (0 : ℝ) T :=
    ⟨Int.sub_floor_div_mul_nonneg x hT, Int.sub_floor_div_mul_lt x hT⟩
  have hc : ContDiffAt ℝ n (fun y : ℝ => f (y - (⌊x / T⌋ : ℝ) * T)) x :=
    (hlocal _ hmem).comp x ((contDiff_id.sub contDiff_const).contDiffAt)
  apply hc.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun y => (hper.sub_int_mul_eq ⌊x / T⌋).symm

end Function.Periodic
