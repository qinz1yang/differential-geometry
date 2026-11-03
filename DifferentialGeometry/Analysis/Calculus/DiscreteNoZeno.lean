module

public import DifferentialGeometry.Analysis.Calculus.FiniteTelescope
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

theorem finite_setOf_time_le_of_volume_loss (t : ℕ → ℝ) (_ht : StrictMono t)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ n, f (n + 1) + δ ≤ f n) :
    ∀ T : ℝ, {n : ℕ | t (n + 1) ≤ T}.Finite := by
  intro T
  refine (Set.finite_Iic (Nat.floor (f 0 / δ))).subset ?_
  intro n _
  have hbound := nsmul_le_of_forall_succ_add_le (α := ℝ) (N := n)
    (f := fun i : Fin (n + 1) => f i.val) (δ := δ)
    (fun i => hf i.val) (fun i => by simpa using hstep i.val)
  have hle : (n : ℝ) * δ ≤ f 0 := by simpa [nsmul_eq_mul] using hbound
  exact Nat.le_floor ((le_div_iff₀ hδ).mpr hle)

end DifferentialGeometry
