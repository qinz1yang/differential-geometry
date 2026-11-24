module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

namespace DifferentialGeometry.Analysis.ODE

open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffOn_infty_of_hasDerivAt_of_contDiffWithinAt
    {v : ℝ → E → E} {z : ℝ → E} {J : Set ℝ} {V : Set (ℝ × E)}
    (hJ : IsOpen J)
    (hmem : ∀ t ∈ J, (t, z t) ∈ V)
    (hv : ∀ t ∈ J,
      ContDiffWithinAt ℝ ∞ (Function.uncurry v) V (t, z t))
    (hz : ∀ t ∈ J, HasDerivAt z (v t (z t)) t) :
    ContDiffOn ℝ ∞ z J := by
  have hdiff : DifferentiableOn ℝ z J := fun t ht =>
    (hz t ht).differentiableAt.differentiableWithinAt
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hdiff.continuousOn
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one]
    apply (contDiffOn_succ_iff_deriv_of_isOpen hJ).mpr
    refine ⟨hdiff, by simp, ?_⟩
    have hrhs : ContDiffOn ℝ n (fun t => v t (z t)) J := by
      intro t ht
      exact ((hv t ht).of_le (by simp)).comp t
        ((contDiffAt_id.prodMk (ih.contDiffAt (hJ.mem_nhds ht))).contDiffWithinAt)
        (fun s hs => hmem s hs)
    exact hrhs.congr (fun t ht => (hz t ht).deriv)

theorem contDiffOn_infty_of_hasDerivAt
    {v : ℝ → E → E} {z : ℝ → E} {J : Set ℝ}
    (hJ : IsOpen J)
    (hv : ∀ t ∈ J, ContDiffAt ℝ ∞ (Function.uncurry v) (t, z t))
    (hz : ∀ t ∈ J, HasDerivAt z (v t (z t)) t) :
    ContDiffOn ℝ ∞ z J := by
  exact contDiffOn_infty_of_hasDerivAt_of_contDiffWithinAt hJ
    (fun t _ => Set.mem_univ _) (fun t ht => (hv t ht).contDiffWithinAt) hz

end DifferentialGeometry.Analysis.ODE
