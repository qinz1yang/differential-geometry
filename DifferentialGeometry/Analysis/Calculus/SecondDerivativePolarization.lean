module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem hasDerivAt_mixed_of_diagonal
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {B : V → V → ℝ}
    (hsymm : ∀ t v w, q t v w = q t w v)
    (hBquad : ∀ v w, B (v + w) (v + w) = B v v + 2 * B v w + B w w)
    (hdiag : ∀ v, HasDerivAt (fun t => q t v v) (2 * B v v) 0)
    (v w : V) :
    HasDerivAt (fun t => q t v w) (2 * B v w) 0 := by
  have hd := (((hdiag (v + w)).sub (hdiag v)).sub (hdiag w)).div_const 2
  have heq : (fun t => q t v w) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ((q t (v + w) (v + w) - q t v v - q t w w) / 2) := by
    apply Eventually.of_forall
    intro t
    let L : V →L[ℝ] V →L[ℝ] ℝ := q t
    have hsym : L w v = L v w := hsymm t w v
    change L v w = (L (v + w) (v + w) - L v v - L w w) / 2
    simp only [map_add, _root_.add_apply, hsym]
    ring
  apply (hd.congr_of_eventuallyEq heq).congr_deriv
  change ((2 * B (v + w) (v + w) - 2 * B v v) - 2 * B w w) / 2 = 2 * B v w
  rw [hBquad]
  ring

theorem hasDerivAt_deriv_mixed_of_diagonal
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hsymm : ∀ t v w, q t v w = q t w v)
    (hq : ∀ v w, ContDiffAt ℝ 1 (fun t => q t v w) 0)
    (hBsymm : ∀ v w, B v w = B w v)
    (hdiag : ∀ v, HasDerivAt (deriv (fun t => q t v v)) (2 * B v v) 0)
    (v w : V) :
    HasDerivAt (deriv (fun t => q t v w)) (2 * B v w) 0 := by
  have hdiff (a b : V) :
      ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s => q s a b) t :=
    ((hq a b).eventually (by norm_num)).mono fun t ht =>
      ht.differentiableAt (by norm_num)
  have hd := (((hdiag (v + w)).sub (hdiag v)).sub (hdiag w)).div_const 2
  have heq : (fun t => deriv (fun s => q s v w) t)
      =ᶠ[𝓝 (0 : ℝ)] fun t => (deriv (fun s => q s (v + w) (v + w)) t -
        deriv (fun s => q s v v) t - deriv (fun s => q s w w) t) / 2 := by
    filter_upwards [hdiff (v + w) (v + w), hdiff v v, hdiff w w] with t h1 h2 h3
    have hfun : (fun s => q s v w) =
        fun s => ((q s (v + w) (v + w) - q s v v - q s w w) / 2) := by
      funext s
      simp only [map_add, add_apply, hsymm s w v]
      ring
    have hA : HasDerivAt
        (fun s => q s (v + w) (v + w) - q s v v - q s w w)
        (deriv (fun s => q s (v + w) (v + w)) t -
          deriv (fun s => q s v v) t - deriv (fun s => q s w w) t) t :=
      (h1.hasDerivAt.sub h2.hasDerivAt).sub h3.hasDerivAt
    rw [hfun, (hA.div_const 2).deriv]
  apply (hd.congr_of_eventuallyEq heq).congr_deriv
  simp only [map_add, add_apply, hBsymm w v]
  ring

end DifferentialGeometry.Analysis
