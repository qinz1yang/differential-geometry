module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.TangentCone.Prod

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem derivWithin_slice_eq_fderivWithin_apply
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ × ℝ → G} {J : Set ℝ} {x t : ℝ} (ht : t ∈ J)
    {F' : (ℝ × ℝ) →L[ℝ] G} (hF : HasFDerivWithinAt F F' (univ ×ˢ J) (x, t)) :
    derivWithin (fun y : ℝ => F (y, t)) univ x = F' (1, 0) := by
  have hγ : HasFDerivWithinAt (fun y : ℝ => (y, t)) ((1 : ℝ →L[ℝ] ℝ).prod 0) univ x :=
    (hasFDerivWithinAt_id x univ).prodMk (hasFDerivWithinAt_const t x univ)
  have hst : Set.MapsTo (fun y : ℝ => (y, t)) univ ((univ : Set ℝ) ×ˢ J) :=
    fun y _ => ⟨mem_univ y, ht⟩
  have hcomp : HasDerivWithinAt (fun y : ℝ => F (y, t))
      ((F'.comp ((1 : ℝ →L[ℝ] ℝ).prod 0)) 1) univ x := (hF.comp x hγ hst).hasDerivWithinAt
  rw [hcomp.derivWithin uniqueDiffWithinAt_univ]
  simp

theorem iteratedDerivWithin_slice_eq_iteratedFDerivWithin_apply
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ × ℝ → G} {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ J)) :
    ∀ (n : ℕ) (x t : ℝ), t ∈ J →
      iteratedDerivWithin n (fun y : ℝ => F (y, t)) univ x =
        (iteratedFDerivWithin ℝ n F (univ ×ˢ J) (x, t)) (fun _ : Fin n => (1, 0)) := by
  intro n
  induction n with
  | zero =>
    intro x t ht
    simp
  | succ n IH =>
    intro x t ht
    rw [iteratedDerivWithin_succ]
    have hfun : iteratedDerivWithin n (fun y' : ℝ => F (y', t)) univ =
        fun y : ℝ => (iteratedFDerivWithin ℝ n F (univ ×ˢ J) (y, t))
          (fun _ : Fin n => (1, 0)) := by
      funext y
      exact IH y t ht
    rw [hfun]
    have hsJ : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ J) := UniqueDiffOn.prod uniqueDiffOn_univ hJ
    have hnum : ((n : ℕ) : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)
    have hmt : (x, t) ∈ (univ : Set ℝ) ×ˢ J := ⟨mem_univ x, ht⟩
    have hins : UniqueDiffOn ℝ (insert (x, t) (univ ×ˢ J)) := by
      rw [insert_eq_of_mem hmt]
      exact hsJ
    have hdiff : HasFDerivWithinAt (iteratedFDerivWithin ℝ n F (univ ×ˢ J))
        (fderivWithin ℝ (iteratedFDerivWithin ℝ n F (univ ×ˢ J)) (univ ×ˢ J) (x, t))
        (univ ×ˢ J) (x, t) :=
      ((hF (x, t) ⟨mem_univ x, ht⟩).differentiableWithinAt_iteratedFDerivWithin hnum hins)
        |>.hasFDerivWithinAt
    have happ := hdiff.continuousMultilinear_apply_const (fun _ : Fin n => (1, 0))
    rw [derivWithin_slice_eq_fderivWithin_apply ht happ]
    have htail : (Fin.tail (fun _ : Fin (n + 1) => ((1 : ℝ), (0 : ℝ))) : Fin n → ℝ × ℝ) =
        fun _ => ((1 : ℝ), (0 : ℝ)) := by
      funext i
      rfl
    simp only [ContinuousLinearMap.flipMultilinear_apply_apply, iteratedFDerivWithin_succ_apply_left,
      htail]

end DifferentialGeometry.Analysis
