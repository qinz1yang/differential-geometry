module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Real

theorem tan_arctan_sub_strictMono {τ : ℝ} (hτ : 0 ≤ τ) :
    StrictMonoOn (fun x : ℝ => (x - τ) / (1 + τ * x)) (Set.Ici 0) ∧
      ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun y : ℝ => (y - τ) / (1 + τ * y))
        ((1 + τ ^ 2) / (1 + τ * x) ^ 2) x := by
  have hderiv : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun y : ℝ => (y - τ) / (1 + τ * y))
      ((1 + τ ^ 2) / (1 + τ * x) ^ 2) x := by
    intro x hx
    have hden : 1 + τ * x ≠ 0 := by positivity
    have hnum : HasDerivAt (fun y : ℝ => y - τ) 1 x :=
      (hasDerivAt_id x).sub_const τ
    have hden' : HasDerivAt (fun y : ℝ => 1 + τ * y) τ x := by
      simpa using ((hasDerivAt_id x).const_mul τ).const_add 1
    convert hnum.div hden' hden using 1
    ring
  refine ⟨strictMonoOn_of_hasDerivWithinAt_pos (D := Set.Ici 0)
    (f := fun x : ℝ => (x - τ) / (1 + τ * x))
    (f' := fun x : ℝ => (1 + τ ^ 2) / (1 + τ * x) ^ 2) (convex_Ici 0) ?_ ?_ ?_, hderiv⟩
  · intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa using hx
    exact (hderiv x hx0.le).hasDerivWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa using hx
    have hden : 0 < 1 + τ * x := by positivity
    exact div_pos (by positivity) (sq_pos_of_pos hden)

end Real

end
