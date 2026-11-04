module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

theorem strictMonoOn_div_of_pos_sub_mul_deriv {H : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hH : ∀ r ∈ s, 0 < H r)
    (hd : ∀ r ∈ s, HasDerivAt H (deriv H r) r)
    (hm : ∀ r ∈ s, 0 < H r - r * deriv H r) :
    StrictMonoOn (fun r => r / H r) s := by
  refine strictMonoOn_of_deriv_pos hs ?_ ?_
  · exact continuousOn_id.div (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hH r hr).ne')
  · intro x hx
    have hx' : x ∈ s := interior_subset hx
    have hHx : 0 < H x := hH x hx'
    have hder : deriv (fun r => r / H r) x =
        (H x - x * deriv H x) / H x ^ 2 := by
      have h := (hasDerivAt_id x).div (hd x hx') hHx.ne'
      rw [show (fun r : ℝ => r / H r) = (id : ℝ → ℝ) / H from rfl, h.deriv]
      simp only [id_eq]
      ring
    rw [hder]
    exact div_pos (hm x hx') (sq_pos_of_pos hHx)

theorem hasDerivAt_div {H : ℝ → ℝ} {r : ℝ} (hd : HasDerivAt H (deriv H r) r)
    (hH : H r ≠ 0) :
    HasDerivAt (fun t => t / H t) ((H r - r * deriv H r) / H r ^ 2) r := by
  have h := (hasDerivAt_id r).div hd hH
  convert h using 1
  · ext t
    rfl
  · simp only [id_eq]
    ring

end DifferentialGeometry
