module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace ContDiff

namespace DifferentialGeometry.Analysis

theorem abs_derivWithin_parabolic_le {φ : ℝ → ℝ} {t Q C s : ℝ}
    (hQ : 0 < Q) (hC : 0 ≤ C)
    (hb : |derivWithin φ (Iic (t + s / Q)) (t + s / Q)| ≤ C * φ (t + s / Q) ^ 2) :
    |derivWithin (fun s' => Q⁻¹ * φ (t + s' / Q)) (Iic s) s| ≤
      C * (Q⁻¹ * φ (t + s / Q)) ^ 2 := by
  have htime : HasDerivAt (fun s' : ℝ => t + s' / Q) Q⁻¹ s := by
    have hh : HasDerivAt (fun s' : ℝ => s' / Q) (1 / Q) s := (hasDerivAt_id s).div_const Q
    rw [one_div] at hh
    exact hh.const_add t
  have hmaps : MapsTo (fun s' : ℝ => t + s' / Q) (Iic s) (Iic (t + s / Q)) := by
    intro s' hs'
    have : s' / Q ≤ s / Q := div_le_div_of_nonneg_right hs' hQ.le
    change t + s' / Q ≤ t + s / Q
    linarith
  by_cases hd : DifferentiableWithinAt ℝ φ (Iic (t + s / Q)) (t + s / Q)
  · have hcomp : HasDerivWithinAt (fun s' : ℝ => φ (t + s' / Q))
        (derivWithin φ (Iic (t + s / Q)) (t + s / Q) * Q⁻¹) (Iic s) s :=
      hd.hasDerivWithinAt.comp_of_eq s htime.hasDerivWithinAt hmaps rfl
    rw [((hcomp.const_mul Q⁻¹).derivWithin (uniqueDiffWithinAt_Iic s))]
    have hQi : 0 < Q⁻¹ := inv_pos.mpr hQ
    rw [abs_mul, abs_mul, abs_of_pos hQi]
    calc Q⁻¹ * (|derivWithin φ (Iic (t + s / Q)) (t + s / Q)| * Q⁻¹)
        ≤ Q⁻¹ * (C * φ (t + s / Q) ^ 2 * Q⁻¹) := by gcongr
      _ = C * (Q⁻¹ * φ (t + s / Q)) ^ 2 := by ring
  · have hnd : ¬ DifferentiableWithinAt ℝ (fun s' => Q⁻¹ * φ (t + s' / Q)) (Iic s) s := by
      intro hg
      apply hd
      have hback : HasDerivAt (fun v : ℝ => (v - t) * Q) Q (t + s / Q) := by
        simpa using ((hasDerivAt_id (t + s / Q)).sub_const t).mul_const Q
      have hmaps' : MapsTo (fun v : ℝ => (v - t) * Q) (Iic (t + s / Q)) (Iic s) := by
        intro v hv
        have hv' : v - t ≤ s / Q := by change v ≤ t + s / Q at hv; linarith
        change (v - t) * Q ≤ s
        calc (v - t) * Q ≤ s / Q * Q := mul_le_mul_of_nonneg_right hv' hQ.le
          _ = s := div_mul_cancel₀ s hQ.ne'
      have hpt : (t + s / Q - t) * Q = s := by field_simp; ring
      have hg' : DifferentiableWithinAt ℝ (fun s' => Q⁻¹ * φ (t + s' / Q)) (Iic s)
          ((t + s / Q - t) * Q) := by rw [hpt]; exact hg
      have h1 : DifferentiableWithinAt ℝ
          (fun v => Q * (Q⁻¹ * φ (t + (v - t) * Q / Q))) (Iic (t + s / Q)) (t + s / Q) :=
        (hg'.comp (t + s / Q) hback.differentiableAt.differentiableWithinAt hmaps').const_mul Q
      have key : ∀ v, Q * (Q⁻¹ * φ (t + (v - t) * Q / Q)) = φ v := fun v => by
        rw [mul_div_cancel_right₀ _ hQ.ne', add_sub_cancel, ← mul_assoc, mul_inv_cancel₀ hQ.ne',
          one_mul]
      exact h1.congr (fun v _ => (key v).symm) (key _).symm
    rw [derivWithin_zero_of_not_differentiableWithinAt hnd, abs_zero]
    positivity

theorem norm_lt_one_of_inner_fderiv_pos
    {G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {z : EuclideanSpace ℝ (Fin 2)} {η : ℝ}
    (hd : ∀ s ∈ Ioo (-η) η, DifferentiableAt ℝ G (z, s))
    (hpos : ∀ s ∈ Ioo (-η) η, 0 < inner ℝ (G (z, s)) (fderiv ℝ G (z, s) (0, 1)))
    (h0 : ‖G (z, 0)‖ = 1) {s : ℝ} (hs : s ∈ Ioo (-η) 0) : ‖G (z, s)‖ < 1 := by
  have hη : 0 < η := by linarith [hs.1, hs.2]
  have hder : ∀ x ∈ Ioo (-η) η, HasDerivAt (fun s : ℝ => ‖G (z, s)‖ ^ 2)
      (2 * inner ℝ (G (z, x)) (fderiv ℝ G (z, x) (0, 1))) x := by
    intro x hx
    have h1 : HasFDerivAt (fun s : ℝ => ‖G (z, s)‖ ^ 2)
        (2 • (innerSL ℝ (G (z, x))).comp ((fderiv ℝ G (z, x)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))) x :=
      ((hd x hx).hasFDerivAt.comp x (hasFDerivAt_prodMk_right z x)).norm_sq
    have h2 := h1.hasDerivAt
    have h3 : (2 • (innerSL ℝ (G (z, x))).comp ((fderiv ℝ G (z, x)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))) (1 : ℝ) =
        2 * inner ℝ (G (z, x)) (fderiv ℝ G (z, x) (0, 1)) := by
      change (2 : ℕ) • inner ℝ (G (z, x)) (fderiv ℝ G (z, x) (0, 1)) = _
      rw [two_nsmul]
      ring
    rwa [h3] at h2
  have hmono : StrictMonoOn (fun s : ℝ => ‖G (z, s)‖ ^ 2) (Ioo (-η) η) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-η) η)
    · exact fun x hx => (hder x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hder x hx).deriv]
      exact mul_pos two_pos (hpos x hx)
  have hlt := hmono ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith, hη⟩ hs.2
  simp only [h0, one_pow] at hlt
  have := norm_nonneg (G (z, s))
  nlinarith

theorem hasDerivAt_section {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) (x : ℝ) :
    HasDerivAt (fun y => f (p, y)) (fderiv ℝ f (p, x) (0, 1)) x := by
  have hd : DifferentiableAt ℝ f (p, x) := hf.differentiable (by simp) _
  have hs : HasDerivAt (fun y : ℝ => (p, y)) ((0 : ℝ × ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x p).prodMk (hasDerivAt_id x)
  exact hd.hasFDerivAt.comp_hasDerivAt x hs

theorem deriv_section {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) (x : ℝ) :
    deriv (fun y => f (p, y)) x = fderiv ℝ f (p, x) (0, 1) :=
  (hasDerivAt_section hf p x).deriv

end DifferentialGeometry.Analysis
