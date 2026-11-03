module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

private lemma exists_close_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E →L[ℝ] E →L[ℝ] ℝ) (hf : ContinuousAt f 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball (0 : E) r,
      ‖f z - f 0‖ ≤ (1 / 2 : ℝ) := by
  let : SeminormedAddCommGroup (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  obtain ⟨r, hr, hclose⟩ :=
    (Metric.continuousAt_iff (f := f) (a := (0 : E))).mp hf
      (1 / 2 : ℝ) (by norm_num)
  refine ⟨r, hr, fun z hz => ?_⟩
  have hnear := hclose (x := z) (Metric.mem_ball.mp hz)
  rw [dist_eq_norm] at hnear
  exact hnear.le

private lemma half_two_of_close
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G G₀ : E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ‖G - G₀‖ ≤ (1 / 2 : ℝ))
    (hG₀ : ∀ v : E, G₀ v v = ‖v‖ ^ 2) (v : E) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G v v ∧ G v v ≤ 2 * ‖v‖ ^ 2 := by
  have hdiff : (G - G₀) v v = G v v - ‖v‖ ^ 2 := by
    simp only [sub_apply, hG₀]
  have heval := ContinuousLinearMap.le_opNorm₂ (G - G₀) v v
  have habs : |G v v - ‖v‖ ^ 2| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    calc
      |G v v - ‖v‖ ^ 2| = ‖(G - G₀) v v‖ := by
        rw [hdiff, Real.norm_eq_abs]
      _ ≤ ‖G - G₀‖ * ‖v‖ * ‖v‖ := heval
      _ = ‖G - G₀‖ * ‖v‖ ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hG (sq_nonneg ‖v‖)
  obtain ⟨hlower, hupper⟩ := abs_le.mp habs
  constructor <;> nlinarith [sq_nonneg ‖v‖]

theorem exists_ball_innerProduct_equiv_of_continuousAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hG : ContinuousAt G 0)
    (hG0 : ∀ v, G 0 v v = ‖v‖ ^ 2) :
    ∃ r : ℝ, 0 < r ∧ ∀ z, ‖z‖ < r → ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G z v v ∧ G z v v ≤ 2 * ‖v‖ ^ 2 := by
  obtain ⟨r, hr, hclose⟩ := exists_close_ball G hG
  refine ⟨r, hr, fun z hz v => ?_⟩
  exact half_two_of_close (G z) (G 0) (hclose z (by simpa [Metric.mem_ball, dist_zero_right] using hz)) hG0 v

end DifferentialGeometry.Analysis.InnerProductSpace
