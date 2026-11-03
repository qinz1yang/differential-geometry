module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import DifferentialGeometry.Geometry.Curvature.PointPicking

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_radial_curvature_selection
    {X : Type*} (S : Set X) (Q d : X → ℝ) {r Λ : ℝ}
    (hΛ : 0 < Λ) (hQ : BddAbove (Q '' S))
    (hgeom : ∀ x ∈ S, 0 < Q x ∧ 0 ≤ d x ∧ d x < r)
    (hseed : ∃ x ∈ S, Λ ≤ Q x * (r - d x) ^ 2) :
    ∃ x ∈ S, Λ / 2 < Q x * (r - d x) ^ 2 ∧
      (∀ y ∈ S, d y ≤ d x + (r - d x) / 4 → Q y ≤ 4 * Q x) ∧
      Real.sqrt (Λ / 2) < Real.sqrt (Q x) * (r - d x) := by
  obtain ⟨x, hx, hscore, -, hnear, hsqrt⟩ :=
    DifferentialGeometry.Geometry.Curvature.exists_weighted_radial_selection
      S Q d hΛ hQ hgeom hseed
  exact ⟨x, hx, hscore, hnear, hsqrt⟩

theorem scalar_le_two_of_age_cutoff {a t s α Q R : ℝ}
    (hα : 0 < α) (hQ : 0 < Q) (hage : α ≤ Q * (t - a))
    (hwindow : t - α / (2 * Q) ≤ s) (hcutoff : R * (s - a) ≤ α) :
    R ≤ 2 * Q := by
  have hδ : 0 < α / (2 * Q) := by positivity
  have he : (2 * Q) * (α / (2 * Q)) = α := by field_simp
  have hage' : α / (2 * Q) ≤ s - a := by
    have hh := mul_le_mul_of_nonneg_left hwindow hQ.le
    nlinarith
  by_contra hn
  have hR : 2 * Q < R := lt_of_not_ge hn
  have hp := mul_pos (sub_pos.mpr hR) hδ
  have hh := mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hage')
  nlinarith

end DifferentialGeometry.RicciFlow.LongTime
