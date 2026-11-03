module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Curvature

theorem exists_weighted_radial_selection
    {X : Type*} (S : Set X) (Q d : X → ℝ) {r Λ : ℝ}
    (hΛ : 0 < Λ) (hQ : BddAbove (Q '' S))
    (hgeom : ∀ x ∈ S, 0 < Q x ∧ 0 ≤ d x ∧ d x < r)
    (hseed : ∃ x ∈ S, Λ ≤ Q x * (r - d x) ^ 2) :
    ∃ x ∈ S, Λ / 2 < Q x * (r - d x) ^ 2 ∧
      (∀ y ∈ S, Q y * (r - d y) ^ 2 < 2 * (Q x * (r - d x) ^ 2)) ∧
      (∀ y ∈ S, d y ≤ d x + (r - d x) / 4 → Q y ≤ 4 * Q x) ∧
      Real.sqrt (Λ / 2) < Real.sqrt (Q x) * (r - d x) := by
  obtain ⟨x₀, hx₀, hseed₀⟩ := hseed
  have hne : S.Nonempty := ⟨x₀, hx₀⟩
  let score : X → ℝ := fun x => Q x * (r - d x) ^ 2
  obtain ⟨K, hK⟩ := hQ
  have hKpos : 0 < K := (hgeom x₀ hx₀).1.trans_le (hK ⟨x₀, hx₀, rfl⟩)
  have hbdd : BddAbove (score '' S) := by
    refine ⟨K * r ^ 2, ?_⟩
    rintro v ⟨x, hx, rfl⟩
    have hxg := hgeom x hx
    exact mul_le_mul (hK ⟨x, hx, rfl⟩)
      (pow_le_pow_left₀ (sub_pos.mpr hxg.2.2).le (by linarith [hxg.2.1]) 2)
      (sq_nonneg _) hKpos.le
  have hΛsup : Λ ≤ sSup (score '' S) :=
    hseed₀.trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  obtain ⟨v, hv, hvgt⟩ := exists_lt_of_lt_csSup (hne.image score)
    (show sSup (score '' S) / 2 < sSup (score '' S) by
      have : 0 < sSup (score '' S) := hΛ.trans_le hΛsup
      linarith)
  obtain ⟨x, hx, rfl⟩ := hv
  have hscore : Λ / 2 < score x := by
    have : Λ / 2 ≤ sSup (score '' S) / 2 := by linarith
    linarith
  have hxg := hgeom x hx
  have hmargin : 0 < r - d x := sub_pos.mpr hxg.2.2
  have hscoreBound (y : X) (hy : y ∈ S) : score y < 2 * score x :=
    (le_csSup hbdd ⟨y, hy, rfl⟩).trans_lt (by linarith)
  refine ⟨x, hx, hscore, fun y hy => hscoreBound y hy, ?_, ?_⟩
  · intro y hy hdy
    have hyg := hgeom y hy
    have hbuffer : 3 * (r - d x) / 4 ≤ r - d y := by linarith
    have hbuffer2 : 9 * (r - d x) ^ 2 / 16 ≤ (r - d y) ^ 2 := by
      convert pow_le_pow_left₀ (by positivity : 0 ≤ 3 * (r - d x) / 4) hbuffer 2 using 1
      ring
    have hh := mul_le_mul_of_nonneg_left hbuffer2 hyg.1.le
    have hb := hscoreBound y hy
    dsimp only [score] at hb
    have hsquare : 0 < (r - d x) ^ 2 := sq_pos_of_pos hmargin
    by_contra hn
    have hlarge : 4 * Q x < Q y := lt_of_not_ge hn
    have hprod := mul_pos (sub_pos.mpr hlarge) hsquare
    nlinarith
  · dsimp only [score] at hscore
    have hh := Real.sqrt_lt_sqrt (by positivity : 0 ≤ Λ / 2) hscore
    rwa [Real.sqrt_mul hxg.1.le, Real.sqrt_sq hmargin.le] at hh

end DifferentialGeometry.Geometry.Curvature
