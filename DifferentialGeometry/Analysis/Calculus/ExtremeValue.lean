module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Calculus

open Set

theorem exists_maximal_bad_point_good_above_double
    {X : Type*} {u : X → ℝ → ℝ} {Good : X → ℝ → Prop} {q T η K : ℝ}
    (hq : 0 ≤ q)
    (hK : ∀ t ∈ Icc T (T + η), ∀ x, u x t ≤ K)
    (hbad : ∃ x t, T ≤ t ∧ t < T + η ∧ q < u x t ∧ ¬ Good x t) :
    ∃ x1 t1, T ≤ t1 ∧ t1 < T + η ∧ q < u x1 t1 ∧ ¬ Good x1 t1 ∧
      ∀ y t, T ≤ t → t ≤ t1 → 2 * u x1 t1 ≤ u y t → Good y t := by
  obtain ⟨x0, t0, hT0, hη0, hq0, hbad0⟩ := hbad
  let B : Set ℝ := {r | ∃ x t, T ≤ t ∧ t ≤ t0 ∧ q < u x t ∧ ¬ Good x t ∧ u x t = r}
  have hmem : u x0 t0 ∈ B := ⟨x0, t0, hT0, le_rfl, hq0, hbad0, rfl⟩
  have hbdd : BddAbove B := by
    refine ⟨K, ?_⟩
    rintro r ⟨x, t, hTt, htt0, -, -, rfl⟩
    exact hK t ⟨hTt, htt0.trans hη0.le⟩ x
  have hle : u x0 t0 ≤ sSup B := le_csSup hbdd hmem
  have hhalf : sSup B / 2 < sSup B := by linarith
  obtain ⟨r, hrB, hr⟩ := exists_lt_of_lt_csSup ⟨_, hmem⟩ hhalf
  obtain ⟨x1, t1, hTt1, ht1t0, hq1, hbad1, rfl⟩ := hrB
  refine ⟨x1, t1, hTt1, ht1t0.trans_lt hη0, hq1, hbad1, ?_⟩
  intro y t hTt htt1 hdouble
  by_contra hgood
  have hqy : q < u y t := by linarith
  have hyB : u y t ∈ B := ⟨y, t, hTt, htt1.trans ht1t0, hqy, hgood, rfl⟩
  have hyle := le_csSup hbdd hyB
  linarith

end DifferentialGeometry.Analysis.Calculus
