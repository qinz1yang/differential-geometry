module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.MeasurableSpace.Basic

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem measurable_of_eq_on_withTop_levels {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (cost : X → WithTop ℝ)
    (density : X → ℝ≥0∞) (f : ℝ → ℝ≥0∞)
    (hclosed : ∀ c : ℝ, IsClosed {q | cost q ≤ (c : WithTop ℝ)})
    (hf : Measurable f) (hzero : ∀ q, cost q = ⊤ → density q = 0)
    (hfinite : ∀ q (r : ℝ), cost q = (r : WithTop ℝ) → density q = f r) :
    Measurable density := by
  classical
  have htop : MeasurableSet {q | cost q = ⊤} := by
    have hset : {q | cost q = ⊤} = ⋂ n : ℕ, {q | cost q ≤ ((n : ℝ) : WithTop ℝ)}ᶜ := by
      ext q
      simp only [mem_iInter, mem_compl_iff]
      refine ⟨fun h n hn => ?_, fun h => ?_⟩
      · have h' : cost q = ⊤ := h
        have hn' : cost q ≤ ((n : ℝ) : WithTop ℝ) := hn
        rw [h'] at hn'
        exact WithTop.coe_ne_top (top_le_iff.mp hn')
      · by_contra hne
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
        obtain ⟨n, hn⟩ := exists_nat_ge r
        exact h n (show cost q ≤ _ by rw [← hr]; exact WithTop.coe_le_coe.mpr hn)
    rw [hset]
    exact MeasurableSet.iInter fun n => (hclosed n).measurableSet.compl
  have hreal : Measurable fun q => WithTop.untopD 0 (cost q) := by
    apply measurable_of_Iic
    intro c
    have hset : (fun q => WithTop.untopD 0 (cost q)) ⁻¹' Iic c =
        {q | cost q ≤ (c : WithTop ℝ)} ∪ ({q | cost q = ⊤} ∩ {_q | 0 ≤ c}) := by
      ext q
      change WithTop.untopD 0 (cost q) ≤ c ↔ cost q ≤ (c : WithTop ℝ) ∨ (cost q = ⊤ ∧ 0 ≤ c)
      by_cases h : cost q = ⊤
      · simp [h]
      · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h
        rw [← hr]
        simp
    rw [hset]
    exact (hclosed c).measurableSet.union (htop.inter (MeasurableSet.const _))
  have hform : density = fun q => if cost q = ⊤ then 0 else f (WithTop.untopD 0 (cost q)) := by
    funext q
    by_cases h : cost q = ⊤
    · rw [ite_eq_left h]
      exact hzero q h
    · rw [ite_eq_right h]
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h
      rw [← hr, WithTop.untopD_coe]
      exact hfinite q r hr.symm
  rw [hform]
  exact Measurable.ite htop measurable_const (hf.comp hreal)

end DifferentialGeometry.Analysis
