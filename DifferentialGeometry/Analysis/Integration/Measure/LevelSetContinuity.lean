module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Topology.Order.AtTopBotIxx

public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Integration.Measure

theorem continuousAt_measure_lt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {q : X → ℝ} (hq : Measurable q) {R : ℝ}
    (hfin : μ {x | q x < R + 1} ≠ ⊤) (hnull : μ {x | q x = R} = 0) :
    ContinuousAt (fun r : ℝ => μ {x | q x < r}) R := by
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · let A : Iio R → Set X := fun s => {x | q x < (s : ℝ)}
    have hmono : Monotone A := by
      intro s t hst x hx
      change q x < (s : ℝ) at hx
      exact lt_of_lt_of_le hx hst
    have hunion : Set.iUnion (fun s : Iio R => A s) = {x | q x < R} := by
      ext x
      constructor
      · intro hx
        obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
        change q x < (s : ℝ) at hs
        exact lt_trans hs s.2
      · intro hx
        change q x < R at hx
        obtain ⟨s, hxs, hsR⟩ := exists_between hx
        exact mem_iUnion.mpr ⟨⟨s, hsR⟩, hxs⟩
    have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hunion] at hlim
    exact (tendsto_comp_coe_Iio_atTop (f := fun r : ℝ => μ {x | q x < r})
      (a := R)).mp hlim
  · let B : Ioi R → Set X := fun s => {x | q x < (s : ℝ)}
    have hmono : Monotone B := by
      intro s t hst x hx
      change q x < (s : ℝ) at hx
      exact lt_of_lt_of_le hx hst
    have hInter : Set.iInter (fun s : Ioi R => B s) = {x | q x ≤ R} := by
      ext x
      constructor
      · intro hx
        by_contra hle
        have hRq : R < q x := lt_of_not_ge hle
        obtain ⟨s, hRs, hsq⟩ := exists_between hRq
        have hsx : q x < (s : ℝ) := Set.mem_iInter.mp hx ⟨s, hRs⟩
        exact lt_asymm hsq hsx
      · intro hx
        change q x ≤ R at hx
        refine Set.mem_iInter.mpr ?_
        intro s
        change q x < (s : ℝ)
        exact lt_of_le_of_lt hx s.2
    have hnull' : μ {x | q x ≤ R} = μ {x | q x < R} := by
      have hset : {x | q x ≤ R} = {x | q x < R} ∪ {x | q x = R} := by
        ext x
        constructor
        · intro hx
          change q x ≤ R at hx
          rcases lt_or_eq_of_le hx with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr heq
        · rintro (hlt | heq)
          · change q x < R at hlt
            exact le_of_lt hlt
          · change q x = R at heq
            exact le_of_eq heq
      rw [hset, measure_union]
      · rw [hnull, add_zero]
      · rw [Set.disjoint_left]
        intro x hx hx'
        exact (ne_of_lt hx) hx'
      · exact hq (measurableSet_singleton R)
    have hBnull : ∀ s : Ioi R, NullMeasurableSet (B s) μ := fun _ =>
      (hq measurableSet_Iio).nullMeasurableSet
    have hfin' : ∃ s : Ioi R, μ (B s) ≠ ⊤ :=
      ⟨⟨R + 1, lt_add_one R⟩, by simpa [B] using hfin⟩
    have hlim := tendsto_measure_iInter_atBot (μ := μ) (s := B) hBnull hmono hfin'
    rw [hInter, hnull'] at hlim
    exact (tendsto_comp_coe_Ioi_atBot (f := fun r : ℝ => μ {x | q x < r})
      (a := R)).mp hlim

end DifferentialGeometry.Analysis.Integration.Measure
