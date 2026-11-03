module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology.Order

theorem exists_locallyConstant_stepFunction
    {ι : Type*} [LinearOrder ι] [Finite ι]
    {s : Set ℝ} {time : ι → ℝ} {stage : s → ι}
    (hstage_le : ∀ t : s, time (stage t) ≤ (t : ℝ))
    (hle_stage : ∀ (t : s) (j : ι), time j ≤ (t : ℝ) → j ≤ stage t)
    {τ : s} (hτ : ∀ j : ι, time j ≠ (τ : ℝ)) :
    ∃ δ > 0, ∀ t : s, |(t : ℝ) - (τ : ℝ)| < δ → stage t = stage τ := by
  classical
  have hfin : (range time).Finite := Set.finite_range time
  have hopen : IsOpen ((range time)ᶜ : Set ℝ) := hfin.isClosed.isOpen_compl
  have hτmem : (τ : ℝ) ∈ (range time)ᶜ := by
    rintro ⟨j, hj⟩
    exact hτ j hj
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (τ : ℝ) hτmem
  have hnot : ∀ j : ι, |time j - (τ : ℝ)| < δ → False := by
    intro j hj
    exact hball (by simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hj)
      ⟨j, rfl⟩
  refine ⟨δ, hδ, fun t ht => ?_⟩
  set j := stage τ with hj
  set j' := stage t with hj'
  have htj : time j ≤ (τ : ℝ) := hstage_le τ
  have htj' : time j' ≤ (t : ℝ) := hstage_le t
  rcases le_total (t : ℝ) (τ : ℝ) with hts | hst
  · have htδ : (τ : ℝ) - (t : ℝ) < δ := by
      have := (abs_lt.mp ht).1
      linarith
    have h1 : j' ≤ j := hle_stage τ j' (htj'.trans hts)
    have h2 : j ≤ j' := by
      by_contra hcon
      have htlt : (t : ℝ) < time j :=
        lt_of_not_ge fun hle => hcon (hle_stage t j hle)
      have hballj : |time j - (τ : ℝ)| < δ := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      exact hnot j hballj
    exact le_antisymm h1 h2
  · have htδ : (t : ℝ) - (τ : ℝ) < δ := (abs_lt.mp ht).2
    have h1 : j ≤ j' := hle_stage t j (htj.trans hst)
    have h2 : j' ≤ j := by
      by_contra hcon
      have htlt : (τ : ℝ) < time j' :=
        lt_of_not_ge fun hle => hcon (hle_stage τ j' hle)
      have hballj : |time j' - (τ : ℝ)| < δ := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      exact hnot j' hballj
    exact le_antisymm h2 h1

theorem exists_rightConstant_stepFunction
    {ι : Type*} [LinearOrder ι] [Finite ι]
    {s : Set ℝ} {time : ι → ℝ} {stage : s → ι}
    (hstage_le : ∀ t : s, time (stage t) ≤ (t : ℝ))
    (hle_stage : ∀ (t : s) (j : ι), time j ≤ (t : ℝ) → j ≤ stage t)
    (τ : s) :
    ∃ δ > 0, ∀ t : s, (τ : ℝ) ≤ (t : ℝ) → (t : ℝ) < (τ : ℝ) + δ →
      stage t = stage τ := by
  classical
  have hfin : (range time ∩ Ioi (τ : ℝ)).Finite :=
    (Set.finite_range time).inter_of_left _
  by_cases hne : (range time ∩ Ioi (τ : ℝ)).Nonempty
  · set m := hfin.toFinset.min' (by simpa using hne) with hm
    have hmmem : m ∈ range time ∩ Ioi (τ : ℝ) :=
      hfin.mem_toFinset.mp (Finset.min'_mem hfin.toFinset (by simpa using hne))
    have hτm : (τ : ℝ) < m := mem_Ioi.mp hmmem.2
    have hmle : ∀ y ∈ range time ∩ Ioi (τ : ℝ), m ≤ y := fun y hy =>
      Finset.min'_le _ _ (by simpa using hy)
    refine ⟨m - (τ : ℝ), by linarith, fun t hτt htm => ?_⟩
    apply le_antisymm
    · apply hle_stage τ
      by_contra hcon
      push Not at hcon
      have hmem : time (stage t) ∈ range time ∩ Ioi (τ : ℝ) :=
        ⟨mem_range_self _, hcon⟩
      have h2 := hmle _ hmem
      have h3 := hstage_le t
      linarith
    · exact hle_stage t (stage τ) ((hstage_le τ).trans hτt)
  · refine ⟨1, one_pos, fun t hτt _ => ?_⟩
    apply le_antisymm
    · apply hle_stage τ
      by_contra hcon
      push Not at hcon
      exact hne ⟨time (stage t), mem_range_self _, hcon⟩
    · exact hle_stage t (stage τ) ((hstage_le τ).trans hτt)

end DifferentialGeometry.Topology.Order
