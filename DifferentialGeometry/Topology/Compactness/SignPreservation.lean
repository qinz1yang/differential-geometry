module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function

namespace DifferentialGeometry.Topology

theorem snd_pos_of_fixes_zero {M : Type*} [TopologicalSpace M] {Φ : M × ℝ → M × ℝ}
    (hc : Continuous Φ) (hinj : Injective Φ) (hfix : ∀ q, Φ (q, 0) = (q, 0))
    {L : Set (M × ℝ)} (hL : IsCompact L) (hid : ∀ x, x ∉ L → Φ x = x)
    {y : M × ℝ} (hy : 0 < y.2) : 0 < (Φ y).2 := by
  obtain ⟨R, hR⟩ := (hL.image continuous_snd).bddAbove
  set T := max R y.2 + 1 with hTdef
  have hT : (y.1, T) ∉ L := fun h => by
    have h1 : T ≤ R := hR ⟨_, h, rfl⟩
    linarith [le_max_left R y.2]
  have hTpos : 0 < T := by linarith [le_max_right R y.2]
  have hne : ∀ t ∈ Ioi (0 : ℝ), (Φ (y.1, t)).2 ≠ 0 := by
    intro t ht h0
    have h1 : Φ (y.1, t) = Φ ((Φ (y.1, t)).1, 0) := by
      rw [hfix]
      exact Prod.ext rfl h0
    have h2 := congrArg Prod.snd (hinj h1)
    exact (ne_of_gt (show (0 : ℝ) < t from ht)) h2
  have hcont : ContinuousOn (fun t : ℝ => (Φ (y.1, t)).2) (Ioi 0) :=
    (continuous_snd.comp (hc.comp (continuous_const.prodMk continuous_id))).continuousOn
  by_contra hneg'
  have hneg : (Φ y).2 ≤ 0 := not_lt.mp hneg'
  have hmem : (0 : ℝ) ∈ Icc ((fun t : ℝ => (Φ (y.1, t)).2) y.2)
      ((fun t : ℝ => (Φ (y.1, t)).2) T) := by
    refine ⟨hneg, ?_⟩
    change (0 : ℝ) ≤ (Φ (y.1, T)).2
    rw [hid _ hT]
    exact hTpos.le
  obtain ⟨t, ht, ht0⟩ := isPreconnected_Ioi.intermediate_value
    (show y.2 ∈ Ioi (0 : ℝ) from hy) (show T ∈ Ioi (0 : ℝ) from hTpos) hcont hmem
  exact hne t ht ht0

theorem snd_nonneg_of_fixes_zero {M : Type*} [TopologicalSpace M] {Φ : M × ℝ → M × ℝ}
    (hc : Continuous Φ) (hinj : Injective Φ) (hfix : ∀ q, Φ (q, 0) = (q, 0))
    {L : Set (M × ℝ)} (hL : IsCompact L) (hid : ∀ x, x ∉ L → Φ x = x)
    {y : M × ℝ} (hy : 0 ≤ y.2) : 0 ≤ (Φ y).2 := by
  rcases hy.lt_or_eq with h | h
  · exact (snd_pos_of_fixes_zero hc hinj hfix hL hid h).le
  · have hy' : y = (y.1, 0) := Prod.ext rfl h.symm
    rw [hy', hfix]

end DifferentialGeometry.Topology
