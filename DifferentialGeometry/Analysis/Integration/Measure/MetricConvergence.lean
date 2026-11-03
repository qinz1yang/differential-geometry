module

public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

theorem tendsto_lintegral_of_local_uniform_and_tight
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [SigmaCompactSpace α]
    {β : ℕ → Type*} [∀ i, MeasurableSpace (β i)]
    (mus : ∀ i, Measure (β i)) (fs : ∀ i, β i → ℝ≥0∞)
    (sets : ∀ i, Set α → Set (β i)) (mu : Measure α) (f : α → ℝ≥0∞)
    {b : ℝ≥0∞}
    (hlocal : ∀ K : Set α, IsCompact K →
      Tendsto (fun i => ∫⁻ y in sets i K, fs i y ∂mus i) atTop
        (𝓝 (∫⁻ x in K, f x ∂mu)))
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set α, IsCompact K ∧
      ∀ᶠ i in atTop,
        ∫⁻ y, fs i y ∂mus i ≤ ∫⁻ y in sets i K, fs i y ∂mus i + ε)
    (htotal : Tendsto (fun i => ∫⁻ y, fs i y ∂mus i) atTop (𝓝 b)) :
    ∫⁻ x, f x ∂mu = b := by
  apply le_antisymm
  · calc
      (∫⁻ x, f x ∂mu) = ∫⁻ x in ⋃ n, compactCovering α n, f x ∂mu := by
        rw [iUnion_compactCovering, setLIntegral_univ]
      _ = ⨆ n, ∫⁻ x in compactCovering α n, f x ∂mu :=
        setLIntegral_iUnion_of_directed f (fun m n => ⟨max m n,
          compactCovering_subset α (le_max_left _ _),
          compactCovering_subset α (le_max_right _ _)⟩)
      _ ≤ b := iSup_le fun n => by
        apply le_of_tendsto_of_tendsto (hlocal _ (isCompact_compactCovering α n)) htotal
        exact Eventually.of_forall fun i => setLIntegral_le_lintegral _ _
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨K, hK, htail⟩ := htight (ε : ℝ≥0∞) (ENNReal.coe_pos.mpr hε)
    have hle : ∀ᶠ i in atTop,
        (∫⁻ y, fs i y ∂mus i) ≤
          (∫⁻ y in sets i K, fs i y ∂mus i) + (ε : ℝ≥0∞) := htail
    have hb_le := le_of_tendsto_of_tendsto htotal
      ((hlocal K hK).add tendsto_const_nhds) hle
    exact hb_le.trans (add_le_add (setLIntegral_le_lintegral _ _) le_rfl)

end MeasureTheory

end
