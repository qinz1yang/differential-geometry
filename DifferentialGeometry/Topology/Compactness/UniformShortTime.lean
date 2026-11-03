module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace DifferentialGeometry.Topology.Compactness

theorem exists_uniform_lower_bound_of_compact_of_tendsto_of_antitone
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ → ℝ≥0∞} {τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    (hlsc : ∀ τ, 0 < τ → τ < τ₁ → ∀ x ∈ K, LowerSemicontinuousAt (fun y => f y τ) x)
    (htend : ∀ x ∈ K, Tendsto (fun τ => f x τ) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hanti : ∀ x ∈ K, AntitoneOn (f x) (Set.Ioo 0 τ₁))
    {c : ℝ≥0∞} (hc : c < 1) :
    ∃ τ₀ > 0, τ₀ < τ₁ ∧ ∀ x ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → c < f x τ := by
  classical
  have hpt : ∀ x ∈ K, ∃ τ, 0 < τ ∧ τ < τ₁ ∧ c < f x τ := by
    intro x hx
    have hpos : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ), 0 < τ := by
      change Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)
      exact self_mem_nhdsWithin
    have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < τ₁ :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hτ₁)
    have hgt : ∀ᶠ τ in 𝓝[>] (0 : ℝ), c < f x τ :=
      (htend x hx) (Ioi_mem_nhds hc)
    obtain ⟨τ, hτpos, hτlt, hτc⟩ := (hpos.and (hsmall.and hgt)).exists
    exact ⟨τ, hτpos, hτlt, hτc⟩
  rcases K.eq_empty_or_nonempty with hKempty | hKne
  · refine ⟨τ₁ / 2, half_pos hτ₁, half_lt_self hτ₁, ?_⟩
    intro x hx
    rw [hKempty] at hx
    exact absurd hx (notMem_empty x)
  · let g : K → ℝ := fun x => Classical.choose (hpt x x.2)
    have hgpos : ∀ x : K, 0 < g x :=
      fun x => (Classical.choose_spec (hpt x x.2)).1
    have hglt : ∀ x : K, g x < τ₁ :=
      fun x => (Classical.choose_spec (hpt x x.2)).2.1
    have hgc : ∀ x : K, c < f x (g x) :=
      fun x => (Classical.choose_spec (hpt x x.2)).2.2
    let U : K → Set X := fun x => {y | c < f y (g x)}
    have hU : ∀ x : K, U x ∈ 𝓝 (x : X) := by
      intro x
      exact (lowerSemicontinuousAt_iff.mp
        (hlsc (g x) (hgpos x) (hglt x) x x.2)) c (hgc x)
    obtain ⟨t, hcover⟩ := hK.elim_nhds_subcover' (fun x hx => U ⟨x, hx⟩)
      (fun x hx => hU ⟨x, hx⟩)
    have htne : t.Nonempty := by
      obtain ⟨x, hxK⟩ := hKne
      obtain ⟨y, hyt, -⟩ := Set.mem_iUnion₂.mp (hcover hxK)
      exact ⟨y, hyt⟩
    have hτ₀pos : 0 < t.inf' htne g := by
      rw [Finset.lt_inf'_iff]
      intro y hy
      exact hgpos y
    have hτ₀lt : t.inf' htne g < τ₁ := by
      obtain ⟨y, hy⟩ := htne
      exact (Finset.inf'_le g hy).trans_lt (hglt y)
    refine ⟨t.inf' htne g, hτ₀pos, hτ₀lt, ?_⟩
    intro x hxK τ hτpos hτle
    obtain ⟨y, hyt, hxU⟩ := Set.mem_iUnion₂.mp (hcover hxK)
    have hτle_g : τ ≤ g y :=
      hτle.trans (Finset.inf'_le g hyt)
    have hτlt : τ < τ₁ := hτle.trans_lt hτ₀lt
    exact hxU.trans_le ((hanti x hxK) ⟨hτpos, hτlt⟩ ⟨hgpos y, hglt y⟩ hτle_g)

end DifferentialGeometry.Topology.Compactness
