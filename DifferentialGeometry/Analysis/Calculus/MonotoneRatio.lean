module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.LeftRightNhds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem le_mul_of_antitoneOn_div_of_eventually_le
    {f g : ℝ → ℝ} {N b : ℝ}
    (hg : ∀ t ∈ Ioo (0 : ℝ) b, 0 < g t)
    (hanti : AntitoneOn (fun t => f t / g t) (Ioo (0 : ℝ) b))
    (hcap : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t / g t ≤ N) :
    ∀ t ∈ Ioo (0 : ℝ) b, f t ≤ N * g t := by
  intro t ht
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      f s / g s ≤ N ∧ s ∈ Ioo (0 : ℝ) t := by
    filter_upwards [hcap, Ioo_mem_nhdsGT ht.1] with s hsN hsIoo
    exact ⟨hsN, hsIoo⟩
  obtain ⟨s, hsN, hs⟩ := hev.exists
  have hsb : s ∈ Ioo (0 : ℝ) b := ⟨hs.1, hs.2.trans ht.2⟩
  have hRt : f t / g t ≤ N :=
    le_trans (hanti hsb ht hs.2.le) hsN
  have hgt : 0 < g t := hg t ht
  rwa [div_le_iff₀ hgt] at hRt

theorem le_of_antitoneOn_div_of_tendsto_one
    {j f : ℝ → ℝ} {b : ℝ}
    (hf : ∀ t ∈ Ioo (0 : ℝ) b, 0 < f t)
    (hanti : AntitoneOn (fun t => j t / f t) (Ioo (0 : ℝ) b))
    (hlim : Tendsto (fun t => j t / f t) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    ∀ t ∈ Ioo (0 : ℝ) b, j t ≤ f t := by
  intro t ht
  have hpos : 0 < f t := hf t ht
  have hRatioLE : j t / f t ≤ 1 := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), j t / f t ≤ j s / f s := by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have hsb : s ∈ Ioo (0 : ℝ) b := ⟨hs.1, hs.2.trans ht.2⟩
      exact hanti hsb ht hs.2.le
    exact ge_of_tendsto hlim hev
  rwa [div_le_one hpos] at hRatioLE

end DifferentialGeometry.Analysis

end
