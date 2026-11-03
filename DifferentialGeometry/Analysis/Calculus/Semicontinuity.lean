module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.Semicontinuity.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem upperSemicontinuousWithinAt_mul_of_right_le {m g : ℝ → ℝ} {k : ℝ}
    (hg : ContinuousAt g k) (hgk : 0 < g k)
    (hm : ∀ η > 0, ∀ᶠ v in 𝓝[>] k, m v < m k + η) :
    UpperSemicontinuousWithinAt (fun v => g v * m v) (Set.Ici k) k := by
  rw [upperSemicontinuousWithinAt_iff]
  intro y hy
  let η : ℝ := (y - g k * m k) / (2 * g k)
  have hη : 0 < η := div_pos (sub_pos.mpr hy) (mul_pos two_pos hgk)
  have hval : g k * (m k + η) < y := by
    dsimp only [η]
    field_simp [hgk.ne']
    ring_nf
    linarith
  have hnear : ∀ᶠ v in 𝓝 k, g v * (m k + η) < y :=
    (hg.mul continuousAt_const).eventually (Iio_mem_nhds hval)
  have hpos : ∀ᶠ v in 𝓝[>] k, 0 < g v :=
    (hg.eventually (Ioi_mem_nhds hgk)).filter_mono nhdsWithin_le_nhds
  have hm' : ∀ᶠ v in 𝓝[>] k, m v < m k + η := hm η hη
  have hright : ∀ᶠ v in 𝓝[>] k, g v * m v < y := by
    filter_upwards [hpos, hm', hnear.filter_mono nhdsWithin_le_nhds]
      with v hgv hmv hnv
    exact (mul_lt_mul_of_pos_left hmv hgv).trans hnv
  have hpt : (fun v : ℝ => g v * m v) k < y := by simpa using hy
  have hIci : Set.Ici k = ({k} : Set ℝ) ∪ Set.Ioi k := by
    ext v
    constructor
    · intro hv
      change k ≤ v at hv
      rcases hv.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (rfl | hv)
      · change v ≤ v
        exact le_rfl
      · change k < v at hv
        exact hv.le
  rw [hIci, nhdsWithin_union, eventually_sup]
  exact ⟨by simpa only [nhdsWithin_singleton, eventually_pure] using hpt, hright⟩

end DifferentialGeometry.Analysis
