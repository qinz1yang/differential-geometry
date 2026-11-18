module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem strictAntiOn_exp_neg_intervalIntegral {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Ici a)) (hpos : ∀ x ∈ Ici a, 0 < f x) :
    StrictAntiOn (fun x => Real.exp (-(∫ t in a..x, f t))) (Ici a) ∧
      MapsTo (fun x => Real.exp (-(∫ t in a..x, f t))) (Ici a) (Ioc 0 1) := by
  constructor
  · intro x hx y hy hxy
    have hcont_xy : ContinuousOn f (Icc x y) :=
      hf.mono (fun z hz => le_trans hx hz.1)
    have hint_xy : IntervalIntegrable f volume x y :=
      hcont_xy.intervalIntegrable_of_Icc (le_of_lt hxy)
    have hpos_int : 0 < ∫ t in x..y, f t :=
      intervalIntegral.intervalIntegral_pos_of_pos_on hint_xy
        (fun z hz => hpos z (le_trans hx (le_of_lt hz.1))) hxy
    have hcont_ax : ContinuousOn f (Icc a x) := hf.mono Icc_subset_Ici_self
    have hint_ax : IntervalIntegrable f volume a x :=
      hcont_ax.intervalIntegrable_of_Icc hx
    have hsplit : (∫ t in a..y, f t) = (∫ t in a..x, f t) + ∫ t in x..y, f t :=
      (intervalIntegral.integral_add_adjacent_intervals hint_ax hint_xy).symm
    change Real.exp (-(∫ t in a..y, f t)) < Real.exp (-(∫ t in a..x, f t))
    rw [hsplit]
    refine Real.exp_lt_exp.mpr ?_
    linarith
  · intro x hx
    have hnonneg : 0 ≤ ∫ t in a..x, f t := by
      refine intervalIntegral.integral_nonneg hx ?_
      intro t ht
      exact le_of_lt (hpos t ht.1)
    exact ⟨Real.exp_pos _, by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)⟩

theorem monotoneOn_add_half_integral_of_deriv_add_half_energy_nonneg {a b : ℝ}
    {scalar energy derivative : ℝ → ℝ} (hab : a ≤ b)
    (hs : ContinuousOn scalar (Icc a b)) (he : ContinuousOn energy (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt scalar (derivative t) t)
    (hnonneg : ∀ t ∈ Ioo a b, 0 ≤ derivative t + (1 / 2 : ℝ) * energy t) :
    MonotoneOn (fun t => scalar t + (1 / 2 : ℝ) * ∫ s in a..t, energy s) (Icc a b) := by
  have hi : ContinuousOn (fun t => ∫ s in a..t, energy s) (Icc a b) := by
    have hint : IntervalIntegrable energy volume a b := he.intervalIntegrable_of_Icc hab
    have h := intervalIntegral.continuousOn_primitive_interval' hint
      (a := a) left_mem_uIcc
    simpa only [uIcc_of_le hab] using h
  have htotal (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun q => scalar q + (1 / 2 : ℝ) * ∫ s in a..q, energy s)
        (derivative t + (1 / 2 : ℝ) * energy t) t := by
    have htcc : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    let _ : Fact (t ∈ Icc a b) := ⟨htcc⟩
    have hint : IntervalIntegrable energy volume a t :=
      (he.mono (uIcc_subset_Icc ⟨le_rfl, hab⟩ htcc)).intervalIntegrable
    have hFTC : HasDerivWithinAt (fun q => ∫ s in a..q, energy s)
        (energy t) (Icc a b) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hint
        (he.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (he t htcc)
    exact (hd t ht).add ((hFTC.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).const_mul (1 / 2 : ℝ))
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hs.add (hi.const_mul (1 / 2 : ℝ)))
  · intro t ht
    have ht' : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
    exact (htotal t ht').differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
    change 0 ≤ deriv (fun q => scalar q + (1 / 2 : ℝ) * ∫ s in a..q, energy s) t
    rw [(htotal t ht').deriv]
    exact hnonneg t ht'

end DifferentialGeometry.Analysis

namespace StrictAntiOn

theorem surjOn_Ioc_of_tendsto_atTop {f : ℝ → ℝ} {a : ℝ}
    (_hmono : StrictAntiOn f (Ici a)) (hcont : ContinuousOn f (Ici a))
    (hlim : Tendsto f atTop (𝓝 0)) : SurjOn f (Ici a) (Ioc 0 (f a)) := by
  intro y hy
  have hy0 : 0 < y := hy.1
  have hya : y ≤ f a := hy.2
  have hlt : ∀ᶠ x in atTop, f x < y :=
    hlim.eventually (isOpen_Iio.mem_nhds hy0)
  obtain ⟨B, hB⟩ := eventually_atTop.mp hlt
  let b : ℝ := max a B
  have hab : a ≤ b := le_max_left a B
  have hb : f b < y := hB b (le_max_right a B)
  have hcont' : ContinuousOn f (Icc a b) := hcont.mono Icc_subset_Ici_self
  have hmem : y ∈ Icc (f b) (f a) := ⟨le_of_lt hb, hya⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hcont' hmem
  exact ⟨x, hx.1, hfx⟩

end StrictAntiOn
