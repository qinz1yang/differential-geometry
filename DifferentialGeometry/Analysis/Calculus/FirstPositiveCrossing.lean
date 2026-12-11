module

public import Mathlib.Topology.Order.Monotone
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

section

set_option autoImplicit false

noncomputable section
open Set Filter
open scoped Topology

namespace Real

def firstPositiveLevel (f : ℝ → ℝ) (w : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ f r = w}

private theorem exists_initial_interval_above {f : ℝ → ℝ} {c w : ℝ}
    (h : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 c)) (hw : w < c) :
    ∃ a > 0, ∀ r, 0 < r → r ≤ a → w < f r := by
  obtain ⟨ε, hε, he⟩ := Metric.tendsto_nhdsWithin_nhds.mp h (c - w) (sub_pos.mpr hw)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro r hr hra
  have hd : dist r 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; linarith
  have hh := he hr hd
  rw [Real.dist_eq] at hh
  have := (abs_lt.mp hh).1
  linarith

theorem firstPositiveLevel_spec {f : ℝ → ℝ} {c w : ℝ}
    (hf : ContinuousOn f (Ioi 0))
    (hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hinfty : Tendsto f atTop (𝓝 0)) (hw : 0 < w) (hwc : w < c) :
    0 < firstPositiveLevel f w ∧ f (firstPositiveLevel f w) = w ∧
      ∀ r, 0 < r → r < firstPositiveLevel f w → w < f r := by
  obtain ⟨a, ha, hnear⟩ := exists_initial_interval_above hzero hwc
  obtain ⟨b, hb⟩ := (eventually_atTop.1 (hinfty.eventually (eventually_lt_nhds hw)))
  let B := max a b
  have haB : a ≤ B := le_max_left _ _
  have hB : f B < w := hb B (le_max_right _ _)
  have hc : ContinuousOn f (Icc a B) := hf.mono (fun r hr => ha.trans_le hr.1)
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' haB hc
    ⟨hB.le, (hnear a ha le_rfl).le⟩
  let S : Set ℝ := {r | 0 < r ∧ f r = w}
  have hS : S.Nonempty := ⟨r, ha.trans_le hr.1, hfr⟩
  have hlow : ∀ r ∈ S, a ≤ r := by
    intro r hr
    by_contra! h
    exact (hnear r hr.1 h.le).ne' hr.2
  have hclosed : IsClosed (Icc a B ∩ f ⁻¹' {w}) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact (Icc a B ∩ f ⁻¹' {w}) :=
    isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨s, hs, hleast⟩ := hcompact.exists_isLeast ⟨r, hr, hfr⟩
  have hsS : s ∈ S := ⟨ha.trans_le hs.1.1, hs.2⟩
  have hleastS : IsLeast S s := by
    refine ⟨hsS, ?_⟩
    intro r hr
    by_cases hrB : r ≤ B
    · exact hleast ⟨⟨hlow r hr, hrB⟩, hr.2⟩
    · exact hs.1.2.trans (le_of_not_ge hrB)
  have heq : firstPositiveLevel f w = s := hleastS.csInf_eq
  rw [heq]
  refine ⟨hsS.1, hsS.2, ?_⟩
  intro t ht hts
  by_contra! htw
  by_cases hta : t ≤ a
  · exact (hnear t ht hta).not_ge htw
  · have hat : a ≤ t := le_of_not_ge hta
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc' hat
      (hf.mono (fun x hx => ha.trans_le hx.1)) ⟨htw, (hnear a ha le_rfl).le⟩
    have hsu := hleastS.2 (show u ∈ S from ⟨ha.trans_le hu.1, hfu⟩)
    linarith [hu.2]

theorem firstPositiveLevel_strictAntiOn {f : ℝ → ℝ} {c : ℝ}
    (hf : ContinuousOn f (Ioi 0))
    (hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hinfty : Tendsto f atTop (𝓝 0)) :
    StrictAntiOn (firstPositiveLevel f) (Ioo 0 c) := by
  intro u hu v hv huv
  obtain ⟨hru, heu, hbu⟩ := firstPositiveLevel_spec hf hzero hinfty hu.1 hu.2
  obtain ⟨hrv, hev, hbv⟩ := firstPositiveLevel_spec hf hzero hinfty hv.1 hv.2
  by_contra! h
  rcases h.eq_or_lt with h | h
  · rw [← h, heu] at hev
    exact huv.ne hev
  · have hh := hbv _ hru h
    rw [heu] at hh
    linarith

end Real

end

end

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace Real

def firstPositiveCrossing (V F : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ V r ≤ F r}

theorem firstPositiveCrossing_constant_eq_firstPositiveLevel {f : ℝ → ℝ} {c w : ℝ}
    (hf : ContinuousOn f (Ioi 0))
    (hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hinfty : Tendsto f atTop (𝓝 0)) (hw : 0 < w) (hwc : w < c) :
    firstPositiveCrossing f (Function.const ℝ w) = firstPositiveLevel f w := by
  obtain ⟨hpos, heq, hbefore⟩ := firstPositiveLevel_spec hf hzero hinfty hw hwc
  have hleast : IsLeast {r : ℝ | 0 < r ∧ f r ≤ w} (firstPositiveLevel f w) := by
    refine ⟨⟨hpos, heq.le⟩, ?_⟩
    intro r hr
    by_contra! hrs
    exact (hbefore r hr.1 hrs).not_ge hr.2
  exact hleast.csInf_eq

theorem firstPositiveCrossing_spec {V F : ℝ → ℝ}
    (hmono : MonotoneOn V (Ioi 0))
    (hleft : ∀ r, 0 < r → ContinuousWithinAt V (Iio r) r)
    (hF : ContinuousOn F (Ioi 0))
    (hsmall : ∃ a > 0, ∀ r, 0 < r → r ≤ a → F r < V r)
    (hex : ∃ r > 0, V r ≤ F r) :
    0 < firstPositiveCrossing V F ∧
      V (firstPositiveCrossing V F) = F (firstPositiveCrossing V F) ∧
      ∀ r, 0 < r → r < firstPositiveCrossing V F → F r < V r := by
  let S : Set ℝ := {r | 0 < r ∧ V r ≤ F r}
  have hS : S.Nonempty := hex
  obtain ⟨a, ha, hnear⟩ := hsmall
  have hlow : a ∈ lowerBounds S := by
    intro r hr
    by_contra! hra
    exact (hnear r hr.1 hra.le).not_ge hr.2
  have hB : BddBelow S := ⟨a, hlow⟩
  have hpos : 0 < sInf S := ha.trans_le (le_csInf hS hlow)
  have hbefore : ∀ r, 0 < r → r < sInf S → F r < V r := by
    intro r hr hrs
    by_contra! hbad
    exact (not_le_of_gt hrs) (csInf_le hB ⟨hr, hbad⟩)
  have hFc : ContinuousAt F (sInf S) := hF.continuousAt (Ioi_mem_nhds hpos)
  have hle : F (sInf S) ≤ V (sInf S) := by
    apply le_of_tendsto_of_tendsto hFc.continuousWithinAt (hleft (sInf S) hpos)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpos)] with r hrs hr
    exact (hbefore r hr hrs).le
  have hge : V (sInf S) ≤ F (sInf S) := by
    have : NeBot (𝓝[S] (sInf S)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (csInf_mem_closure hS hB)
    have hFcS : ContinuousWithinAt F S (sInf S) := hFc.continuousWithinAt
    apply ge_of_tendsto hFcS
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hmono hpos hr.1 (csInf_le hB hr)).trans hr.2
  exact ⟨hpos, hge.antisymm hle, hbefore⟩

theorem firstPositiveCrossing_cube_spec_of_bounded {V : ℝ → ℝ} {w : ℝ}
    (hmono : MonotoneOn V (Ioi 0))
    (hleft : ∀ r, 0 < r → ContinuousWithinAt V (Iio r) r)
    (hw : 0 < w)
    (hsmall : ∃ a > 0, ∀ r, 0 < r → r ≤ a → w * r ^ 3 < V r)
    (hbounded : ∃ C, ∀ r, 0 < r → V r ≤ C) :
    0 < firstPositiveCrossing V (fun r => w * r ^ 3) ∧
      V (firstPositiveCrossing V (fun r => w * r ^ 3)) =
        w * firstPositiveCrossing V (fun r => w * r ^ 3) ^ 3 ∧
      ∀ r, 0 < r → r < firstPositiveCrossing V (fun s => w * s ^ 3) →
        w * r ^ 3 < V r := by
  apply firstPositiveCrossing_spec hmono hleft (by fun_prop) hsmall
  obtain ⟨C, hC⟩ := hbounded
  let R := max 1 (C / w + 1)
  have hR1 : 1 ≤ R := le_max_left 1 (C / w + 1)
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hCR : C / w < R := by
    have h := le_max_right 1 (C / w + 1)
    dsimp only [R]
    linarith
  have hCw : C < w * R := by
    simpa only [mul_comm] using (div_lt_iff₀ hw).mp hCR
  refine ⟨R, hR, (hC R hR).trans (hCw.le.trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hR1 (by norm_num)) hw.le

theorem firstPositiveCrossing_cube_eq_firstPositiveLevel {V : ℝ → ℝ} {w : ℝ}
    (hmono : MonotoneOn V (Ioi 0))
    (hleft : ∀ r, 0 < r → ContinuousWithinAt V (Iio r) r)
    (hsmall : ∃ a > 0, ∀ r, 0 < r → r ≤ a → w * r ^ 3 < V r)
    (hex : ∃ r > 0, V r ≤ w * r ^ 3) :
    firstPositiveCrossing V (fun r => w * r ^ 3) =
      firstPositiveLevel (fun r => V r / r ^ 3) w := by
  obtain ⟨hpos, heq, hbefore⟩ :=
    firstPositiveCrossing_spec hmono hleft (by fun_prop) hsmall hex
  let R := firstPositiveCrossing V (fun r => w * r ^ 3)
  have hleast : IsLeast {r : ℝ | 0 < r ∧ V r / r ^ 3 = w} R := by
    refine ⟨⟨hpos, (div_eq_iff (pow_ne_zero 3 hpos.ne')).mpr heq⟩, ?_⟩
    intro r hr
    by_contra! hlt
    have hroot : V r = w * r ^ 3 :=
      (div_eq_iff (pow_ne_zero 3 hr.1.ne')).mp hr.2
    exact (hbefore r hr.1 hlt).ne' hroot
  exact hleast.csInf_eq.symm

end Real

namespace DifferentialGeometry.Analysis

theorem firstPositiveCrossing_congr_of_eqOn_Ioc_of_le {V₁ V₂ F : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hagree : ∀ r, 0 < r → r ≤ r₀ → V₁ r = V₂ r) (hwit : V₁ r₀ ≤ F r₀) :
    Real.firstPositiveCrossing V₁ F = Real.firstPositiveCrossing V₂ F := by
  have key : ∀ V : ℝ → ℝ, (∀ r, 0 < r → r ≤ r₀ → V r = V₁ r) →
      Real.firstPositiveCrossing V F =
        sInf ({r : ℝ | 0 < r ∧ V₁ r ≤ F r} ∩ Iic r₀) := by
    intro V hV
    have hS : {r : ℝ | 0 < r ∧ V r ≤ F r} ∩ Iic r₀ = {r : ℝ | 0 < r ∧ V₁ r ≤ F r} ∩ Iic r₀ := by
      ext r
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Iic]
      constructor
      · rintro ⟨⟨hr, hv⟩, hle⟩
        exact ⟨⟨hr, (hV r hr hle) ▸ hv⟩, hle⟩
      · rintro ⟨⟨hr, hv⟩, hle⟩
        exact ⟨⟨hr, (hV r hr hle).symm ▸ hv⟩, hle⟩
    have hmem : r₀ ∈ {r : ℝ | 0 < r ∧ V r ≤ F r} ∩ Iic r₀ :=
      ⟨⟨hr₀, (hV r₀ hr₀ le_rfl).symm ▸ hwit⟩, mem_Iic.mpr le_rfl⟩
    have hbdd : BddBelow {r : ℝ | 0 < r ∧ V r ≤ F r} := ⟨0, fun r hr => hr.1.le⟩
    rw [← hS]
    unfold Real.firstPositiveCrossing
    refine le_antisymm (csInf_le_csInf hbdd ⟨r₀, hmem⟩ inter_subset_left) ?_
    refine le_csInf ⟨r₀, hmem.1⟩ fun x hx => ?_
    rcases le_or_gt x r₀ with hxr | hxr
    · exact csInf_le ⟨0, fun r hr => hr.1.1.le⟩ ⟨hx, hxr⟩
    · exact (csInf_le ⟨0, fun r hr => by exact hr.1.1.le⟩ hmem).trans hxr.le
  rw [key V₁ (fun _ _ _ => rfl), key V₂ (fun r hr hle => (hagree r hr hle).symm)]

end DifferentialGeometry.Analysis
