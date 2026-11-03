module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem intervalIntegral_tendsto_atTop_inv_of_contDiffOn {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) {c H : ℝ} (hcH : c < H)
    (hpos : ∀ s < H, 0 < g s) (hH : g H = 0) :
    Tendsto (fun u => ∫ s in c..u, (g s)⁻¹) (𝓝[<] H) atTop := by
  set s₀ := (c + H) / 2 with hs₀
  have hcs₀ : c < s₀ := by rw [hs₀]; linarith
  have hs₀H : s₀ < H := by rw [hs₀]; linarith
  obtain ⟨K, hK⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc s₀ H)
    (isCompact_Icc (a := s₀) (b := H))
  set K' : ℝ := (K : ℝ) + 1 with hK'
  have hK'pos : 0 < K' := by rw [hK']; positivity
  have hgle : ∀ s ∈ Icc s₀ H, g s ≤ K' * (H - s) := by
    intro s hs
    have h1 := hK.dist_le_mul s hs H ⟨hs₀H.le, le_rfl⟩
    rw [Real.dist_eq, Real.dist_eq, hH, sub_zero, abs_sub_comm s H,
      abs_of_nonneg (show (0 : ℝ) ≤ H - s by linarith [hs.2])] at h1
    have h2 : (K : ℝ) * (H - s) ≤ K' * (H - s) := by
      rw [hK']; nlinarith [hs.2]
    exact (le_abs_self _).trans (h1.trans h2)
  have hgc : ContinuousOn (fun s => (g s)⁻¹) (Iio H) :=
    (hg.continuous.continuousOn.mono (subset_univ _)).inv₀
      (fun s hs => (hpos s hs).ne')
  have hint : ∀ a b : ℝ, a < H → b < H →
      IntervalIntegrable (fun s => (g s)⁻¹) volume a b := by
    intro a b ha hb
    refine (hgc.mono ?_).intervalIntegrable
    intro s hs
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at hs
      exact lt_of_le_of_lt hs.2 hb
    · rw [uIcc_of_ge hab] at hs
      exact lt_of_le_of_lt hs.2 ha
  have hcontLower : ContinuousOn (fun s : ℝ => (1 : ℝ) / (K' * (H - s))) (Iio H) := by
    refine continuousOn_const.div (continuousOn_const.mul ?_) ?_
    · exact continuousOn_const.sub continuousOn_id
    · intro s hs
      exact (mul_pos hK'pos (sub_pos.mpr hs)).ne'
  have hIntLower : ∀ u, u < H →
      (∫ s in s₀..u, (1 : ℝ) / (K' * (H - s))) =
        (K')⁻¹ * (Real.log (H - s₀) - Real.log (H - u)) := by
    intro u huH
    have hEq : (fun s : ℝ => (1 : ℝ) / (K' * (H - s))) =
        fun s => (K')⁻¹ * (H - s)⁻¹ := by
      funext s
      rw [one_div, mul_inv]
    rw [hEq, intervalIntegral.integral_const_mul]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left (a := s₀) (b := u)
      (fun x : ℝ => x⁻¹) H
    rw [hsub, integral_inv_of_pos (by linarith : 0 < H - u)
      (by linarith : 0 < H - s₀)]
    rw [Real.log_div (by linarith : H - s₀ ≠ 0) (by linarith : H - u ≠ 0)]
  have hbound : ∀ᶠ u in 𝓝[<] H,
      (K')⁻¹ * (Real.log (H - s₀) - Real.log (H - u)) ≤
        ∫ s in c..u, (g s)⁻¹ := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs₀H), self_mem_nhdsWithin]
      with u hs₀u huH
    change s₀ < u at hs₀u
    change u < H at huH
    have hmono : (∫ s in s₀..u, (1 : ℝ) / (K' * (H - s))) ≤
        ∫ s in s₀..u, (g s)⁻¹ := by
      refine intervalIntegral.integral_mono_on hs₀u.le ?_ (hint s₀ u hs₀H huH) ?_
      · refine (hcontLower.mono ?_).intervalIntegrable
        intro s hs
        rw [uIcc_of_le hs₀u.le] at hs
        exact lt_of_le_of_lt hs.2 huH
      · intro s hs
        have hsH : s < H := lt_of_le_of_lt hs.2 huH
        have hgs : 0 < g s := hpos s hsH
        have hle := hgle s ⟨hs.1, hsH.le⟩
        simpa only [one_div] using div_le_div_of_nonneg_left zero_le_one hgs hle
    have hsplit : (∫ s in c..u, (g s)⁻¹) =
        (∫ s in c..s₀, (g s)⁻¹) + ∫ s in s₀..u, (g s)⁻¹ :=
      (intervalIntegral.integral_add_adjacent_intervals (hint c s₀ hcH hs₀H)
        (hint s₀ u hs₀H huH)).symm
    have hq : 0 ≤ ∫ s in c..s₀, (g s)⁻¹ :=
      intervalIntegral.integral_nonneg hcs₀.le
        (fun s hs => inv_nonneg.mpr (hpos s (lt_of_le_of_lt hs.2 hs₀H)).le)
    calc
      (K')⁻¹ * (Real.log (H - s₀) - Real.log (H - u))
          = ∫ s in s₀..u, (1 : ℝ) / (K' * (H - s)) := (hIntLower u huH).symm
      _ ≤ ∫ s in s₀..u, (g s)⁻¹ := hmono
      _ ≤ ∫ s in c..u, (g s)⁻¹ := by
        rw [hsplit]
        linarith
  have hlog : Tendsto (fun u => Real.log (H - u)) (𝓝[<] H) atBot := by
    have hsub : Tendsto (fun u : ℝ => H - u) (𝓝[<] H) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h0 : Tendsto (fun u : ℝ => H - u) (𝓝[<] H) (𝓝 (H - H)) :=
          (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with u hu
        change u < H at hu
        exact sub_pos.mpr hu
    exact Real.tendsto_log_nhdsGT_zero.comp hsub
  have hmain : Tendsto
      (fun u => (K')⁻¹ * (Real.log (H - s₀) - Real.log (H - u)))
      (𝓝[<] H) atTop := by
    have hshift : Tendsto (fun u => Real.log (H - s₀) - Real.log (H - u))
        (𝓝[<] H) atTop := by
      rw [tendsto_atTop]
      intro b
      filter_upwards [hlog.eventually_le_atBot (Real.log (H - s₀) - b)] with u hu
      linarith
    exact hshift.const_mul_atTop (inv_pos.mpr hK'pos)
  exact tendsto_atTop_mono' _ hbound hmain

end DifferentialGeometry.Analysis

end
