module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Analysis.Calculus.Derivative.Right

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.ODE

theorem exists_first_zero_of_nonneg_on_interval
    {energy : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn energy (Icc a b))
    (hnonneg : ∀ t ∈ Icc a b, 0 ≤ energy t)
    (hpositive : 0 < energy a) (hzero : energy b = 0) :
    ∃ c ∈ Ioc a b, energy c = 0 ∧ ∀ t ∈ Ico a c, 0 < energy t := by
  let Z := {t ∈ Icc a b | energy t = 0}
  have hZ : IsCompact Z := by
    have hc := hcont.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
    convert hc using 1
    ext t
    simp only [Z, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
    exact and_congr_right fun ht => ⟨fun h => h.le, fun h => le_antisymm h (hnonneg t ht)⟩
  have hZn : Z.Nonempty := ⟨b, ⟨hab.le, le_rfl⟩, hzero⟩
  obtain ⟨c, hc, hmin⟩ := hZ.exists_isMinOn hZn continuousOn_id
  have hac : a < c := by
    have hh : a ≤ c := hc.1.1
    rcases hh.eq_or_lt with h | h
    · have hz : energy a = 0 := h ▸ hc.2
      linarith
    · exact h
  refine ⟨c, ⟨hac, hc.1.2⟩, hc.2, ?_⟩
  intro t ht
  have hti : t ∈ Icc a b := ⟨ht.1, ht.2.le.trans hc.1.2⟩
  have hnn := hnonneg t hti
  by_contra hnot
  have hz : energy t = 0 := le_antisymm (not_lt.mp hnot) hnn
  have hct : c ≤ t := hmin ⟨hti, hz⟩
  exact (not_le.mpr ht.2) hct

private theorem le_exp_mul_of_deriv_le_mul
    {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Ioo a b, f' t ≤ C * f t) :
    f b ≤ Real.exp (C * (b - a)) * f a := by
  have h := DifferentialGeometry.exp_neg_intervalIntegral_mul_le_of_deriv_add_mul_nonneg hab
    hf.neg (a := fun _ => -C) continuousOn_const
    (fun t ht => (hd t ht).neg) (fun t ht => by have hh := hbound t ht; dsimp; linarith)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_neg, neg_neg] at h
  simpa only [Pi.neg_apply, mul_neg, neg_mul, neg_le_neg_iff, mul_comm] using h

private theorem terminal_positive_of_energy_bounds
    {energy N energy' N' : ℝ → ℝ} {a b K B C : ℝ}
    (hab : a < b) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (henergy : ContinuousOn energy (Icc a b))
    (hN : ContinuousOn N (Ioo a b))
    (hpositive : ∀ t ∈ Ico a b, 0 < energy t)
    (hNnonneg : ∀ t ∈ Ioo a b, 0 ≤ N t)
    (hE : ∀ t ∈ Ioo a b, HasDerivAt energy (energy' t) t)
    (hNd : ∀ t ∈ Ioo a b, HasDerivAt N (N' t) t)
    (hNbound : ∀ t ∈ Ioo a b, N' t ≤ K * N t + B)
    (hEbound : ∀ t ∈ Ioo a b, -(2 * N t + C) * energy t ≤ energy' t) :
    0 < energy b := by
  let c : ℝ := (a + b) / 2
  have hac : a < c := by dsimp only [c]; linarith
  have hcb : c < b := by dsimp only [c]; linarith
  have hcIoo : c ∈ Ioo a b := ⟨hac, hcb⟩
  have hcIco : c ∈ Ico a b := ⟨hac.le, hcb⟩
  have hEc : 0 < energy c := hpositive c hcIco
  let bound : ℝ := (N c + 1) * Real.exp ((K + B) * (b - c))
  have hNc1 : 0 ≤ N c + 1 := by linarith [hNnonneg c hcIoo]
  have hN_bound (t : ℝ) (ht : t ∈ Ioo c b) : N t ≤ bound := by
    have hncont : ContinuousOn (fun s => N s + 1) (Icc c t) :=
      (hN.mono (fun s hs => ⟨hac.trans_le hs.1, hs.2.trans_lt ht.2⟩)).add continuousOn_const
    have hfreq' := le_exp_mul_of_deriv_le_mul (f := fun s => N s + 1) (f' := fun s => N' s)
      ht.1 hncont
      (fun s hs => (hNd s ⟨hac.trans hs.1, hs.2.trans ht.2⟩).add_const 1)
      (C := K + B) (fun s hs => by
        have hn := hNbound s ⟨hac.trans hs.1, hs.2.trans ht.2⟩
        have hnn := hNnonneg s ⟨hac.trans hs.1, hs.2.trans ht.2⟩
        nlinarith)
    have hExp : Real.exp ((K + B) * (t - c)) ≤ Real.exp ((K + B) * (b - c)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le c)
        (add_nonneg hK hB))
    have hh := mul_le_mul_of_nonneg_right hExp hNc1
    dsimp only [bound]
    nlinarith
  have hlower (t : ℝ) (ht : t ∈ Ioo c b) :
      Real.exp (-(2 * bound + C) * (t - c)) * energy c ≤ energy t := by
    have hh := DifferentialGeometry.exp_neg_intervalIntegral_mul_le_of_deriv_add_mul_nonneg ht.1
      (henergy.mono (fun s hs => ⟨(hac.trans_le hs.1).le, hs.2.trans ht.2.le⟩))
      (a := fun _ => 2 * bound + C) continuousOn_const
      (fun s hs => hE s ⟨hac.trans hs.1, hs.2.trans ht.2⟩)
      (fun s hs => by
        have hne := hEbound s ⟨hac.trans hs.1, hs.2.trans ht.2⟩
        have hf := hN_bound s ⟨hs.1, hs.2.trans ht.2⟩
        have he := (hpositive s ⟨(hac.trans hs.1).le, hs.2.trans ht.2⟩).le
        nlinarith)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, neg_mul, mul_neg, mul_comm] using hh
  have hlim : Real.exp (-(2 * bound + C) * (b - c)) * energy c ≤ energy b := by
    apply le_of_tendsto_of_tendsto
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
        continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((henergy b ⟨hab.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hab))
    filter_upwards [Ioo_mem_nhdsLT hcb] with t ht
    exact hlower t ht
  exact (mul_pos (Real.exp_pos _) hEc).trans_le hlim

theorem eq_zero_of_terminal_zero_of_energy_bounds
    {energy N energy' N' : ℝ → ℝ} {a b K B C : ℝ}
    (hab : a < b) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (henergy : ContinuousOn energy (Icc a b))
    (hN : ContinuousOn N (Ioo a b))
    (hnonneg : ∀ t ∈ Icc a b, 0 ≤ energy t)
    (hNnonneg : ∀ t ∈ Ioo a b, 0 ≤ N t)
    (hE : ∀ t ∈ Ioo a b, HasDerivAt energy (energy' t) t)
    (hNd : ∀ t ∈ Ioo a b, HasDerivAt N (N' t) t)
    (hNbound : ∀ t ∈ Ioo a b, N' t ≤ K * N t + B)
    (hEbound : ∀ t ∈ Ioo a b, -(2 * N t + C) * energy t ≤ energy' t)
    (hterminal : energy b = 0) :
    ∀ t ∈ Icc a b, energy t = 0 := by
  have hzero (t : ℝ) (ht : t ∈ Ioo a b) : energy t = 0 := by
    by_contra hne
    have hp : 0 < energy t := lt_of_le_of_ne (hnonneg t (Ioo_subset_Icc_self ht)) (Ne.symm hne)
    obtain ⟨c, hc, hcz, hpos⟩ := exists_first_zero_of_nonneg_on_interval ht.2
      (henergy.mono (Icc_subset_Icc_left ht.1.le))
      (fun s hs => hnonneg s ⟨ht.1.le.trans hs.1, hs.2⟩) hp hterminal
    have hsub : Icc t c ⊆ Icc a b := fun s hs => ⟨ht.1.le.trans hs.1, hs.2.trans hc.2⟩
    have hsubopen : Ioo t c ⊆ Ioo a b := fun s hs => ⟨ht.1.trans hs.1, hs.2.trans_le hc.2⟩
    have hNcont : ContinuousOn N (Ioo t c) := hN.mono hsubopen
    have hNnonneg' : ∀ s ∈ Ioo t c, 0 ≤ N s := fun s hs => hNnonneg s (hsubopen hs)
    have hE' : ∀ s ∈ Ioo t c, HasDerivAt energy (energy' s) s := fun s hs => hE s (hsubopen hs)
    have hNd' : ∀ s ∈ Ioo t c, HasDerivAt N (N' s) s := fun s hs => hNd s (hsubopen hs)
    have hNbound' : ∀ s ∈ Ioo t c, N' s ≤ K * N s + B := fun s hs => hNbound s (hsubopen hs)
    have hEbound' : ∀ s ∈ Ioo t c, -(2 * N s + C) * energy s ≤ energy' s :=
      fun s hs => hEbound s (hsubopen hs)
    have hposc := terminal_positive_of_energy_bounds hc.1 hK hB
      (henergy.mono hsub) hNcont hpos hNnonneg' hE' hNd' hNbound' hEbound'
    exact (ne_of_gt hposc) hcz
  have hEq : EqOn energy (fun _ => 0) (Ioo a b) := fun s hs => hzero s hs
  exact hEq.of_subset_closure henergy continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne])

end DifferentialGeometry.Analysis.ODE

end
