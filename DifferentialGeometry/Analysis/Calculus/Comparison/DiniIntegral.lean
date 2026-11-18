module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section
open Set MeasureTheory Filter intervalIntegral
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem sub_le_integral_of_upperDini_le {f D phi : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hD : ∀ x ∈ Ico a b, ∀ r : ℝ, D x < r → ∀ᶠ z in 𝓝[>] x, slope f x z < r)
    (hphi : IntegrableOn phi (Icc a b)) (hDphi : ∀ x ∈ Ico a b, D x ≤ phi x) :
    f b - f a ≤ ∫ y in a..b, phi y := by
  refine le_of_forall_pos_le_add fun ε εpos => ?_
  rcases exists_lt_lowerSemicontinuous_integral_lt phi hphi εpos with
    ⟨G', f_lt_G', G'cont, G'int, G'lt_top, hG'⟩
  set s := {t | f t - f a ≤ ∫ u in a..t, (G' u).toReal} ∩ Icc a b
  have s_closed : IsClosed s := by
    have : ContinuousOn (fun t => (f t - f a, ∫ u in a..t, (G' u).toReal)) (Icc a b) := by
      rw [← uIcc_of_le hab] at G'int hf ⊢
      exact (hf.sub continuousOn_const).prodMk (continuousOn_primitive_interval G'int)
    simp only [s, inter_comm]
    exact this.preimage_isClosed_of_isClosed isClosed_Icc OrderClosedTopology.isClosed_le'
  have main : Icc a b ⊆ {t | f t - f a ≤ ∫ u in a..t, (G' u).toReal} := by
    refine s_closed.Icc_subset_of_forall_exists_gt
      (by simp only [integral_same, mem_ofPred_eq, sub_self, le_rfl]) fun t ht v t_lt_v => ?_
    obtain ⟨y, D_lt_y, y_lt_G'⟩ : ∃ y : ℝ, (D t : EReal) < y ∧ (y : EReal) < G' t :=
      EReal.lt_iff_exists_real_btwn.1 ((EReal.coe_le_coe_iff.2 (hDphi t ht.2)).trans_lt (f_lt_G' t))
    have I1 : ∀ᶠ u in 𝓝[>] t, (u - t) * y ≤ ∫ w in t..u, (G' w).toReal := by
      have B : ∀ᶠ u in 𝓝 t, (y : EReal) < G' u := G'cont.lowerSemicontinuousAt _ _ y_lt_G'
      rcases mem_nhds_iff_exists_Ioo_subset.1 B with ⟨m, M, ⟨hm, hM⟩, H⟩
      have : Ioo t (min M b) ∈ 𝓝[>] t := Ioo_mem_nhdsGT (lt_min hM ht.right.right)
      filter_upwards [this] with u hu
      have I : Icc t u ⊆ Icc a b := Icc_subset_Icc ht.2.1 (hu.2.le.trans (min_le_right _ _))
      calc
        (u - t) * y = ∫ _ in Icc t u, y := by
          simp only [MeasureTheory.integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            univ_inter, hu.left.le, Real.volume_real_Icc_of_le, smul_eq_mul]
        _ ≤ ∫ w in t..u, (G' w).toReal := by
          rw [intervalIntegral.integral_of_le hu.1.le, ← integral_Icc_eq_integral_Ioc]
          apply setIntegral_mono_ae_restrict
          · simp
          · exact IntegrableOn.mono_set G'int I
          · have C1 : ∀ᵐ x : ℝ ∂volume.restrict (Icc t u), G' x < ⊤ :=
              ae_mono (Measure.restrict_mono I le_rfl) G'lt_top
            have C2 : ∀ᵐ x : ℝ ∂volume.restrict (Icc t u), x ∈ Icc t u :=
              ae_restrict_mem measurableSet_Icc
            filter_upwards [C1, C2] with x G'x hx
            apply EReal.coe_le_coe_iff.1
            have : x ∈ Ioo m M := by
              simp only [hm.trans_le hx.left,
                (hx.right.trans_lt hu.right).trans_le (min_le_left M b), mem_Ioo, and_self_iff]
            refine (H this).out.le.trans_eq ?_
            exact (EReal.coe_toReal G'x.ne (f_lt_G' x).ne_bot).symm
    have I2 : ∀ᶠ u in 𝓝[>] t, f u - f t ≤ (u - t) * y := by
      have D_lt_y : D t < y := EReal.coe_lt_coe_iff.1 D_lt_y
      filter_upwards [hD t ⟨ht.2.1, ht.2.2⟩ y D_lt_y,
        self_mem_nhdsWithin] with u hu t_lt_u
      have := mul_le_mul_of_nonneg_left hu.le (sub_pos.2 t_lt_u.out).le
      rwa [← smul_eq_mul, sub_smul_slope] at this
    have I3 : ∀ᶠ u in 𝓝[>] t, f u - f t ≤ ∫ w in t..u, (G' w).toReal := by
      filter_upwards [I1, I2] with u hu1 hu2 using hu2.trans hu1
    have I4 : ∀ᶠ u in 𝓝[>] t, u ∈ Ioc t (min v b) := Ioc_mem_nhdsGT <| lt_min t_lt_v ht.2.2
    rcases (I3.and I4).exists with ⟨x, hx, h'x⟩
    refine ⟨x, ?_, Ioc_subset_Ioc le_rfl (min_le_left _ _) h'x⟩
    calc
      f x - f a = f t - f a + (f x - f t) := by abel
      _ ≤ (∫ w in a..t, (G' w).toReal) + ∫ w in t..x, (G' w).toReal := add_le_add ht.1 hx
      _ = ∫ w in a..x, (G' w).toReal := by
        apply integral_add_adjacent_intervals
        · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2.1]
          exact IntegrableOn.mono_set G'int
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2.2.le))
        · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h'x.1.le]
          apply IntegrableOn.mono_set G'int
          exact Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.2.1 (h'x.2.trans (min_le_right _ _)))
  calc
    f b - f a ≤ ∫ y in a..b, (G' y).toReal := main (right_mem_Icc.2 hab)
    _ ≤ (∫ y in a..b, phi y) + ε := by
      convert! hG'.le <;>
        · rw [intervalIntegral.integral_of_le hab]
          simp only [integral_Icc_eq_integral_Ioc', Real.volume_singleton]

theorem exists_endpoint_integral_data_not_dini_bound :
    ∃ D : ℝ → ℝ, ContinuousOn D (Icc (0 : ℝ) 1) ∧ D 0 = 0 ∧ D 1 = 1 ∧
      D 1 - D 0 ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) ∧
      ¬ (∀ t ∈ Ioo (0 : ℝ) 1, ∀ eps : ℝ, 0 < eps →
        ∀ᶠ s in 𝓝[>] t, slope D t s ≤ (1 : ℝ) + eps) := by
  let D : ℝ → ℝ := fun t => max 0 (2 * (t - 1 / 2))
  have hD0 : D 0 = 0 := by
    dsimp only [D]
    norm_num
  have hD1 : D 1 = 1 := by
    dsimp only [D]
    norm_num
  have hcont : ContinuousOn D (Icc (0 : ℝ) 1) := by
    dsimp only [D]
    exact (continuous_const.max
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  refine ⟨D, hcont, hD0, hD1, ?_, ?_⟩
  · rw [hD1, hD0, sub_zero]
    simp
  · intro h
    have h1 := h (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) (by norm_num)
    have h2 : ∀ᶠ s in 𝓝[>] ((1 : ℝ) / 2), s ∈ Ioo ((1 : ℝ) / 2) (3 / 4) :=
      Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨s, hsl, hs⟩ := (h1.and h2).exists
    have hslt : (1 : ℝ) / 2 < s := hs.1
    have hDs : D s = 2 * (s - 1 / 2) := by
      dsimp only [D]
      rw [max_eq_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hslt.le))]
    have hDt : D (1 / 2) = 0 := by
      dsimp only [D]
      norm_num
    have hslope : slope D (1 / 2) s = 2 := by
      rw [slope_def_field, hDs, hDt, sub_zero]
      have hne : s - 1 / 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hslt)
      rw [div_eq_iff hne]
    rw [hslope] at hsl
    exact absurd hsl (by norm_num)

end DifferentialGeometry.Analysis
