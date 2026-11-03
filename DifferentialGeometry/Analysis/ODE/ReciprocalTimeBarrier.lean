module

public import DifferentialGeometry.Analysis.ODE.AreaUpperBarrier
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

namespace ODE

theorem reciprocalTimeBarrier_le_of_deriv_ge {n c T : ℝ} (hn : 0 < n) (hc : 0 < c)
    {y : ℝ → ℝ}
    (hy : ∀ t ∈ Ico 0 T, ∃ d : ℝ, HasDerivAt y d t ∧ (2 / n) * (y t) ^ 2 ≤ d)
    (h0 : -n / (2 * c) ≤ y 0) :
    ∀ t ∈ Ico 0 T, -n / (2 * (t + c)) ≤ y t := by
  let b : ℝ → ℝ := fun t => -n / (2 * (t + c))
  have hb_cont : ContinuousOn b (Icc 0 T) := by
    apply ContinuousOn.div continuousOn_const
    · fun_prop
    · intro t ht
      have hpos : 0 < 2 * (t + c) := by linarith [ht.1, hc]
      exact hpos.ne'
  intro t0 ht0
  by_contra hcon
  have hfail : y t0 < b t0 := lt_of_not_ge hcon
  have hy_cont : ContinuousOn y (Icc 0 t0) := by
    intro t ht
    obtain ⟨d, hd, -⟩ := hy t ⟨ht.1, ht.2.trans_lt ht0.2⟩
    exact hd.continuousAt.continuousWithinAt
  let E : Set ℝ := {t | t ∈ Icc 0 t0 ∧ y t < b t}
  have hEne : E.Nonempty := ⟨t0, ⟨⟨ht0.1, le_rfl⟩, hfail⟩⟩
  have hEbdd : BddBelow E := ⟨0, fun t ht => ht.1.1⟩
  let t1 : ℝ := sInf E
  have ht1_ge : 0 ≤ t1 := le_csInf hEne (fun t ht => ht.1.1)
  have ht1_le : t1 ≤ t0 := csInf_le hEbdd ⟨⟨ht0.1, le_rfl⟩, hfail⟩
  have ht1_memIco : t1 ∈ Ico 0 T := ⟨ht1_ge, ht1_le.trans_lt ht0.2⟩
  have hclosure_sub : closure E ⊆ Icc 0 t0 :=
    closure_minimal (fun t ht => ht.1) isClosed_Icc
  have hy_le : y t1 ≤ b t1 :=
    le_on_closure (s := E) (f := y) (g := b)
      (fun t ht => ht.2.le)
      (hy_cont.mono hclosure_sub)
      (hb_cont.mono (hclosure_sub.trans (Icc_subset_Icc le_rfl ht0.2.le)))
      (csInf_mem_closure hEne hEbdd)
  have hcont_b_at : ContinuousAt b t1 := by
    apply ContinuousAt.div continuousAt_const
    · fun_prop
    · have hpos : 0 < 2 * (t1 + c) := by linarith [ht1_ge, hc]
      exact hpos.ne'
  have hcont_y_at : ContinuousAt y t1 := by
    obtain ⟨d, hd, -⟩ := hy t1 ht1_memIco
    exact hd.continuousAt
  have ht1_notE : t1 ∉ E := by
    intro ht1E
    have ht1_pos : 0 < t1 := by
      rcases eq_or_lt_of_le ht1_ge with hzero | hpos
      · exfalso
        have hb0 : b 0 = -n / (2 * c) := by simp [b]
        have hlt : y 0 < b 0 := by simpa only [hzero] using ht1E.2
        rw [hb0] at hlt
        linarith
      · exact hpos
    have hnbhd : {t : ℝ | y t < b t} ∈ 𝓝 t1 :=
      hcont_y_at.eventually_lt hcont_b_at ht1E.2
    obtain ⟨l, u, ht1Ioo, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnbhd
    have hmax : max l 0 < t1 := max_lt ht1Ioo.1 ht1_pos
    obtain ⟨s, hls, hst1⟩ := exists_between hmax
    have hsE : s ∈ E := by
      refine ⟨⟨le_of_lt (lt_of_le_of_lt (le_max_right l 0) hls), hst1.le.trans ht1_le⟩, ?_⟩
      exact hsub ⟨lt_of_le_of_lt (le_max_left l 0) hls, hst1.trans ht1Ioo.2⟩
    have hsge : t1 ≤ s := csInf_le hEbdd hsE
    linarith
  have hy_eq : y t1 = b t1 := le_antisymm hy_le (le_of_not_gt (fun hlt => ht1_notE ⟨⟨ht1_ge, ht1_le⟩, hlt⟩))
  have hb_neg : ∀ t : ℝ, 0 ≤ t → b t < 0 := by
    intro t ht
    unfold b
    exact div_neg_of_neg_of_pos (by linarith) (by linarith [ht, hc])
  have hy_t1_neg : y t1 < 0 := by
    rw [hy_eq]
    exact hb_neg t1 ht1_ge
  have ht1_lt_t0 : t1 < t0 := by
    rcases lt_or_eq_of_le ht1_le with hlt | heq
    · exact hlt
    · exfalso
      exact ht1_notE ⟨⟨ht1_ge, ht1_le⟩, by simpa [heq] using hfail⟩
  have hnear : ∀ᶠ t in 𝓝 t1, y t < 0 :=
    hcont_y_at.eventually_lt continuousAt_const hy_t1_neg
  have hmem_gt : {t : ℝ | y t < 0} ∩ Iio t0 ∈ 𝓝[>] t1 := by
    exact nhdsWithin_le_nhds (Filter.inter_mem hnear (Iio_mem_nhds ht1_lt_t0))
  obtain ⟨u, ⟨ht1u, hut0⟩, husub⟩ :=
    (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset ht1_lt_t0).mp hmem_gt
  obtain ⟨t2, ht2E, ht2u⟩ := exists_lt_of_csInf_lt hEne ht1u
  have ht2_ge : t1 ≤ t2 := csInf_le hEbdd ht2E
  have ht2_gt : t1 < t2 := lt_of_le_of_ne ht2_ge (Ne.symm (fun h => ht1_notE (h ▸ ht2E)))
  have ht2_lt_u : t2 < u := ht2u
  have ht2_lt_t0 : t2 < t0 := ht2_lt_u.trans_le hut0
  have hy_neg_Icc : ∀ t ∈ Icc t1 t2, y t < 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with ht1eq | ht1lt
    · rw [← ht1eq]
      exact hy_t1_neg
    · have htu : t ∈ Ioo t1 u := by
        rcases eq_or_lt_of_le ht.2 with ht2eq | htlt2
        · rw [ht2eq]
          exact ⟨ht2_gt, ht2_lt_u⟩
        · exact ⟨ht1lt, htlt2.trans ht2_lt_u⟩
      exact (husub htu).1
  have hy_cont_Icc : ContinuousOn y (Icc t1 t2) := by
    apply hy_cont.mono
    intro t ht
    exact ⟨ht1_ge.trans ht.1, (ht.2.trans_lt ht2_lt_t0).le⟩
  let phi : ℝ → ℝ := fun t => -1 / y t
  let psi : ℝ → ℝ := fun t => (2 / n) * (t + c)
  let g : ℝ → ℝ := fun t => phi t - psi t
  have hphi_cont : ContinuousOn phi (Icc t1 t2) := by
    apply ContinuousOn.div continuousOn_const
    · exact hy_cont_Icc
    · intro t ht
      exact ne_of_lt (hy_neg_Icc t ht)
  have hpsi_cont : ContinuousOn psi (Icc t1 t2) := by
    apply ContinuousOn.mul continuousOn_const
    fun_prop
  have hg_cont : ContinuousOn g (Icc t1 t2) := hphi_cont.sub hpsi_cont
  have hderiv : ∀ t ∈ Ioo t1 t2, ∃ d : ℝ,
      HasDerivAt g (d / (y t) ^ 2 - 2 / n) t ∧ 0 ≤ d / (y t) ^ 2 - 2 / n := by
    intro t ht
    obtain ⟨d, hd, hdle⟩ := hy t ⟨ht1_ge.trans ht.1.le, ht.2.trans (ht2_lt_t0.trans ht0.2)⟩
    have hyt : y t < 0 := hy_neg_Icc t ⟨ht.1.le, ht.2.le⟩
    have hyne : y t ≠ 0 := ne_of_lt hyt
    have hphi_d : HasDerivAt phi (d / (y t) ^ 2) t := by
      have h := (hasDerivAt_const (x := t) (-1 : ℝ)).div hd hyne
      convert h using 1
      ring
    have hpsi_d : HasDerivAt psi (2 / n) t := by
      have h := ((hasDerivAt_id t).add_const c).const_mul (2 / n)
      simpa only [psi, id, mul_one] using h
    have hg_d : HasDerivAt g (d / (y t) ^ 2 - 2 / n) t := by
      change HasDerivAt (fun s => phi s - psi s) (d / (y t) ^ 2 - 2 / n) t
      exact hphi_d.sub hpsi_d
    have hy2pos : 0 < (y t) ^ 2 := sq_pos_of_ne_zero hyne
    have hle : 2 / n ≤ d / (y t) ^ 2 := by
      rw [le_div_iff₀ hy2pos]
      linarith
    exact ⟨d, hg_d, by linarith⟩
  have hmono : MonotoneOn g (Icc t1 t2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t1 t2) hg_cont
    · intro t ht
      have htIoo : t ∈ Ioo t1 t2 := by simpa [interior_Icc] using ht
      obtain ⟨d, hd, -⟩ := hderiv t htIoo
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      have htIoo : t ∈ Ioo t1 t2 := by simpa [interior_Icc] using ht
      obtain ⟨d, hd, hnonneg⟩ := hderiv t htIoo
      rw [hd.deriv]
      exact hnonneg
  have hpsi_t1 : psi t1 = -1 / b t1 := by
    unfold psi b
    field_simp [hn.ne', (by linarith [ht1_ge, hc] : t1 + c ≠ 0)]
  have hpsi_t2 : psi t2 = -1 / b t2 := by
    unfold psi b
    field_simp [hn.ne', (by linarith [ht1_ge.trans ht2_ge, hc] : t2 + c ≠ 0)]
  have hg_t1 : g t1 = 0 := by
    unfold g phi
    rw [hy_eq, hpsi_t1]
    ring
  have hg_t2 : 0 ≤ g t2 := by
    have h := hmono ⟨le_rfl, ht2_ge⟩ ⟨ht2_ge, le_rfl⟩ ht2_ge
    linarith
  have hb2neg : b t2 < 0 := hb_neg t2 (ht1_ge.trans ht2_ge)
  have hy2neg : y t2 < 0 := hy_neg_Icc t2 ⟨ht2_ge, le_rfl⟩
  have hphi_ge : -1 / b t2 ≤ -1 / y t2 := by
    have hg2 : 0 ≤ phi t2 - psi t2 := by simpa [g] using hg_t2
    rw [hpsi_t2] at hg2
    unfold phi at hg2
    linarith
  have hle : b t2 ≤ y t2 := by
    have h2 : 1 / (-b t2) ≤ 1 / (-y t2) := by
      have h1 : 1 / (-b t2) = -1 / b t2 := by
        field_simp
      have h3 : 1 / (-y t2) = -1 / y t2 := by
        field_simp
      rw [h1, h3]
      exact hphi_ge
    have h3 := (one_div_le_one_div (by linarith : 0 < -b t2)
      (by linarith : 0 < -y t2)).mp h2
    linarith
  linarith [ht2E.2]

end ODE

alias false_of_area_upper_barriers := not_nonnegative_area_upper_barriers_shift

end DifferentialGeometry.Analysis
