module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

namespace DifferentialGeometry
namespace Analysis

theorem hasDerivAt_integral_sqrt (Φ : ℝ → ℝ → ℝ) {L s₀ ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε)
    (hΦ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => Φ p.1 p.2)
      (Set.Ioo (s₀ - ε) (s₀ + ε) ×ˢ Set.Icc 0 L))
    (hpos : ∀ t ∈ Set.Icc 0 L, 0 < Φ s₀ t) :
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..L, Real.sqrt (Φ s t))
      (∫ t in (0 : ℝ)..L,
        fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 p.2) (s₀, t) (1, 0) /
          (2 * Real.sqrt (Φ s₀ t))) s₀ := by
  classical
  let G : ℝ × ℝ → ℝ := fun p => Φ p.1 p.2
  let U : Set (ℝ × ℝ) := Set.Ioo (s₀ - ε) (s₀ + ε) ×ˢ Set.Icc 0 L
  have hUunique : UniqueDiffOn ℝ U :=
    (isOpen_Ioo.uniqueDiffOn).prod (uniqueDiffOn_Icc hL)
  have hs₀U : s₀ ∈ Set.Ioo (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
  let clamp : ℝ → ℝ := fun t => max 0 (min t L)
  let H : ℝ × ℝ → ℝ := fun p => G (p.1, clamp p.2)
  have hclamp_cont : Continuous (fun p : ℝ × ℝ => (p.1, clamp p.2)) :=
    continuous_fst.prodMk (continuous_const.max (continuous_snd.min continuous_const))
  have hclamp_maps : MapsTo (fun p : ℝ × ℝ => (p.1, clamp p.2))
      (Set.Ioo (s₀ - ε) (s₀ + ε) ×ˢ (Set.univ : Set ℝ)) U := by
    rintro ⟨s, t⟩ ⟨hs, _⟩
    refine ⟨hs, ?_⟩
    dsimp only [clamp]
    constructor
    · exact le_max_left 0 (min t L)
    · exact max_le (le_of_lt hL) (min_le_right t L)
  have hHcont : ContinuousOn H (Set.Ioo (s₀ - ε) (s₀ + ε) ×ˢ (Set.univ : Set ℝ)) := by
    simpa only [H, Function.comp_def] using hΦ.continuousOn.comp hclamp_cont.continuousOn hclamp_maps
  have hbase_compact : IsCompact ({s₀} ×ˢ Set.Icc 0 L) :=
    isCompact_singleton.prod isCompact_Icc
  have hbase_sub : ({s₀} ×ˢ Set.Icc 0 L) ⊆
      Set.Ioo (s₀ - ε) (s₀ + ε) ×ˢ (Set.univ : Set ℝ) := by
    rintro ⟨s, t⟩ ⟨rfl, _⟩
    exact ⟨hs₀U, mem_univ _⟩
  have hbase_cont : ContinuousOn H ({s₀} ×ˢ Set.Icc 0 L) := hHcont.mono hbase_sub
  have hbase_ne : ({s₀} ×ˢ Set.Icc 0 L).Nonempty :=
    ⟨(s₀, 0), rfl, le_rfl, le_of_lt hL⟩
  obtain ⟨pmin, hpmin_mem, hpmin_le⟩ := hbase_compact.exists_isMinOn hbase_ne hbase_cont
  let m : ℝ := H pmin
  have hpmin_fst : pmin.1 = s₀ := hpmin_mem.1
  have hpmin_snd : pmin.2 ∈ Set.Icc 0 L := hpmin_mem.2
  have hm_pos : 0 < m := by
    have hval : H pmin = G pmin := by
      dsimp only [H, clamp]
      rw [min_eq_left hpmin_snd.2, max_eq_right hpmin_snd.1]
    dsimp only [m]
    rw [hval]
    change 0 < Φ pmin.1 pmin.2
    rw [hpmin_fst]
    exact hpos pmin.2 hpmin_snd
  let n : Set (ℝ × ℝ) :=
    (Set.Ioo (s₀ - ε) (s₀ + ε) ×ˢ (Set.univ : Set ℝ)) ∩ H ⁻¹' Set.Ioi (m / 2)
  have hn_open : IsOpen n := by
    simpa only [n] using hHcont.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) isOpen_Ioi
  have hbase_n : ({s₀} ×ˢ Set.Icc 0 L) ⊆ n := by
    rintro ⟨s, t⟩ ⟨hst, ht⟩
    have hst' : s = s₀ := by simpa using hst
    subst s
    refine ⟨⟨hs₀U, mem_univ _⟩, ?_⟩
    have hle : m ≤ H (s₀, t) := hpmin_le ⟨rfl, ht⟩
    have hval : H (s₀, t) = G (s₀, t) := by
      dsimp only [H, clamp]
      rw [min_eq_left ht.2, max_eq_right ht.1]
    change m / 2 < H (s₀, t)
    rw [hval]
    linarith
  obtain ⟨ub, vb, hub_open, _hvb_open, hs₀_ub, hIcc_vb, huv_n⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hn_open hbase_n
  have hs₀_ub' : s₀ ∈ ub := hs₀_ub rfl
  obtain ⟨δ₀, hδ₀pos, hδ₀sub⟩ := Metric.isOpen_iff.mp hub_open s₀ hs₀_ub'
  let δ : ℝ := min δ₀ ε / 2
  have hδpos : 0 < δ := by
    dsimp only [δ]
    positivity
  have hδltε : δ < ε := by
    have hεle : ε ≤ 2 * ε := by linarith
    have hmin : min δ₀ ε ≤ ε := min_le_right _ _
    dsimp only [δ]
    linarith
  have hδltδ₀ : δ < δ₀ := by
    have hmin : min δ₀ ε ≤ δ₀ := min_le_left _ _
    have hδ₀pos' : 0 < δ₀ := hδ₀pos
    dsimp only [δ]
    linarith
  let K : Set (ℝ × ℝ) := Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.Icc 0 L
  have hK_sub_n : K ⊆ n := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hs_ball : s ∈ Metric.ball s₀ δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hs_ub : s ∈ ub := hδ₀sub hs_ball
    have ht_vb : t ∈ vb := hIcc_vb ht
    exact huv_n ⟨hs_ub, ht_vb⟩
  have hK_compact : IsCompact K := (isCompact_Icc).prod isCompact_Icc
  have hK_sub_U : K ⊆ U := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ht⟩
  have hfderiv_cont : ContinuousOn (fderivWithin ℝ G U) K :=
    (hΦ.continuousOn_fderivWithin hUunique le_rfl).mono hK_sub_U
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hfderiv_cont
  let c : ℝ := Real.sqrt (m / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hG_lb : ∀ s ∈ Set.Icc (s₀ - δ) (s₀ + δ), ∀ t ∈ Set.Icc 0 L,
      m / 2 < G (s, t) := by
    intro s hs t ht
    have hmem : (s, t) ∈ n := hK_sub_n ⟨hs, ht⟩
    have hgt : m / 2 < H (s, t) := hmem.2
    have hval : H (s, t) = G (s, t) := by
      dsimp only [H, clamp]
      rw [min_eq_left ht.2, max_eq_right ht.1]
    rwa [hval] at hgt
  have hC_nonneg : 0 ≤ C := by
    have hmem : (s₀, 0) ∈ K := ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, le_of_lt hL⟩⟩
    exact le_trans (norm_nonneg _) (hC (s₀, 0) hmem)
  let C₀ : ℝ := C / (2 * c)
  have hC₀_nonneg : 0 ≤ C₀ := by
    dsimp only [C₀]
    exact div_nonneg hC_nonneg (by positivity)
  have hderiv_bound : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ), ∀ t ∈ Set.Ioo 0 L,
      ‖fderiv ℝ G (s, t) (1, 0) / (2 * Real.sqrt (G (s, t)))‖ ≤ C₀ := by
    intro s hs t ht
    have hsU : s ∈ Set.Ioo (s₀ - ε) (s₀ + ε) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsK : s ∈ Set.Icc (s₀ - δ) (s₀ + δ) := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have htI : t ∈ Set.Icc 0 L := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hUnhds : U ∈ 𝓝 (s, t) := by
      exact prod_mem_nhds (isOpen_Ioo.mem_nhds hsU) (Icc_mem_nhds ht.1 ht.2)
    have hderiv_eq : fderivWithin ℝ G U (s, t) = fderiv ℝ G (s, t) :=
      fderivWithin_of_mem_nhds hUnhds
    have hnormL : ‖fderiv ℝ G (s, t) (1, 0)‖ ≤ C := by
      have h1 : ‖fderiv ℝ G (s, t) (1, 0)‖ ≤
          ‖fderiv ℝ G (s, t)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp
      have h3 : ‖fderiv ℝ G (s, t)‖ ≤ C := by
        have := hC (s, t) ⟨hsK, htI⟩
        rwa [hderiv_eq] at this
      calc ‖fderiv ℝ G (s, t) (1, 0)‖ ≤ ‖fderiv ℝ G (s, t)‖ * 1 := by simpa [h2] using h1
        _ = ‖fderiv ℝ G (s, t)‖ := mul_one _
        _ ≤ C := h3
    have hden_ge : 2 * c ≤ 2 * Real.sqrt (G (s, t)) := by
      have hG : m / 2 ≤ G (s, t) := le_of_lt (hG_lb s hsK t htI)
      have hsqrt : c ≤ Real.sqrt (G (s, t)) := Real.sqrt_le_sqrt hG
      linarith
    have hden_pos : 0 < 2 * Real.sqrt (G (s, t)) := by
      have hG : 0 < G (s, t) := by linarith [hG_lb s hsK t htI]
      positivity
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hden_pos,
      div_le_div_iff₀ hden_pos (by positivity)]
    calc ‖fderiv ℝ G (s, t) (1, 0)‖ * (2 * c)
        ≤ C * (2 * c) := mul_le_mul_of_nonneg_right hnormL (by positivity)
      _ ≤ C * (2 * Real.sqrt (G (s, t))) :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have hlip : ∀ t ∈ Set.Ioo 0 L,
      LipschitzOnWith C₀.toNNReal (fun s => Real.sqrt (G (s, t)))
        (Set.Ioo (s₀ - δ) (s₀ + δ)) := by
    intro t ht
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (𝕜 := ℝ) _ _ (convex_Ioo _ _)
    · intro s hs
      have hsK : s ∈ Set.Icc (s₀ - δ) (s₀ + δ) := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have htI : t ∈ Set.Icc 0 L := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hGpos : 0 < G (s, t) := by linarith [hG_lb s hsK t htI]
      have hUnhds : U ∈ 𝓝 (s, t) := by
        refine prod_mem_nhds (isOpen_Ioo.mem_nhds ?_) (Icc_mem_nhds ht.1 ht.2)
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hGdiff : DifferentiableAt ℝ G (s, t) :=
        (hΦ.contDiffAt hUnhds).differentiableAt one_ne_zero
      have hline : HasDerivAt (fun u : ℝ => (u, t)) ((1 : ℝ), 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
      have hslice : HasDerivAt (fun u : ℝ => G (u, t)) (fderiv ℝ G (s, t) (1, 0)) s :=
        by simpa only [Function.comp_def] using hGdiff.hasFDerivAt.comp_hasDerivAt s hline
      exact (hslice.sqrt (ne_of_gt hGpos)).differentiableAt
    · intro s hs
      have hsK : s ∈ Set.Icc (s₀ - δ) (s₀ + δ) := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have htI : t ∈ Set.Icc 0 L := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hGpos : 0 < G (s, t) := by linarith [hG_lb s hsK t htI]
      have hUnhds : U ∈ 𝓝 (s, t) := by
        refine prod_mem_nhds (isOpen_Ioo.mem_nhds ?_) (Icc_mem_nhds ht.1 ht.2)
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hGdiff : DifferentiableAt ℝ G (s, t) :=
        (hΦ.contDiffAt hUnhds).differentiableAt one_ne_zero
      have hline : HasDerivAt (fun u : ℝ => (u, t)) ((1 : ℝ), 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
      have hslice : HasDerivAt (fun u : ℝ => G (u, t)) (fderiv ℝ G (s, t) (1, 0)) s :=
        by simpa only [Function.comp_def] using hGdiff.hasFDerivAt.comp_hasDerivAt s hline
      have hsqrt := hslice.sqrt (ne_of_gt hGpos)
      have h1 : ‖deriv (fun u : ℝ => Real.sqrt (G (u, t))) s‖₊ =
          Real.toNNReal ‖deriv (fun u : ℝ => Real.sqrt (G (u, t))) s‖ := by
        rw [Real.toNNReal_of_nonneg (norm_nonneg _)]
        rfl
      rw [h1, hsqrt.deriv]
      exact Real.toNNReal_le_toNNReal (hderiv_bound s hs t ht)
  have hs₀K : s₀ ∈ Set.Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  let F : ℝ → ℝ → ℝ := fun s t => Real.sqrt (G (s, t))
  let F' : ℝ → ℝ := fun t => fderiv ℝ G (s₀, t) (1, 0) / (2 * Real.sqrt (G (s₀, t)))
  have hLipAe : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (0 : ℝ) L →
      LipschitzOnWith C₀.toNNReal (F · t) (Set.Ioo (s₀ - δ) (s₀ + δ)) := by
    rw [ae_iff]
    refine measure_mono_null (t := {L}) ?_ ((measure_singleton L : volume ({L} : Set ℝ) = 0))
    intro t ht
    by_contra hne
    have htne : t ≠ L := by simpa using hne
    have htIoc : t ∈ Ι (0 : ℝ) L := (not_imp.mp ht).1
    have hnot : ¬ LipschitzOnWith C₀.toNNReal (F · t) (Set.Ioo (s₀ - δ) (s₀ + δ)) :=
      (not_imp.mp ht).2
    have htI : t ∈ Set.Ioo 0 L := by
      rw [uIoc_of_le hL.le] at htIoc
      exact ⟨htIoc.1, lt_of_le_of_ne htIoc.2 htne⟩
    exact hnot (hlip t htI)
  have hDiffAe : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (0 : ℝ) L →
      HasDerivAt (F · t) (F' t) s₀ := by
    rw [ae_iff]
    refine measure_mono_null (t := {L}) ?_ ((measure_singleton L : volume ({L} : Set ℝ) = 0))
    intro t ht
    by_contra hne
    have htne : t ≠ L := by simpa using hne
    have htIoc : t ∈ Ι (0 : ℝ) L := (not_imp.mp ht).1
    have hnot : ¬ HasDerivAt (F · t) (F' t) s₀ := (not_imp.mp ht).2
    have htI : t ∈ Set.Ioo 0 L := by
      rw [uIoc_of_le hL.le] at htIoc
      exact ⟨htIoc.1, lt_of_le_of_ne htIoc.2 htne⟩
    have hGpos : 0 < G (s₀, t) := by
      have := hG_lb s₀ hs₀K t ⟨le_of_lt htI.1, le_of_lt htI.2⟩
      linarith
    have hUnhds : U ∈ 𝓝 (s₀, t) := by
      refine prod_mem_nhds (isOpen_Ioo.mem_nhds hs₀U) (Icc_mem_nhds htI.1 htI.2)
    have hGdiff : DifferentiableAt ℝ G (s₀, t) :=
      (hΦ.contDiffAt hUnhds).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun u : ℝ => (u, t)) ((1 : ℝ), 0) s₀ :=
      (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ t)
    have hslice : HasDerivAt (fun u : ℝ => G (u, t)) (fderiv ℝ G (s₀, t) (1, 0)) s₀ :=
      by simpa only [Function.comp_def] using hGdiff.hasFDerivAt.comp_hasDerivAt s₀ hline
    exact hnot (hslice.sqrt (ne_of_gt hGpos))
  have hF_meas : ∀ᶠ s in 𝓝 s₀,
      AEStronglyMeasurable (F s) (volume.restrict (Ι (0 : ℝ) L)) := by
    filter_upwards [Ioo_mem_nhds (by linarith : s₀ - δ < s₀) (by linarith : s₀ < s₀ + δ)]
      with s hs
    have hcont : ContinuousOn (F s) (Ι (0 : ℝ) L) := by
      apply Real.continuous_sqrt.comp_continuousOn
      exact hΦ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => by
          rw [uIoc_of_le hL.le] at ht
          exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨le_of_lt ht.1, ht.2⟩⟩)
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (F s₀) volume (0 : ℝ) L := by
    apply ContinuousOn.intervalIntegrable_of_Icc hL.le
    apply Real.continuous_sqrt.comp_continuousOn
    exact hΦ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hs₀U, ht⟩)
  have hF'_meas : AEStronglyMeasurable F' (volume.restrict (Ι (0 : ℝ) L)) := by
    have hF'cont : ContinuousOn F' (Set.Ioo 0 L) := by
      intro t ht
      have hUnhds : U ∈ 𝓝 (s₀, t) := by
        refine prod_mem_nhds (isOpen_Ioo.mem_nhds hs₀U) (Icc_mem_nhds ht.1 ht.2)
      have hfd : ContinuousAt (fderiv ℝ G) (s₀, t) :=
        (hΦ.contDiffAt hUnhds).continuousAt_fderiv one_ne_zero
      have hnum : ContinuousAt (fun t : ℝ => fderiv ℝ G (s₀, t) (1, 0)) t :=
        (hfd.comp (continuous_const.prodMk continuous_id).continuousAt).clm_apply
          continuousAt_const
      have hden : ContinuousAt (fun t : ℝ => 2 * Real.sqrt (G (s₀, t))) t := by
        have hGcont : ContinuousAt (fun t : ℝ => G (s₀, t)) t :=
          (hΦ.contDiffAt hUnhds).continuousAt.comp
            (continuous_const.prodMk continuous_id).continuousAt
        exact continuousAt_const.mul hGcont.sqrt
      have hdenpos : 0 < 2 * Real.sqrt (G (s₀, t)) := by
        have hGp : 0 < G (s₀, t) := by
          have := hG_lb s₀ hs₀K t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
          linarith
        positivity
      exact (hnum.div hden (ne_of_gt hdenpos)).continuousWithinAt
    have hI : volume.restrict (Ι (0 : ℝ) L) = volume.restrict (Set.Ioo 0 L) := by
      rw [uIoc_of_le hL.le]
      exact (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm
    rw [hI]
    exact hF'cont.aestronglyMeasurable measurableSet_Ioo
  have hnn : Real.nnabs C₀ = C₀.toNNReal := by
    ext
    simp [Real.coe_nnabs, Real.coe_toNNReal _ hC₀_nonneg, abs_of_nonneg hC₀_nonneg]
  have hLipAe' : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (0 : ℝ) L →
      LipschitzOnWith (Real.nnabs C₀) (F · t) (Set.Ioo (s₀ - δ) (s₀ + δ)) := by
    simpa only [hnn] using hLipAe
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := volume) (a := (0 : ℝ)) (b := L) (F := F) (F' := F') (x₀ := s₀)
    (bound := fun _ => C₀) (s := Set.Ioo (s₀ - δ) (s₀ + δ))
    (Ioo_mem_nhds (by linarith : s₀ - δ < s₀) (by linarith : s₀ < s₀ + δ))
    hF_meas hF_int hF'_meas hLipAe' intervalIntegrable_const hDiffAe
  simpa only [F, F', G] using key.2

end Analysis
end DifferentialGeometry
