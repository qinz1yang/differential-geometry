module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import DifferentialGeometry.Analysis.Calculus.Derivative.Monotonicity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Int
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {h : ℝ → ℝ}

theorem exists_cross_nhds (hh : ContDiff ℝ 1 h) {t : ℝ} {k : ℤ} (hk : h t = k)
    (ht : 0 < deriv h t) :
    ∃ δ > 0, (∀ u ∈ Ioo t (t + δ), (k : ℝ) < h u ∧ h u < k + 1) ∧
      ∀ u ∈ Ioo (t - δ) t, (k : ℝ) - 1 < h u ∧ h u < k := by
  obtain ⟨δ₁, hδ₁, hmono⟩ := exists_strictMonoOn_of_deriv_pos hh ht
  obtain ⟨δ₂, hδ₂, hcont⟩ := Metric.continuous_iff.mp hh.continuous t 1 one_pos
  have hdist (u : ℝ) (hu : |u - t| < δ₂) : |h u - h t| < 1 := by
    have := hcont u (by rwa [Real.dist_eq])
    rwa [Real.dist_eq] at this
  have htm : t ∈ Ioo (t - δ₁) (t + δ₁) := ⟨by linarith, by linarith⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu => ?_, fun u hu => ?_⟩
  · have hu1 : u < t + δ₁ := lt_of_lt_of_le hu.2 (by linarith [min_le_left δ₁ δ₂])
    have hu2 : u < t + δ₂ := lt_of_lt_of_le hu.2 (by linarith [min_le_right δ₁ δ₂])
    have hlt := hmono htm ⟨by linarith [hu.1], hu1⟩ hu.1
    have hd := hdist u (by rw [abs_lt]; constructor <;> linarith [hu.1])
    rw [abs_lt, hk] at hd
    rw [hk] at hlt
    constructor <;> linarith [hd.2]
  · have hu1 : t - δ₁ < u := lt_of_le_of_lt (by linarith [min_le_left δ₁ δ₂]) hu.1
    have hu2 : t - δ₂ < u := lt_of_le_of_lt (by linarith [min_le_right δ₁ δ₂]) hu.1
    have hlt := hmono ⟨hu1, by linarith [hu.2]⟩ htm hu.2
    have hd := hdist u (by rw [abs_lt]; constructor <;> linarith [hu.2])
    rw [abs_lt, hk] at hd
    rw [hk] at hlt
    constructor <;> linarith [hd.1]

theorem exists_cross_nhds_neg (hh : ContDiff ℝ 1 h) {t : ℝ} {k : ℤ} (hk : h t = k)
    (ht : deriv h t < 0) :
    ∃ δ > 0, (∀ u ∈ Ioo t (t + δ), (k : ℝ) - 1 < h u ∧ h u < k) ∧
      ∀ u ∈ Ioo (t - δ) t, (k : ℝ) < h u ∧ h u < k + 1 := by
  have hk' : (-h) t = ((-k : ℤ) : ℝ) := by simp [hk]
  have ht' : 0 < deriv (-h) t := by rw [deriv.neg]; linarith
  obtain ⟨δ, hδ, h1, h2⟩ := exists_cross_nhds (show ContDiff ℝ 1 (-h) from hh.neg) hk' ht'
  refine ⟨δ, hδ, fun u hu => ?_, fun u hu => ?_⟩
  · have := h1 u hu
    simp only [Int.cast_neg, Pi.neg_apply] at this
    constructor <;> linarith [this.1, this.2]
  · have := h2 u hu
    simp only [Int.cast_neg, Pi.neg_apply] at this
    constructor <;> linarith [this.1, this.2]

theorem cross_isolated (hh : ContDiff ℝ 1 h) {t : ℝ} {k : ℤ} (hk : h t = k)
    (ht : deriv h t ≠ 0) :
    ∃ δ > 0, ∀ u ∈ Ioo (t - δ) (t + δ), (∃ j : ℤ, h u = j) → u = t := by
  have key : ∀ δ : ℝ, (∀ u ∈ Ioo t (t + δ), ∃ i : ℤ, (i : ℝ) < h u ∧ h u < i + 1) →
      (∀ u ∈ Ioo (t - δ) t, ∃ i : ℤ, (i : ℝ) < h u ∧ h u < i + 1) →
      ∀ u ∈ Ioo (t - δ) (t + δ), (∃ j : ℤ, h u = j) → u = t := by
    intro δ h1 h2 u hu hj
    obtain ⟨j, hj⟩ := hj
    by_contra hne
    have hb : ∃ i : ℤ, (i : ℝ) < h u ∧ h u < i + 1 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h2 u ⟨hu.1, hlt⟩
      · exact h1 u ⟨hgt, hu.2⟩
    obtain ⟨i, hi1, hi2⟩ := hb
    rw [hj] at hi1 hi2
    have h3 : i < j := by exact_mod_cast hi1
    have h4 : j < i + 1 := by exact_mod_cast hi2
    omega
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · obtain ⟨δ, hδ, h1, h2⟩ := exists_cross_nhds_neg hh hk hneg
    refine ⟨δ, hδ, key δ (fun u hu => ⟨k - 1, ?_⟩) (fun u hu => ⟨k, h2 u hu⟩)⟩
    have := h1 u hu
    push_cast
    constructor <;> linarith [this.1, this.2]
  · obtain ⟨δ, hδ, h1, h2⟩ := exists_cross_nhds hh hk hpos
    refine ⟨δ, hδ, key δ (fun u hu => ⟨k, h1 u hu⟩) (fun u hu => ⟨k - 1, ?_⟩)⟩
    have := h2 u hu
    push_cast
    constructor <;> linarith [this.1, this.2]

theorem finite_cross (hh : ContDiff ℝ 1 h) (hreg : ∀ t (k : ℤ), h t = k → deriv h t ≠ 0)
    (a b : ℝ) : {t | t ∈ Icc a b ∧ ∃ k : ℤ, h t = k}.Finite := by
  set S := {t | t ∈ Icc a b ∧ ∃ k : ℤ, h t = k}
  have hS : IsCompact S := by
    have he : S = Icc a b ∩ h ⁻¹' range ((↑) : ℤ → ℝ) := by
      ext t
      simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_range]
      exact and_congr_right fun _ => ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
    rw [he]
    exact isCompact_Icc.inter_right
      (Int.isClosedEmbedding_coe_real.isClosed_range.preimage hh.continuous)
  have hiso : ∀ t ∈ S, ∃ U ∈ 𝓝 t, ∀ u ∈ U, u ∈ S → u = t := by
    rintro t ⟨-, k, hk⟩
    obtain ⟨δ, hδ, hδiso⟩ := cross_isolated hh hk (hreg t k hk)
    exact ⟨Ioo (t - δ) (t + δ), Ioo_mem_nhds (by linarith) (by linarith),
      fun u hu huS => hδiso u hu huS.2⟩
  choose! U hU hUiso using hiso
  obtain ⟨F, hFS, hcover⟩ := hS.elim_nhds_subcover U hU
  refine F.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hcover hy)
  rw [hUiso x (hFS x hx) y hyx hy]
  exact hx

theorem forall_mem_Ioo_of_no_cross (hc : Continuous h) {t t' u₀ : ℝ} {k : ℤ}
    (hno : ∀ u ∈ Ioo t t', ∀ j : ℤ, h u ≠ j) (hu₀ : u₀ ∈ Ioo t t')
    (hk : (k : ℝ) < h u₀ ∧ h u₀ < k + 1) :
    ∀ u ∈ Ioo t t', (k : ℝ) < h u ∧ h u < k + 1 := by
  intro u hu
  have hsub : uIcc u₀ u ⊆ Ioo t t' := by
    intro w hw
    rcases le_total u₀ u with hle | hle
    · rw [uIcc_of_le hle] at hw
      exact ⟨by linarith [hw.1, hu₀.1], by linarith [hw.2, hu.2]⟩
    · rw [uIcc_of_ge hle] at hw
      exact ⟨by linarith [hw.1, hu.1], by linarith [hw.2, hu₀.2]⟩
  have hivt := intermediate_value_uIcc (a := u₀) (b := u) hc.continuousOn
  by_contra hn
  rw [not_and_or, not_lt, not_lt] at hn
  rcases hn with hn | hn
  · obtain ⟨w, hw, hwk⟩ := hivt (show (k : ℝ) ∈ uIcc (h u₀) (h u) from
      mem_uIcc.mpr (Or.inr ⟨hn, hk.1.le⟩))
    exact hno w (hsub hw) k hwk
  · obtain ⟨w, hw, hwk⟩ := hivt (show ((k + 1 : ℤ) : ℝ) ∈ uIcc (h u₀) (h u) from
      mem_uIcc.mpr (Or.inl ⟨by push_cast; exact hk.2.le, by push_cast; exact hn⟩))
    exact hno w (hsub hw) (k + 1) hwk

theorem mem_Icc_of_forall_Ioo (hc : Continuous h) {t t' : ℝ} (htt' : t < t') {a b : ℝ}
    (hab : ∀ u ∈ Ioo t t', a < h u ∧ h u < b) : h t ∈ Icc a b ∧ h t' ∈ Icc a b := by
  have hsub : h '' closure (Ioo t t') ⊆ Icc a b := by
    refine (image_closure_subset_closure_image hc).trans ?_
    refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(hab u hu).1.le, (hab u hu).2.le⟩
  rw [closure_Ioo htt'.ne] at hsub
  exact ⟨hsub ⟨t, left_mem_Icc.mpr htt'.le, rfl⟩, hsub ⟨t', right_mem_Icc.mpr htt'.le, rfl⟩⟩

theorem exists_mem_Ioo_inter (t t' δ : ℝ) (htt' : t < t') (hδ : 0 < δ) :
    ∃ u, u ∈ Ioo t t' ∧ u ∈ Ioo t (t + δ) := by
  refine ⟨t + min δ (t' - t) / 2, ⟨?_, ?_⟩, ?_, ?_⟩
  · have := lt_min hδ (sub_pos.mpr htt')
    linarith
  · linarith [min_le_right δ (t' - t)]
  · have := lt_min hδ (sub_pos.mpr htt')
    linarith
  · linarith [min_le_left δ (t' - t)]

theorem exists_mem_Ioo_inter' (t t' δ : ℝ) (htt' : t < t') (hδ : 0 < δ) :
    ∃ u, u ∈ Ioo t t' ∧ u ∈ Ioo (t' - δ) t' := by
  refine ⟨t' - min δ (t' - t) / 2, ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [min_le_right δ (t' - t)]
  · have := lt_min hδ (sub_pos.mpr htt')
    linarith
  · linarith [min_le_left δ (t' - t)]
  · have := lt_min hδ (sub_pos.mpr htt')
    linarith

theorem forall_mem_Ioo_of_cross_pos (hh : ContDiff ℝ 1 h) {t t' : ℝ} (htt' : t < t') {k : ℤ}
    (hk : h t = k) (hpos : 0 < deriv h t) (hno : ∀ u ∈ Ioo t t', ∀ j : ℤ, h u ≠ j) :
    ∀ u ∈ Ioo t t', (k : ℝ) < h u ∧ h u < k + 1 := by
  obtain ⟨δ, hδ, h1, -⟩ := exists_cross_nhds hh hk hpos
  obtain ⟨u₀, hu₀, hu₀'⟩ := exists_mem_Ioo_inter t t' δ htt' hδ
  exact forall_mem_Ioo_of_no_cross hh.continuous hno hu₀ (h1 u₀ hu₀')

theorem forall_mem_Ioo_of_cross_pos' (hh : ContDiff ℝ 1 h) {t t' : ℝ} (htt' : t < t') {k : ℤ}
    (hk : h t' = k) (hpos : 0 < deriv h t') (hno : ∀ u ∈ Ioo t t', ∀ j : ℤ, h u ≠ j) :
    ∀ u ∈ Ioo t t', (k : ℝ) - 1 < h u ∧ h u < k := by
  obtain ⟨δ, hδ, -, h2⟩ := exists_cross_nhds hh hk hpos
  obtain ⟨u₀, hu₀, hu₀'⟩ := exists_mem_Ioo_inter' t t' δ htt' hδ
  have h2' := h2 u₀ hu₀'
  have := forall_mem_Ioo_of_no_cross hh.continuous hno hu₀ (k := k - 1)
    (by push_cast; constructor <;> linarith [h2'.1, h2'.2])
  intro u hu
  have := this u hu
  push_cast at this
  constructor <;> linarith [this.1, this.2]

theorem cross_step (hh : ContDiff ℝ 1 h) (hreg : ∀ t (k : ℤ), h t = k → deriv h t ≠ 0)
    {t t' : ℝ} (htt' : t < t') {k k' : ℤ} (hk : h t = k) (hk' : h t' = k')
    (hno : ∀ u ∈ Ioo t t', ∀ j : ℤ, h u ≠ j) (hne : h t ≠ h t') (hpos : 0 < deriv h t) :
    0 < deriv h t' ∧ h t' = h t + 1 := by
  have hbr := forall_mem_Ioo_of_cross_pos hh htt' hk hpos hno
  have hcl := (mem_Icc_of_forall_Ioo hh.continuous htt' hbr).2
  rw [hk'] at hcl
  have hc1 : k ≤ k' := by exact_mod_cast hcl.1
  have hc2 : k' ≤ k + 1 := by exact_mod_cast hcl.2
  have hkk' : k' ≠ k := by
    intro he
    apply hne
    rw [hk, hk', he]
  have hval : k' = k + 1 := by omega
  have hval' : h t' = h t + 1 := by rw [hk, hk', hval]; push_cast; ring
  refine ⟨?_, hval'⟩
  by_contra hd
  have hneg : deriv h t' < 0 := lt_of_le_of_ne (not_lt.mp hd) (hreg t' k' hk')
  obtain ⟨δ, hδ, -, h2⟩ := exists_cross_nhds_neg hh hk' hneg
  obtain ⟨u, hu, hu'⟩ := exists_mem_Ioo_inter' t t' δ htt' hδ
  have h3 := (h2 u hu').1
  have h4 := (hbr u hu).2
  rw [hval] at h3
  push_cast at h3
  linarith

theorem cross_propagate (hh : ContDiff ℝ 1 h) (hreg : ∀ t (k : ℤ), h t = k → deriv h t ≠ 0)
    {I : Set ℝ} (hI : I.OrdConnected)
    (hno : ∀ t ∈ I, ∀ t' ∈ I, t < t' → (∃ k : ℤ, h t = k) → (∃ k : ℤ, h t' = k) →
      (∀ u ∈ Ioo t t', ∀ j : ℤ, h u ≠ j) → h t ≠ h t')
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hc₀ : ∃ k : ℤ, h t₀ = k) (hpos : 0 < deriv h t₀) :
    ∀ t ∈ I, t₀ < t → (∃ k : ℤ, h t = k) → 0 < deriv h t ∧ h t₀ < h t := by
  intro t₁ ht₁ h01 hc₁
  by_contra hbad
  set B := {t | t ∈ Icc t₀ t₁ ∧ (∃ k : ℤ, h t = k) ∧ t₀ < t ∧ ¬(0 < deriv h t ∧ h t₀ < h t)}
  have hBfin : B.Finite := (finite_cross hh hreg t₀ t₁).subset fun t ht => ⟨ht.1, ht.2.1⟩
  obtain ⟨u, huB, humin⟩ := Set.exists_min_image B id hBfin
    ⟨t₁, ⟨right_mem_Icc.mpr h01.le, hc₁, h01, hbad⟩⟩
  set P := {t | t ∈ Icc t₀ t₁ ∧ (∃ k : ℤ, h t = k) ∧ t < u}
  have hPfin : P.Finite := (finite_cross hh hreg t₀ t₁).subset fun t ht => ⟨ht.1, ht.2.1⟩
  obtain ⟨v, hvP, hvmax⟩ := Set.exists_max_image P id hPfin
    ⟨t₀, ⟨left_mem_Icc.mpr h01.le, hc₀, huB.2.2.1⟩⟩
  have hvu : v < u := hvP.2.2
  have hnov : ∀ w ∈ Ioo v u, ∀ j : ℤ, h w ≠ j := by
    intro w hw j hj
    have hwP : w ∈ P := ⟨⟨by linarith [hvP.1.1, hw.1], by linarith [huB.1.2, hw.2]⟩,
      ⟨j, hj⟩, hw.2⟩
    have := hvmax w hwP
    simp only [id] at this
    linarith [hw.1]
  have hvgood : 0 < deriv h v ∧ h t₀ ≤ h v := by
    rcases eq_or_lt_of_le hvP.1.1 with he | hlt
    · rw [← he]
      exact ⟨hpos, le_rfl⟩
    · by_contra hn
      have hvB : v ∈ B := ⟨hvP.1, hvP.2.1, hlt, fun hg => hn ⟨hg.1, hg.2.le⟩⟩
      have := humin v hvB
      simp only [id] at this
      linarith
  have hvI : v ∈ I := hI.out ht₀ ht₁ hvP.1
  have huI : u ∈ I := hI.out ht₀ ht₁ huB.1
  obtain ⟨kv, hkv⟩ := hvP.2.1
  obtain ⟨ku, hku⟩ := huB.2.1
  have hne := hno v hvI u huI hvu ⟨kv, hkv⟩ ⟨ku, hku⟩ hnov
  obtain ⟨hd, hval⟩ := cross_step hh hreg hvu hkv hku hnov hne hvgood.1
  exact huB.2.2.2 ⟨hd, by linarith [hvgood.2]⟩

theorem neg_hypotheses {I : Set ℝ} (hreg : ∀ t (k : ℤ), h t = k → deriv h t ≠ 0)
    (hno : ∀ t ∈ I, ∀ t' ∈ I, t < t' → (∃ k : ℤ, h t = k) → (∃ k : ℤ, h t' = k) →
      (∀ u ∈ Ioo t t', ∀ j : ℤ, h u ≠ j) → h t ≠ h t') :
    (∀ t (k : ℤ), (-h) t = k → deriv (-h) t ≠ 0) ∧
      ∀ t ∈ I, ∀ t' ∈ I, t < t' → (∃ k : ℤ, (-h) t = k) → (∃ k : ℤ, (-h) t' = k) →
        (∀ u ∈ Ioo t t', ∀ j : ℤ, (-h) u ≠ j) → (-h) t ≠ (-h) t' := by
  have hcross (t : ℝ) : (∃ k : ℤ, (-h) t = k) ↔ ∃ k : ℤ, h t = k := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by simp only [Pi.neg_apply] at hk; push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by simp only [Pi.neg_apply]; push_cast; linarith⟩
  refine ⟨fun t k hk => ?_, fun t ht t' ht' htt' hc hc' hnoc => ?_⟩
  · obtain ⟨j, hj⟩ := (hcross t).mp ⟨k, hk⟩
    rw [deriv.neg, neg_ne_zero]
    exact hreg t j hj
  · have h1 := hno t ht t' ht' htt' ((hcross t).mp hc) ((hcross t').mp hc')
      (fun u hu j hj => hnoc u hu (-j) (by simp only [Pi.neg_apply]; push_cast; linarith))
    simp only [Pi.neg_apply, ne_eq, neg_inj]
    exact h1

theorem cross_sign_eq (hh : ContDiff ℝ 1 h) (hreg : ∀ t (k : ℤ), h t = k → deriv h t ≠ 0)
    {I : Set ℝ} (hI : I.OrdConnected)
    (hno : ∀ t ∈ I, ∀ t' ∈ I, t < t' → (∃ k : ℤ, h t = k) → (∃ k : ℤ, h t' = k) →
      (∀ u ∈ Ioo t t', ∀ j : ℤ, h u ≠ j) → h t ≠ h t')
    {t t' : ℝ} (ht : t ∈ I) (ht' : t' ∈ I) (hc : ∃ k : ℤ, h t = k) (hc' : ∃ k : ℤ, h t' = k)
    (hpos : 0 < deriv h t) : 0 < deriv h t' := by
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · exact (cross_propagate hh hreg hI hno ht hc hpos t' ht' hlt hc').1
  · rwa [← heq]
  · by_contra hn
    obtain ⟨k', hk'⟩ := hc'
    have hneg : deriv h t' < 0 := lt_of_le_of_ne (not_lt.mp hn) (hreg t' k' hk')
    obtain ⟨hreg', hno'⟩ := neg_hypotheses hreg hno
    have := (cross_propagate (show ContDiff ℝ 1 (-h) from hh.neg) hreg' hI hno' ht'
      ⟨-k', by simp [hk']⟩ (by rw [deriv.neg]; linarith) t ht hgt
      (by obtain ⟨k, hk⟩ := hc; exact ⟨-k, by simp [hk]⟩)).1
    rw [deriv.neg] at this
    linarith

theorem forall_ne_int_of_periodic (hh : ContDiff ℝ 1 h)
    (hreg : ∀ t (k : ℤ), h t = k → deriv h t ≠ 0) (hper : ∀ t, h (t + 1) = h t)
    (hno : ∀ t t', t < t' → (∃ k : ℤ, h t = k) → (∃ k : ℤ, h t' = k) →
      (∀ u ∈ Ioo t t', ∀ j : ℤ, h u ≠ j) → h t ≠ h t') :
    ∀ t (k : ℤ), h t ≠ k := by
  have hno' : ∀ t ∈ (univ : Set ℝ), ∀ t' ∈ (univ : Set ℝ), t < t' → (∃ k : ℤ, h t = k) →
      (∃ k : ℤ, h t' = k) → (∀ u ∈ Ioo t t', ∀ j : ℤ, h u ≠ j) → h t ≠ h t' :=
    fun t _ t' _ => hno t t'
  intro t₀ k hk
  have hc₁ : ∃ j : ℤ, h (t₀ + 1) = j := ⟨k, by rw [hper, hk]⟩
  rcases lt_or_gt_of_ne (hreg t₀ k hk) with hneg | hpos
  · obtain ⟨hreg', hno''⟩ := neg_hypotheses hreg hno'
    have := (cross_propagate (show ContDiff ℝ 1 (-h) from hh.neg) hreg' ordConnected_univ hno''
      (mem_univ t₀) ⟨-k, by simp [hk]⟩ (by rw [deriv.neg]; linarith) (t₀ + 1) (mem_univ _)
      (by linarith)
      (by obtain ⟨j, hj⟩ := hc₁; exact ⟨-j, by simp [hj]⟩)).2
    simp only [Pi.neg_apply, hper] at this
    exact lt_irrefl _ this
  · have := (cross_propagate hh hreg ordConnected_univ hno' (mem_univ t₀) ⟨k, hk⟩ hpos
      (t₀ + 1) (mem_univ _) (by linarith) hc₁).2
    rw [hper] at this
    exact lt_irrefl _ this

theorem exists_cross_of_add_one (hc : Continuous h) (hper : ∀ t, h (t + 1) = h t + 1) :
    ∃ t₀ : ℝ, ∃ k : ℤ, h t₀ = k := by
  have h1 : h 0 < ((⌊h 0⌋ + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one _
  have h2 : ((⌊h 0⌋ + 1 : ℤ) : ℝ) ≤ h 1 := by
    have := hper 0
    rw [zero_add] at this
    rw [this]
    push_cast
    linarith [Int.floor_le (h 0)]
  obtain ⟨t₀, -, ht₀⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ⟨h1.le, h2⟩
  exact ⟨t₀, _, ht₀⟩

end DifferentialGeometry.Analysis
