/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.LebesgueEquality

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure

private theorem volume_closure_image_le_of_lipschitzOn
    {X : Type*} [MetricSpace X] (m : ℕ) (D : Set X)
    (f : X → EuclideanSpace ℝ (Fin m)) {K : ℝ≥0} (hf : LipschitzOnWith K f D) :
    volume (closure (f '' D)) ≤
      realUnitBallVolume (m : ℝ) (Nat.cast_nonneg m) * (K : ℝ≥0∞) ^ m * ediam D ^ m /
        (2 : ℝ≥0∞) ^ m := by
  have hfD : ediam (f '' D) ≤ K * ediam D := by
    refine ediam_le ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    calc edist (f x) (f x') ≤ K * edist x x' := hf hx hx'
      _ ≤ K * ediam D := by gcongr; exact edist_le_ediam_of_mem hx hx'
  calc volume (closure (f '' D))
      ≤ realUnitBallVolume (m : ℝ) (Nat.cast_nonneg m) *
          (ediam (closure (f '' D)) / 2) ^ m :=
        DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.isodiametric_inequality m _
    _ = realUnitBallVolume (m : ℝ) (Nat.cast_nonneg m) * (ediam (f '' D) / 2) ^ m := by
        rw [ediam_closure]
    _ ≤ realUnitBallVolume (m : ℝ) (Nat.cast_nonneg m) * (K * ediam D / 2) ^ m := by
        gcongr
    _ = realUnitBallVolume (m : ℝ) (Nat.cast_nonneg m) * (K : ℝ≥0∞) ^ m * ediam D ^ m /
          (2 : ℝ≥0∞) ^ m := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow, ENNReal.inv_pow]
        ring

private theorem eilenberg_fixed_scale_majorant
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : ℕ) {k : ℝ} (E : Set X) (f : X → EuclideanSpace ℝ (Fin m)) {K : ℝ≥0}
    (r ε : ℝ≥0∞) (hk : 0 < k) (hE : μH[(m : ℝ) + k] E < ⊤) (hf : LipschitzOnWith K f E)
    (hr : 0 < r) (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞, Measurable g ∧
      (∀ y, realUnitBallVolume k hk.le / (2 : ℝ≥0∞) ^ k *
        (⨅ (t : ℕ → Set X) (_ : E ∩ f ⁻¹' {y} ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
          ∑' n, ⨆ (_ : (t n).Nonempty), ediam (t n) ^ k) ≤ g y) ∧
      ∫⁻ y, g y ∂volume ≤
        realUnitBallVolume (m : ℝ) (Nat.cast_nonneg m) * realUnitBallVolume k hk.le *
          (K : ℝ≥0∞) ^ m / (2 : ℝ≥0∞) ^ ((m : ℝ) + k) * (μH[(m : ℝ) + k] E + ε) := by
  have hs : 0 < (m : ℝ) + k := add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) hk
  have hpre : (⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
      ∑' n, ⨆ (_ : (t n).Nonempty), ediam (t n) ^ ((m : ℝ) + k)) ≤ μH[(m : ℝ) + k] E := by
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup₂_of_le r hr le_rfl
  have hlt := (ENNReal.lt_add_right (ne_top_of_le_ne_top hE.ne hpre) hε.ne').trans_le
    (add_le_add hpre le_rfl)
  obtain ⟨C, hlt⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hEC, hlt⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hCr, hlt⟩ := iInf_lt_iff.1 hlt
  have hsum : ∑' l, ediam (C l ∩ E) ^ ((m : ℝ) + k) ≤ μH[(m : ℝ) + k] E + ε := by
    refine le_trans (ENNReal.tsum_le_tsum fun l ↦ ?_) hlt.le
    rcases (C l ∩ E).eq_empty_or_nonempty with h | h
    · rw [h, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hs]
      exact zero_le
    · rw [iSup_pos (h.mono inter_subset_left)]
      exact ENNReal.rpow_le_rpow (Metric.ediam_mono inter_subset_left) hs.le
  have h2m₀ : (2 : ℝ≥0∞) ^ (m : ℝ) ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have h2m : (2 : ℝ≥0∞) ^ (m : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg m) (by norm_num)
  have hexp (d : ℝ≥0∞) : realUnitBallVolume k hk.le / 2 ^ k * d ^ k *
      (realUnitBallVolume (m : ℝ) (Nat.cast_nonneg m) * (K : ℝ≥0∞) ^ m * d ^ m / 2 ^ m) =
      realUnitBallVolume (m : ℝ) (Nat.cast_nonneg m) * realUnitBallVolume k hk.le *
        (K : ℝ≥0∞) ^ m / (2 : ℝ≥0∞) ^ ((m : ℝ) + k) * d ^ ((m : ℝ) + k) := by
    rw [← ENNReal.rpow_natCast d m, ← ENNReal.rpow_natCast 2 m,
      ENNReal.rpow_add_of_nonneg (x := d) _ _ (Nat.cast_nonneg m) hk.le,
      ENNReal.rpow_add (x := 2) _ _ two_ne_zero ENNReal.ofNat_ne_top]
    simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl h2m₀) (Or.inl h2m)]
    ring
  refine ⟨fun y ↦ ∑' l, (closure (f '' (C l ∩ E))).indicator
      (fun _ ↦ realUnitBallVolume k hk.le / 2 ^ k * ediam (C l ∩ E) ^ k) y,
    Measurable.tsum fun l ↦ measurable_const.indicator isClosed_closure.measurableSet,
    fun y ↦ ?_, ?_⟩
  · have hcov : E ∩ f ⁻¹' {y} ⊆ ⋃ l, C l ∩ E ∩ f ⁻¹' {y} := by
      rintro x ⟨hxE, hxy⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hEC hxE)
      exact mem_iUnion.2 ⟨l, ⟨hl, hxE⟩, hxy⟩
    have hdiam (l : ℕ) : ediam (C l ∩ E ∩ f ⁻¹' {y}) ≤ r :=
      (Metric.ediam_mono (inter_subset_left.trans inter_subset_left)).trans (hCr l)
    calc _ ≤ realUnitBallVolume k hk.le / 2 ^ k * ∑' l,
          ⨆ (_ : (C l ∩ E ∩ f ⁻¹' {y}).Nonempty), ediam (C l ∩ E ∩ f ⁻¹' {y}) ^ k := by
          gcongr realUnitBallVolume k hk.le / 2 ^ k * ?_
          exact iInf₂_le_of_le (fun l ↦ C l ∩ E ∩ f ⁻¹' {y}) hcov (iInf_le_of_le hdiam le_rfl)
      _ = ∑' l, realUnitBallVolume k hk.le / 2 ^ k *
          ⨆ (_ : (C l ∩ E ∩ f ⁻¹' {y}).Nonempty), ediam (C l ∩ E ∩ f ⁻¹' {y}) ^ k :=
          ENNReal.tsum_mul_left.symm
      _ ≤ _ := ENNReal.tsum_le_tsum fun l ↦ ?_
    rcases (C l ∩ E ∩ f ⁻¹' {y}).eq_empty_or_nonempty with h | h
    · simp [h]
    · have hy : y ∈ closure (f '' (C l ∩ E)) := by
        obtain ⟨x, hxD, hxy⟩ := h
        exact subset_closure ⟨x, hxD, hxy⟩
      rw [iSup_pos h, indicator_of_mem hy]
      gcongr realUnitBallVolume k hk.le / 2 ^ k * ?_
      exact ENNReal.rpow_le_rpow (Metric.ediam_mono inter_subset_left) hk.le
  · rw [lintegral_tsum fun l ↦
      (measurable_const.indicator isClosed_closure.measurableSet).aemeasurable]
    calc _ ≤ ∑' l, realUnitBallVolume (m : ℝ) (Nat.cast_nonneg m) * realUnitBallVolume k hk.le *
          (K : ℝ≥0∞) ^ m / (2 : ℝ≥0∞) ^ ((m : ℝ) + k) * ediam (C l ∩ E) ^ ((m : ℝ) + k) := by
          refine ENNReal.tsum_le_tsum fun l ↦ ?_
          rw [lintegral_indicator_const isClosed_closure.measurableSet, ← hexp]
          gcongr
          exact volume_closure_image_le_of_lipschitzOn m (C l ∩ E) f (hf.mono inter_subset_right)
      _ = realUnitBallVolume (m : ℝ) (Nat.cast_nonneg m) * realUnitBallVolume k hk.le *
          (K : ℝ≥0∞) ^ m / (2 : ℝ≥0∞) ^ ((m : ℝ) + k) *
          ∑' l, ediam (C l ∩ E) ^ ((m : ℝ) + k) := ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr

private theorem eilenberg_liminf_majorant
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] {ν : Measure Y} (d : ℝ) (c : ℝ≥0∞)
    (F : Y → Set X) (r : ℕ → ℝ≥0∞) (g : ℕ → Y → ℝ≥0∞) (b : ℕ → ℝ≥0∞) (L : ℝ≥0∞)
    (hr : Tendsto r atTop (𝓝 0)) (hg : ∀ i, Measurable (g i))
    (hcov : ∀ (i : ℕ) (y : Y), c * (⨅ (t : ℕ → Set X) (_ : F y ⊆ ⋃ n, t n)
      (_ : ∀ n, ediam (t n) ≤ r i), ∑' n, ⨆ (_ : (t n).Nonempty), ediam (t n) ^ d) ≤ g i y)
    (hint : ∀ i, ∫⁻ y, g i y ∂ν ≤ b i) (hb : Tendsto b atTop (𝓝 L)) :
    ∃ G : Y → ℝ≥0∞, Measurable G ∧ (∀ y, c * μH[d] (F y) ≤ G y) ∧ ∫⁻ y, G y ∂ν ≤ L := by
  refine ⟨fun y ↦ liminf (fun i ↦ g i y) atTop, Measurable.liminf hg, fun y ↦ ?_, ?_⟩
  · rw [Measure.hausdorffMeasure_apply, ENNReal.mul_iSup]
    refine iSup_le fun R ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hR ↦ le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hr.eventually_le_const hR] with i hi
    refine le_trans ?_ (hcov i y)
    gcongr c * ?_
    exact le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun htr ↦
      iInf₂_le_of_le t ht (iInf_le_of_le (fun n ↦ (htr n).trans hi) le_rfl)
  · calc ∫⁻ y, liminf (fun i ↦ g i y) atTop ∂ν
        ≤ liminf (fun i ↦ ∫⁻ y, g i y ∂ν) atTop := lintegral_liminf_le hg
      _ ≤ liminf b atTop := liminf_le_liminf (Eventually.of_forall hint)
      _ = L := hb.liminf_eq

private theorem hausdorffMeasure_compact_eq_iSup_open_content
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℝ} (hk : 0 < k) {F : Set X} (hF : IsCompact F) :
    μH[k] F = ⨆ n : ℕ, ⨅ (I : Finset ℕ) (O : ℕ → Set X)
      (_ : ∀ i ∈ I, IsOpen (O i) ∧ ediam (O i) < ((n : ℝ≥0∞) + 1)⁻¹)
      (_ : F ⊆ ⋃ i ∈ I, O i), ∑ i ∈ I, ediam (O i) ^ k := by
  have hmono : ∀ r r' : ℝ≥0∞, r ≤ r' →
      (⨅ (t : ℕ → Set X) (_ : F ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r'),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ k) ≤
      ⨅ (t : ℕ → Set X) (_ : F ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ k := fun r r' h =>
    iInf_mono fun t => iInf_mono fun _ => iInf_mono' fun ht => ⟨fun n => (ht n).trans h, le_rfl⟩
  have hpre_le : ∀ δ : ℝ≥0∞,
      (⨅ (t : ℕ → Set X) (_ : F ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ δ),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ k) ≤
      ⨅ (I : Finset ℕ) (O : ℕ → Set X) (_ : ∀ i ∈ I, IsOpen (O i) ∧ ediam (O i) < δ)
        (_ : F ⊆ ⋃ i ∈ I, O i), ∑ i ∈ I, ediam (O i) ^ k := by
    intro δ
    refine le_iInf fun I => le_iInf fun O => le_iInf fun hO => le_iInf fun hcov => ?_
    set t : ℕ → Set X := fun n => if n ∈ I then O n else ∅
    have htcov : F ⊆ ⋃ n, t n := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
      exact mem_iUnion.2 ⟨i, by simp [t, hi, hxi]⟩
    have htdiam : ∀ n, ediam (t n) ≤ δ := by
      intro n
      by_cases hn : n ∈ I
      · simpa only [t, hn, ite_true] using (hO n hn).2.le
      · simp [t, hn]
    calc _ ≤ ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ k :=
          iInf_le_of_le t (iInf_le_of_le htcov (iInf_le_of_le htdiam le_rfl))
      _ = ∑ n ∈ I, ⨆ _ : (t n).Nonempty, ediam (t n) ^ k :=
          tsum_eq_sum fun n hn => by simp [t, hn]
      _ ≤ ∑ n ∈ I, ediam (O n) ^ k :=
          Finset.sum_le_sum fun n hn => iSup_le fun _ => by simp [t, hn]
  have hle_pre : ∀ δ : ℝ≥0∞, 0 < δ → δ ≠ ∞ →
      (⨅ (I : Finset ℕ) (O : ℕ → Set X) (_ : ∀ i ∈ I, IsOpen (O i) ∧ ediam (O i) < δ)
        (_ : F ⊆ ⋃ i ∈ I, O i), ∑ i ∈ I, ediam (O i) ^ k) ≤
      ⨅ (t : ℕ → Set X) (_ : F ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ δ / 2),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ k := by
    intro δ hδpos hδ
    have hδ2 : δ / 2 ≠ ∞ := ENNReal.div_ne_top hδ two_ne_zero
    have hδ2pos : 0 < δ / 2 := ENNReal.half_pos hδpos.ne'
    refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt => ?_
    have hε2 : (ε : ℝ≥0∞) / 2 ≠ 0 := (ENNReal.half_pos (by exact_mod_cast hε.ne')).ne'
    obtain ⟨C, hCcov, hCdiam, hCsum⟩ : ∃ C : ℕ → Set X, F ⊆ ⋃ n, C n ∧
        (∀ n, ediam (C n) ≤ δ / 2) ∧
        ∑' n, ⨆ _ : (C n).Nonempty, ediam (C n) ^ k <
          (⨅ (t : ℕ → Set X) (_ : F ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ δ / 2),
            ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ k) + ε / 2 := by
      have := ENNReal.lt_add_right hlt.ne hε2
      simpa only [iInf_lt_iff, exists_prop] using this
    obtain ⟨e, he0, hesum⟩ := ENNReal.exists_pos_sum_of_countable' hε2 ℕ
    have hη : ∀ n, ∃ η : ℝ≥0, 0 < η ∧ 2 * (η : ℝ≥0∞) < δ / 2 ∧
        (ediam (C n) + 2 * η) ^ k < ediam (C n) ^ k + e n := by
      intro n
      have hfin : ediam (C n) ^ k ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg hk.le (ne_top_of_le_ne_top hδ2 (hCdiam n))
      have hc1 : Continuous fun η : ℝ≥0 => 2 * (η : ℝ≥0∞) :=
        (ENNReal.continuous_const_mul (by norm_num)).comp ENNReal.continuous_coe
      have hc2 : Continuous fun η : ℝ≥0 => (ediam (C n) + 2 * (η : ℝ≥0∞)) ^ k :=
        ENNReal.continuous_rpow_const.comp (continuous_const.add hc1)
      have h1 : ∀ᶠ η : ℝ≥0 in 𝓝 0, 2 * (η : ℝ≥0∞) < δ / 2 :=
        (hc1.tendsto 0).eventually_lt_const (by simpa using hδ2pos)
      have h2 : ∀ᶠ η : ℝ≥0 in 𝓝 0, (ediam (C n) + 2 * (η : ℝ≥0∞)) ^ k < ediam (C n) ^ k + e n :=
        (hc2.tendsto 0).eventually_lt_const
          (by simpa using ENNReal.lt_add_right hfin (he0 n).ne')
      obtain ⟨η, ⟨hη1, hη2⟩, hη0⟩ :=
        (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
          (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ≥0)) (a := 0))).exists
      exact ⟨η, hη0, hη1, hη2⟩
    choose η hη0 hη1 hη2 using hη
    set O : ℕ → Set X := fun n => thickening (η n : ℝ) (C n)
    have hOdiam : ∀ n, ediam (O n) < δ := fun n =>
      calc ediam (O n) ≤ ediam (C n) + 2 * η n := ediam_thickening_le _
        _ ≤ δ / 2 + 2 * η n := add_le_add (hCdiam n) le_rfl
        _ < δ / 2 + δ / 2 := ENNReal.add_lt_add_left hδ2 (hη1 n)
        _ = δ := ENNReal.add_halves δ
    have hcost : ∀ n, ediam (O n) ^ k ≤ (⨆ _ : (C n).Nonempty, ediam (C n) ^ k) + e n := by
      intro n
      rcases (C n).eq_empty_or_nonempty with hC | hC
      · simp [O, hC, ENNReal.zero_rpow_of_pos hk]
      · rw [iSup_pos hC]
        calc ediam (O n) ^ k ≤ (ediam (C n) + 2 * η n) ^ k :=
              ENNReal.rpow_le_rpow (ediam_thickening_le _) hk.le
          _ ≤ ediam (C n) ^ k + e n := (hη2 n).le
    obtain ⟨I, hI⟩ := hF.elim_finite_subcover O (fun n => isOpen_thickening)
      (hCcov.trans (iUnion_mono fun n =>
        self_subset_thickening (by exact_mod_cast hη0 n) (C n)))
    calc (⨅ (I : Finset ℕ) (O : ℕ → Set X) (_ : ∀ i ∈ I, IsOpen (O i) ∧ ediam (O i) < δ)
          (_ : F ⊆ ⋃ i ∈ I, O i), ∑ i ∈ I, ediam (O i) ^ k)
        ≤ ∑ i ∈ I, ediam (O i) ^ k :=
          iInf_le_of_le I (iInf_le_of_le O (iInf_le_of_le
            (fun i _ => ⟨isOpen_thickening, hOdiam i⟩) (iInf_le_of_le hI le_rfl)))
      _ ≤ ∑ i ∈ I, ((⨆ _ : (C i).Nonempty, ediam (C i) ^ k) + e i) :=
          Finset.sum_le_sum fun i _ => hcost i
      _ ≤ ∑' i, ((⨆ _ : (C i).Nonempty, ediam (C i) ^ k) + e i) := ENNReal.sum_le_tsum I
      _ = (∑' i, ⨆ _ : (C i).Nonempty, ediam (C i) ^ k) + ∑' i, e i := ENNReal.tsum_add
      _ ≤ ((⨅ (t : ℕ → Set X) (_ : F ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ δ / 2),
            ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ k) + ε / 2) + ε / 2 :=
          add_le_add hCsum.le hesum.le
      _ = _ := by rw [add_assoc, ENNReal.add_halves]
  rw [Measure.hausdorffMeasure_apply]
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hr.ne'
    have hnr : ((n : ℝ≥0∞) + 1)⁻¹ ≤ r := (ENNReal.inv_le_inv' le_self_add).trans hn.le
    exact (hmono _ _ hnr).trans ((hpre_le _).trans (le_iSup (fun m : ℕ =>
      ⨅ (I : Finset ℕ) (O : ℕ → Set X)
        (_ : ∀ i ∈ I, IsOpen (O i) ∧ ediam (O i) < ((m : ℝ≥0∞) + 1)⁻¹)
        (_ : F ⊆ ⋃ i ∈ I, O i), ∑ i ∈ I, ediam (O i) ^ k) n))
  · refine iSup_le fun n => ?_
    have hpos : 0 < ((n : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.2 (by simp)
    have hne : ((n : ℝ≥0∞) + 1)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by simp)
    exact (hle_pre _ hpos hne).trans
      (le_iSup₂_of_le (((n : ℝ≥0∞) + 1)⁻¹ / 2) (ENNReal.half_pos hpos.ne') le_rfl)

private theorem upperSemicontinuous_fiber_open_content
    {X : Type*} [MetricSpace X] (m : ℕ) (k : ℝ) (δ : ℝ≥0∞)
    {Q : Set X} {f : X → EuclideanSpace ℝ (Fin m)} (hQ : IsCompact Q) (hf : ContinuousOn f Q) :
    UpperSemicontinuous (fun y : EuclideanSpace ℝ (Fin m) ↦
      ⨅ (I : Finset ℕ) (O : ℕ → Set X) (_ : ∀ i ∈ I, IsOpen (O i) ∧ ediam (O i) < δ)
        (_ : Q ∩ f ⁻¹' {y} ⊆ ⋃ i ∈ I, O i), ∑ i ∈ I, ediam (O i) ^ k) := by
  intro y₀ t ht
  simp only [iInf_lt_iff] at ht
  obtain ⟨I, O, hO, hcov, hS⟩ := ht
  have hW : IsOpen (⋃ i ∈ I, O i) := isOpen_biUnion fun i hi ↦ (hO i hi).1
  have hK : IsClosed (f '' (Q \ ⋃ i ∈ I, O i)) :=
    ((hQ.diff hW).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  have hy₀ : y₀ ∈ (f '' (Q \ ⋃ i ∈ I, O i))ᶜ := by
    rintro ⟨x, ⟨hxQ, hxW⟩, rfl⟩
    exact hxW (hcov ⟨hxQ, rfl⟩)
  filter_upwards [hK.isOpen_compl.mem_nhds hy₀] with y hy
  have hcov' : Q ∩ f ⁻¹' {y} ⊆ ⋃ i ∈ I, O i := fun x ⟨hxQ, hxy⟩ ↦
    by_contra fun hxW ↦ hy ⟨x, ⟨hxQ, hxW⟩, hxy⟩
  exact lt_of_le_of_lt (iInf_le_of_le I <| iInf_le_of_le O <| iInf_le_of_le hO <|
    iInf_le_of_le hcov' le_rfl) hS

theorem measurable_normalizedHausdorffMeasureReal_fiber_of_isCompact
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : ℕ) {k : ℝ} (hk : 0 < k) {Q : Set X} {f : X → EuclideanSpace ℝ (Fin m)}
    (hQ : IsCompact Q) (hf : ContinuousOn f Q) :
    Measurable (fun y ↦ normalizedHausdorffMeasureReal k hk.le (Q ∩ f ⁻¹' {y})) := by
  have hfib (y : EuclideanSpace ℝ (Fin m)) : IsCompact (Q ∩ f ⁻¹' {y}) :=
    hQ.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hQ.isClosed isClosed_singleton)
      inter_subset_left
  have hμ : Measurable fun y : EuclideanSpace ℝ (Fin m) ↦ μH[k] (Q ∩ f ⁻¹' {y}) := by
    simp_rw [fun y ↦ hausdorffMeasure_compact_eq_iSup_open_content hk (hfib y)]
    exact Measurable.iSup fun n ↦
      (upperSemicontinuous_fiber_open_content m k _ hQ hf).measurable
  simp only [normalizedHausdorffMeasureReal, Measure.smul_apply, smul_eq_mul]
  exact hμ.const_mul _

private theorem exists_compact_exhaustion_nullMeasurable
    {X : Type*} [MetricSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) {A : Set X} (hA : NullMeasurableSet A μ) (hAfin : μ A < ⊤) :
    ∃ Q : ℕ → Set X, (∀ j, IsCompact (Q j)) ∧ (∀ j, Q j ⊆ A) ∧ Monotone Q ∧
      μ (A \ ⋃ j, Q j) = 0 := by
  obtain ⟨B, hBA, hB, hBae⟩ := hA.exists_measurable_subset_ae_eq
  have : IsFiniteMeasure (μ.restrict B) :=
    isFiniteMeasure_restrict.2 ((measure_mono hBA).trans_lt hAfin).ne
  have hK (j : ℕ) : ∃ K, K ⊆ B ∧ IsCompact K ∧ μ.restrict B (B \ K) < (j : ℝ≥0∞)⁻¹ :=
    hB.exists_isCompact_sdiff_lt (measure_ne_top _ _)
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top j))
  choose K hKB hKc hKlt using hK
  refine ⟨accumulate K, isCompact_accumulate hKc,
    fun j ↦ (accumulate_subset_iUnion j).trans ((iUnion_subset hKB).trans hBA),
    monotone_accumulate, ?_⟩
  have hnull : μ (B \ ⋃ j, K j) = 0 := by
    by_contra h
    obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt h
    have hle : μ (B \ ⋃ j, K j) ≤ μ.restrict B (B \ K j) := by
      rw [Measure.restrict_eq_self μ sdiff_subset]
      exact measure_mono (sdiff_subset_sdiff_right (subset_iUnion K j))
    exact lt_asymm hj (hle.trans_lt (hKlt j))
  rw [iUnion_accumulate]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (ae_eq_set.1 hBae).2 hnull)
  by_cases hxB : x ∈ B
  exacts [Or.inr ⟨hxB, hx.2⟩, Or.inl ⟨hx.1, hxB⟩]

private theorem eilenberg_covering_majorant
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : ℕ) {k : ℝ} (E : Set X) (f : X → EuclideanSpace ℝ (Fin m)) {K : ℝ≥0}
    (hk : 0 < k)
    (hE : normalizedHausdorffMeasureReal ((m : ℝ) + k)
      (add_nonneg (Nat.cast_nonneg m) hk.le) E < ⊤)
    (hf : LipschitzOnWith K f E) :
    ∃ G : EuclideanSpace ℝ (Fin m) → ℝ≥0∞, Measurable G ∧
      (∀ y, normalizedHausdorffMeasureReal k hk.le (E ∩ f ⁻¹' {y}) ≤ G y) ∧
      ∫⁻ y, G y ∂volume ≤
        realUnitBallVolume (m : ℝ) (Nat.cast_nonneg m) * realUnitBallVolume k hk.le /
          realUnitBallVolume ((m : ℝ) + k) (add_nonneg (Nat.cast_nonneg m) hk.le) *
          (K : ℝ≥0∞) ^ m *
          normalizedHausdorffMeasureReal ((m : ℝ) + k)
            (add_nonneg (Nat.cast_nonneg m) hk.le) E := by
  have hs : (0 : ℝ) ≤ m + k := add_nonneg (Nat.cast_nonneg m) hk.le
  have hnorm (s : ℝ) (hs' : 0 ≤ s) (S : Set X) : normalizedHausdorffMeasureReal s hs' S =
      realUnitBallVolume s hs' / 2 ^ s * μH[s] S := by
    rw [normalizedHausdorffMeasureReal, Measure.smul_apply, smul_eq_mul]
  have hω₀ : realUnitBallVolume (m + k) hs ≠ 0 := (realUnitBallVolume_pos hs).ne'
  have hω : realUnitBallVolume (m + k) hs ≠ ⊤ := realUnitBallVolume_ne_top _ hs
  have h2₀ : (2 : ℝ≥0∞) ^ ((m : ℝ) + k) ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have h2 : (2 : ℝ≥0∞) ^ ((m : ℝ) + k) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs (by norm_num)
  have hM : μH[(m : ℝ) + k] E < ⊤ := by
    rw [hnorm] at hE
    exact ENNReal.lt_top_of_mul_ne_top_right hE.ne (ENNReal.div_pos hω₀ h2).ne'
  set δ : ℕ → ℝ≥0∞ := fun i ↦ ((i : ℝ≥0∞) + 1)⁻¹ with hδ_def
  have hδ₀ (i : ℕ) : 0 < δ i :=
    ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top i, ENNReal.one_ne_top⟩)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    rw [hδ_def]
    simpa using (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
  choose g hg hgle hgint using fun i ↦ eilenberg_fixed_scale_majorant m E
    f (δ i) (δ i) hk hM hf (hδ₀ i) (hδ₀ i)
  set a := realUnitBallVolume (m : ℝ) (Nat.cast_nonneg m) * realUnitBallVolume k hk.le *
    (K : ℝ≥0∞) ^ m / (2 : ℝ≥0∞) ^ ((m : ℝ) + k) with ha_def
  have ha : a ≠ ⊤ := ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (realUnitBallVolume_ne_top _ (Nat.cast_nonneg m)) (realUnitBallVolume_ne_top _ hk.le))
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)) h2₀
  have hb : Tendsto (fun i ↦ a * (μH[(m : ℝ) + k] E + δ i)) atTop
      (𝓝 (a * μH[(m : ℝ) + k] E)) := by
    simpa using ENNReal.Tendsto.const_mul (hδ.const_add (μH[(m : ℝ) + k] E)) (Or.inr ha)
  obtain ⟨G, hG, hGle, hGint⟩ := eilenberg_liminf_majorant k
    (realUnitBallVolume k hk.le / 2 ^ k) (fun y ↦ E ∩ f ⁻¹' {y}) δ g
    (fun i ↦ a * (μH[(m : ℝ) + k] E + δ i)) (a * μH[(m : ℝ) + k] E) hδ hg hgle hgint hb
  refine ⟨G, hG, fun y ↦ (hnorm k hk.le _).trans_le (hGle y), hGint.trans_eq ?_⟩
  rw [hnorm, ha_def]
  calc _ = realUnitBallVolume (m : ℝ) (Nat.cast_nonneg m) * realUnitBallVolume k hk.le *
        (K : ℝ≥0∞) ^ m / (2 : ℝ≥0∞) ^ ((m : ℝ) + k) * μH[(m : ℝ) + k] E *
        ((realUnitBallVolume (m + k) hs)⁻¹ * realUnitBallVolume (m + k) hs) := by
        rw [ENNReal.inv_mul_cancel hω₀ hω, mul_one]
    _ = _ := by
        simp only [div_eq_mul_inv]
        ring

theorem aemeasurable_normalizedHausdorffMeasureReal_fiber
    {X : Type*} [MetricSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : ℕ) {k : ℝ} {A : Set X} {f : X → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    (_hm : 1 ≤ m) (hk : 0 < k)
    (hA : NullMeasurableSet A
      (normalizedHausdorffMeasureReal ((m : ℝ) + k) (add_nonneg (Nat.cast_nonneg m) hk.le)))
    (hAfin : normalizedHausdorffMeasureReal ((m : ℝ) + k)
      (add_nonneg (Nat.cast_nonneg m) hk.le) A < ⊤)
    (hf : LipschitzOnWith K f A) :
    AEMeasurable (fun y ↦ normalizedHausdorffMeasureReal k hk.le (A ∩ f ⁻¹' {y})) volume := by
  obtain ⟨Q, hQc, hQA, hQmono, hN⟩ := exists_compact_exhaustion_nullMeasurable
    (normalizedHausdorffMeasureReal ((m : ℝ) + k) (add_nonneg (Nat.cast_nonneg m) hk.le)) hA hAfin
  obtain ⟨G₀, hG₀, hG₀le, hG₀int⟩ := eilenberg_covering_majorant m
    (A \ ⋃ j, Q j) f hk (hN.trans_lt ENNReal.zero_lt_top) (hf.mono sdiff_subset)
  rw [hN, mul_zero, nonpos_iff_eq_zero, lintegral_eq_zero_iff hG₀] at hG₀int
  have hmeas : Measurable fun y ↦
      normalizedHausdorffMeasureReal k hk.le ((⋃ j, Q j) ∩ f ⁻¹' {y}) := by
    have hsup : (fun y ↦ normalizedHausdorffMeasureReal k hk.le ((⋃ j, Q j) ∩ f ⁻¹' {y})) =
        fun y ↦ ⨆ j, normalizedHausdorffMeasureReal k hk.le (Q j ∩ f ⁻¹' {y}) := by
      funext y
      rw [iUnion_inter]
      exact Monotone.measure_iUnion fun i j hij ↦ inter_subset_inter_left _ (hQmono hij)
    rw [hsup]
    exact Measurable.iSup fun j ↦
      measurable_normalizedHausdorffMeasureReal_fiber_of_isCompact m hk (hQc j)
        (hf.mono (hQA j)).continuousOn
  have hae : (fun y ↦ normalizedHausdorffMeasureReal k hk.le ((⋃ j, Q j) ∩ f ⁻¹' {y})) =ᵐ[volume]
      fun y ↦ normalizedHausdorffMeasureReal k hk.le (A ∩ f ⁻¹' {y}) := by
    filter_upwards [hG₀int] with y hy
    refine le_antisymm (measure_mono (inter_subset_inter_left _ (iUnion_subset hQA))) ?_
    calc normalizedHausdorffMeasureReal k hk.le (A ∩ f ⁻¹' {y})
        ≤ normalizedHausdorffMeasureReal k hk.le ((⋃ j, Q j) ∩ f ⁻¹' {y}) +
            normalizedHausdorffMeasureReal k hk.le ((A \ ⋃ j, Q j) ∩ f ⁻¹' {y}) := by
          refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
          by_cases hxQ : x ∈ ⋃ j, Q j
          exacts [Or.inl ⟨hxQ, hx.2⟩, Or.inr ⟨⟨hx.1, hxQ⟩, hx.2⟩]
      _ = normalizedHausdorffMeasureReal k hk.le ((⋃ j, Q j) ∩ f ⁻¹' {y}) := by
          rw [nonpos_iff_eq_zero.1 ((hG₀le y).trans_eq hy), add_zero]
  exact hmeas.aemeasurable.congr hae

theorem eilenberg_inequality
    {X : Type*} [MetricSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : ℕ) {k : ℝ} {A : Set X} {f : X → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    (_hm : 1 ≤ m) (hk : 0 < k)
    (hAfin : normalizedHausdorffMeasureReal ((m : ℝ) + k)
      (add_nonneg (Nat.cast_nonneg m) hk.le) A < ⊤)
    (hf : LipschitzOnWith K f A) :
    ∫⁻ y, normalizedHausdorffMeasureReal k hk.le (A ∩ f ⁻¹' {y}) ∂volume ≤
      realUnitBallVolume (m : ℝ) (Nat.cast_nonneg m) * realUnitBallVolume k hk.le /
        realUnitBallVolume ((m : ℝ) + k) (add_nonneg (Nat.cast_nonneg m) hk.le) *
        (K : ℝ≥0∞) ^ m *
        normalizedHausdorffMeasureReal ((m : ℝ) + k)
          (add_nonneg (Nat.cast_nonneg m) hk.le) A := by
  obtain ⟨G, -, hGle, hGint⟩ := eilenberg_covering_majorant m A f hk hAfin hf
  exact (lintegral_mono hGle).trans hGint

end DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure
