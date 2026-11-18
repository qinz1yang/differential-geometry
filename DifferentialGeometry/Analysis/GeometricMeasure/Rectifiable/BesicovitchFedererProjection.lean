/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Regular
public import DifferentialGeometry.Analysis.GeometricMeasure.Density.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Density.HausdorffComparison
public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.AreaNormalization
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.Basic

@[expose] public section

open Filter Function MeasureTheory Module Set Metric
open scoped ENNReal NNReal Topology
open DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure
open DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz

namespace DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

noncomputable section

theorem locally_lipschitz_image_inner_compact_approx
    (P : ℕ) (mu : Measure (EuclideanSpace ℝ (Fin P))) (A : Set (EuclideanSpace ℝ (Fin P)))
    (hA : NullMeasurableSet A mu) (hsigma : SigmaFinite (mu.restrict A)) :
    ∃ C : ℕ → Set (EuclideanSpace ℝ (Fin P)),
      (∀ k, IsCompact (C k)) ∧ (∀ k, C k ⊆ A) ∧ mu (A \ ⋃ k, C k) = 0 := by
  obtain ⟨A', hA'A, hA'm, hA'ae⟩ := hA.exists_measurable_subset_ae_eq
  have hAA' : mu (A \ A') = 0 := (ae_eq_set.1 hA'ae).2
  set S := spanningSets (mu.restrict A) with hS
  set B : ℕ → Set (EuclideanSpace ℝ (Fin P)) := fun m ↦ A' ∩ S m
  have hBA : ∀ m, B m ⊆ A := fun m ↦ inter_subset_left.trans hA'A
  have hBm : ∀ m, MeasurableSet (B m) := fun m ↦ hA'm.inter (measurableSet_spanningSets _ m)
  have hBfin : ∀ m, mu (B m) ≠ ∞ := by
    intro m
    have h : mu.restrict A (B m) = mu (B m) := by
      rw [Measure.restrict_apply (hBm m), inter_eq_left.2 (hBA m)]
    rw [← h]
    exact ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top _ m)).ne
  have hK : ∀ m j : ℕ, ∃ K, K ⊆ B m ∧ IsCompact K ∧ mu (B m \ K) < ((j : ℝ≥0∞) + 1)⁻¹ := by
    intro m j
    have : IsFiniteMeasure (mu.restrict (B m)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hBfin m).lt_top⟩
    have : (mu.restrict (B m)).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    obtain ⟨K, hKB, hKc, hKlt⟩ := (hBm m).exists_isCompact_sdiff_lt (μ := mu.restrict (B m))
      (measure_ne_top _ _) (ε := ((j : ℝ≥0∞) + 1)⁻¹) (by simp)
    refine ⟨K, hKB, hKc, ?_⟩
    rwa [Measure.restrict_apply ((hBm m).diff hKc.measurableSet),
      inter_eq_left.2 sdiff_subset] at hKlt
  choose K hKB hKc hKlt using hK
  have hnull : ∀ m, mu (B m \ ⋃ j, K m j) = 0 := by
    intro m
    by_contra h
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h
    have h1 : mu (B m \ ⋃ j, K m j) < ((n : ℝ≥0∞) + 1)⁻¹ :=
      (measure_mono (sdiff_subset_sdiff_right (subset_iUnion _ n))).trans_lt (hKlt m n)
    have h2 : ((n : ℝ≥0∞) + 1)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
    exact lt_irrefl _ ((h1.trans_le h2).trans hn)
  refine ⟨fun k ↦ K (Nat.unpair k).1 (Nat.unpair k).2, fun k ↦ hKc _ _,
    fun k ↦ (hKB _ _).trans (hBA _), measure_mono_null ?_
      (measure_union_null hAA' (measure_iUnion_null hnull))⟩
  rintro x ⟨hxA, hxC⟩
  by_cases hx : x ∈ A'
  · have hxS : x ∈ ⋃ m, S m := by rw [hS, iUnion_spanningSets]; exact mem_univ x
    obtain ⟨m, hm⟩ := mem_iUnion.1 hxS
    refine Or.inr (mem_iUnion.2 ⟨m, ⟨hx, hm⟩, fun hxK ↦ hxC ?_⟩)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxK
    exact mem_iUnion.2 ⟨Nat.pair m j, by simpa only [Nat.unpair_pair] using hj⟩
  · exact Or.inl ⟨hxA, hx⟩

theorem density_comparison
    (P n : ℕ) (nu : Measure (EuclideanSpace ℝ (Fin P)))
    (A V : Set (EuclideanSpace ℝ (Fin P))) (t : ℝ≥0∞)
    (hV : IsOpen V) (hAV : A ⊆ V)
    (hden : ∀ x ∈ A, t ≤ dimensionalUpperDensity nu.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x) :
    t * (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) A ≤ nu V := by
  have hE : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) A =
      hausdorffOuterMeasure (X := EuclideanSpace ℝ (Fin P)) (n : ℝ) (Nat.cast_nonneg n) A := by
    rw [← normalizedHausdorffMeasureReal_nat_eq_euclideanHausdorffMeasure
      (X := EuclideanSpace ℝ (Fin P)) n]
    change (normalizedHausdorffMeasureReal (X := EuclideanSpace ℝ (Fin P)) (n : ℝ)
      (Nat.cast_nonneg n)).toOuterMeasure A = _
    rw [normalizedHausdorffMeasureReal_toOuterMeasure (Nat.cast_nonneg n)]
  rw [hE]
  refine mul_hausdorffOuterMeasure_le_of_le_dimensionalUpperDensity nu.toOuterMeasure
    (fun s hs ↦ (OuterMeasure.isCaratheodory_iff nu.toOuterMeasure).mpr fun t ↦ by
      simpa only [Measure.coe_toOuterMeasure] using
        (measure_inter_add_sdiff t
          ((BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin P))).symm ▸ hs)).symm)
    (Nat.cast_nonneg n) A V t fun x hx ↦ ?_
  rw [← univ_inter V, dimensionalUpperDensity_inter_of_mem_nhds nu.toOuterMeasure (n : ℝ)
    (Nat.cast_nonneg n) univ V x (hV.mem_nhds (hAV hx))]
  exact hden x hx

private theorem bf_infinite_fibre_null
    (N m : ℕ) (E : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (m + 1))) (K : ℝ≥0)
    (hE : MeasurableSet E) (hEfin : (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) E < ∞)
    (hf : LipschitzWith K f) :
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
      {y : EuclideanSpace ℝ (Fin (m + 1)) | (E ∩ f ⁻¹' {y}).Infinite} = 0 := by
  have hvol : (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin (m + 1)))) = volume := by
    simpa only [finrank_euclideanSpace_fin] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume
        (V := EuclideanSpace ℝ (Fin (m + 1))))
  have himage : ∀ S : Set (EuclideanSpace ℝ (Fin N)),
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) (f '' S) ≤
        (K : ℝ≥0∞) ^ (m + 1) * μHE[m + 1] S := by
    intro S
    have h := (hf.lipschitzOnWith (s := S)).euclideanHausdorffMeasure_image_le (m + 1)
    rwa [hvol] at h
  set g : ℕ → EuclideanSpace ℝ (Fin N) → (Fin N → ℤ) :=
    fun i x j ↦ ⌊(2 : ℝ) ^ i * x j⌋ with hg
  have hQm : ∀ i z, MeasurableSet (g i ⁻¹' {z}) := by
    intro i z
    have hQ : g i ⁻¹' {z} =
        ⋂ j, (fun x : EuclideanSpace ℝ (Fin N) ↦ (2 : ℝ) ^ i * x j) ⁻¹'
          Ico (z j : ℝ) (z j + 1) := by
      ext x
      simp [hg, funext_iff, Int.floor_eq_iff]
    rw [hQ]
    exact MeasurableSet.iInter fun j ↦
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin N) ↦ (2 : ℝ) ^ i * x j)
        measurableSet_Ico
  have hsep : ∀ x x' : EuclideanSpace ℝ (Fin N), x ≠ x' → ∀ᶠ i in atTop, g i x ≠ g i x' := by
    intro x x' hne
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ x' j :=
      not_forall.1 fun h ↦ hne (by ext j; exact h j)
    have hc : 0 < |x j - x' j| := abs_pos.2 (sub_ne_zero.2 hj)
    filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const
      hc).eventually_ge_atTop 1] with i hi heq
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun heq j)
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ i)] at h1
    linarith
  have hsplit : ∀ i, ∑' z, (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (E ∩ g i ⁻¹' {z}) =
      μHE[m + 1] E := by
    intro i
    have hdisj : Pairwise (Function.onFun Disjoint fun z ↦ E ∩ g i ⁻¹' {z}) := by
      intro z z' hzz'
      refine Set.disjoint_left.2 fun x hx hx' ↦ hzz' ?_
      exact (show g i x = z from hx.2).symm.trans hx'.2
    have hU : (⋃ z, E ∩ g i ⁻¹' {z}) = E := by
      ext x
      simp
    rw [← measure_iUnion hdisj fun z ↦ hE.inter (hQm i z), hU]
  set B : ℕ → (Fin N → ℤ) → Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    fun i z ↦ toMeasurable volume (f '' (E ∩ g i ⁻¹' {z})) with hB
  have hBm : ∀ i z, MeasurableSet (B i z) := fun i z ↦ measurableSet_toMeasurable _ _
  set n : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ :=
    fun i y ↦ ∑' z, (B i z).indicator 1 y
  have hnm : ∀ i, Measurable (n i) := fun i ↦
    Measurable.tsum fun z ↦ measurable_one.indicator (hBm i z)
  set C : ℝ≥0∞ := (K : ℝ≥0∞) ^ (m + 1) * μHE[m + 1] E
  have hCfin : C < ∞ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hEfin
  have hint : ∀ i, ∫⁻ y, n i y ≤ C := by
    intro i
    calc ∫⁻ y, n i y = ∑' z, ∫⁻ y, (B i z).indicator 1 y :=
          lintegral_tsum fun z ↦ (measurable_one.indicator (hBm i z)).aemeasurable
      _ = ∑' z, volume (f '' (E ∩ g i ⁻¹' {z})) := by
          congr 1; ext z; rw [lintegral_indicator_one (hBm i z), hB, measure_toMeasurable]
      _ ≤ ∑' z, (K : ℝ≥0∞) ^ (m + 1) * μHE[m + 1] (E ∩ g i ⁻¹' {z}) :=
          ENNReal.tsum_le_tsum fun z ↦ himage _
      _ = C := by rw [ENNReal.tsum_mul_left, hsplit i]
  have hlarge : ∀ y ∈ {y : EuclideanSpace ℝ (Fin (m + 1)) | (E ∩ f ⁻¹' {y}).Infinite}, ∀ M : ℕ,
      ∀ᶠ i in atTop, (M : ℝ≥0∞) ≤ n i y := by
    intro y hy M
    obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hy M
    have hev : ∀ᶠ i in atTop, ∀ p ∈ T ×ˢ T, p.1 ≠ p.2 → g i p.1 ≠ g i p.2 := by
      refine (eventually_all_finset (T ×ˢ T)).2 fun p _ ↦ ?_
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun i h ↦ absurd hp h
      · exact (hsep p.1 p.2 hp).mono fun i hi _ ↦ hi
    filter_upwards [hev] with i hi
    have hinj : InjOn (g i) T := by
      intro x hx x' hx' hxx'
      by_contra hne
      exact hi (x, x') (Finset.mem_product.2 ⟨hx, hx'⟩) hne hxx'
    calc (M : ℝ≥0∞) = ∑ z ∈ T.image (g i), (1 : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_image_of_injOn hinj, hTcard, nsmul_one]
      _ = ∑ z ∈ T.image (g i), (B i z).indicator 1 y := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.1 hz
          have hxE : x ∈ E ∩ f ⁻¹' {y} := hTsub (Finset.mem_coe.2 hxT)
          have hyB : y ∈ B i (g i x) := subset_toMeasurable _ _ ⟨x, ⟨hxE.1, rfl⟩, hxE.2⟩
          rw [indicator_of_mem hyB]
          rfl
      _ ≤ n i y := ENNReal.sum_le_tsum _
  set F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ := fun y ↦ liminf (fun i ↦ n i y) atTop
  have hFm : Measurable F := Measurable.liminf hnm
  have hFint : ∫⁻ y, F y ≤ C :=
    (lintegral_liminf_le hnm).trans (liminf_le_of_frequently_le' (Frequently.of_forall hint))
  have hFae : ∀ᵐ y, F y < ∞ := ae_lt_top hFm (hFint.trans_lt hCfin).ne
  refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 hFae)
  have hFy : F y = ∞ := by
    refine top_unique ?_
    rw [← ENNReal.iSup_natCast]
    exact iSup_le fun M ↦ le_liminf_of_le (by isBoundedDefault) (hlarge y hy M)
  simp [hFy]

private theorem bf_cone_density
    (N m : ℕ) (E : Set (EuclideanSpace ℝ (Fin N)))
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin N)) (delta : ℝ)
    (hE : PurelyUnrectifiable (m + 1) E) (hdelta : 0 < delta) :
    (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N)))
      {a | a ∈ E ∧ ∀ eta : ℝ, 0 < eta → ∃ s ∈ Ioo (0 : ℝ) 1,
        ∀ r ∈ Ioo (0 : ℝ) delta,
          (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N)))
            (E ∩ {x | dist x a < r ∧
              ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (x - a)) :
                EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖x - a‖}) ≤
            ENNReal.ofReal (eta * (r * s) ^ (m + 1))} = 0 := by
  have graph_null : ∀ (N m : ℕ) (E F : Set (EuclideanSpace ℝ (Fin N)))
      (v : Fin (m + 1) → EuclideanSpace ℝ (Fin N)) (c : ℝ),
      PurelyUnrectifiable (m + 1) E → F ⊆ E → 0 < c →
      (∀ a ∈ F, ∀ b ∈ F, c * ‖b - a‖ ≤
        ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (b - a)) :
          EuclideanSpace ℝ (Fin (m + 1)))‖) →
      (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) F = 0 := by
    classical
    intro N m E F v c hE hFE hc hbi
    let L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun x ↦ WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) x)
    have hLsub : ∀ x y, L x - L y = L (x - y) := by
      intro x y
      ext i
      simp only [L, PiLp.sub_apply]
      rw [← inner_sub_right]
    have hinj : InjOn L F := by
      intro a ha b hb hab
      have h1 := hbi a ha b hb
      have h2 : L (b - a) = 0 := by rw [← hLsub, hab, sub_self]
      change c * ‖b - a‖ ≤ ‖L (b - a)‖ at h1
      rw [h2, norm_zero] at h1
      have h3 : ‖b - a‖ ≤ 0 := by nlinarith [norm_nonneg (b - a)]
      exact (sub_eq_zero.1 (norm_le_zero_iff.1 h3)).symm
    let g : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin N) := Function.invFunOn L F
    have hg : ∀ a ∈ F, g (L a) = a := fun a ha ↦ hinj.leftInvOn_invFunOn ha
    have hglip : LipschitzOnWith (Real.toNNReal c⁻¹) g (L '' F) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [hg a ha, hg b hb, dist_eq_norm, dist_eq_norm, hLsub,
        Real.coe_toNNReal _ (inv_nonneg.2 hc.le)]
      have h1 : c * ‖a - b‖ ≤ ‖L (a - b)‖ := hbi b hb a ha
      rw [inv_mul_eq_div, le_div_iff₀ hc]
      linarith
    obtain ⟨G, hGlip, hGeq⟩ := hglip.extend_finite_dimension
    have hFrange : F ⊆ range G := fun a ha ↦
      ⟨L a, (hGeq (mem_image_of_mem L ha)).symm.trans (hg a ha)⟩
    have hrect : CountablyRectifiable (m + 1) F :=
      (countablyRectifiable_range hGlip).mono hFrange
    exact hE F hFE hrect
  have two_cone_cover : ∀ (N m : ℕ) (v : Fin (m + 1) → EuclideanSpace ℝ (Fin N))
      (F : Set (EuclideanSpace ℝ (Fin N))) (a b : EuclideanSpace ℝ (Fin N)) (s h : ℝ),
      0 < s →
      (∀ c ∈ F, ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (c - a)) :
        EuclideanSpace ℝ (Fin (m + 1)))‖ < s / 4 * ‖c - a‖ → ‖c - a‖ ≤ h) →
      ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (b - a)) :
        EuclideanSpace ℝ (Fin (m + 1)))‖ < s / 4 * ‖b - a‖ →
      3 * h / 4 < ‖b - a‖ → ‖b - a‖ ≤ h →
      F ∩ {x | ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (x - a)) :
        EuclideanSpace ℝ (Fin (m + 1)))‖ < s * h / 4} ⊆
        {x | dist x a < 2 * h ∧
          ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (x - a)) :
            EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖x - a‖} ∪
        {x | dist x b < 2 * h ∧
          ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (x - b)) :
            EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖x - b‖} := by
    intro N m v F a b s h hs hmax hb1 hb2 hb3
    have hh : 0 < h := by linarith [norm_nonneg (b - a)]
    have hlin : ∀ c : EuclideanSpace ℝ (Fin N),
        (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (c - b)) :
          EuclideanSpace ℝ (Fin (m + 1))) =
          WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (c - a)) +
            WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (a - b)) := by
      intro c
      ext i
      simp only [PiLp.add_apply]
      rw [← inner_add_right]
      congr 1
      abel
    have hneg : ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (a - b)) :
        EuclideanSpace ℝ (Fin (m + 1)))‖ =
        ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (b - a)) :
          EuclideanSpace ℝ (Fin (m + 1)))‖ := by
      rw [← norm_neg]
      congr 1
      ext i
      simp only [PiLp.neg_apply]
      rw [← inner_neg_right, neg_sub]
    rintro c ⟨hcF, hc⟩
    change ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (c - a)) :
      EuclideanSpace ℝ (Fin (m + 1)))‖ < s * h / 4 at hc
    have hca : ‖c - a‖ ≤ h := by
      by_contra hlt
      push Not at hlt
      have hin : ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (c - a)) :
          EuclideanSpace ℝ (Fin (m + 1)))‖ < s / 4 * ‖c - a‖ := by
        calc _ < s * h / 4 := hc
          _ < s / 4 * ‖c - a‖ := by nlinarith
      linarith [hmax c hcF hin]
    by_cases hfar : h / 4 ≤ ‖c - a‖
    · left
      refine ⟨by rw [dist_eq_norm]; linarith, ?_⟩
      calc _ < s * h / 4 := hc
        _ ≤ s * ‖c - a‖ := by nlinarith
    · right
      push Not at hfar
      have htri1 : ‖b - a‖ ≤ ‖c - b‖ + ‖c - a‖ := by
        calc ‖b - a‖ ≤ ‖b - c‖ + ‖c - a‖ := norm_sub_le_norm_sub_add_norm_sub b c a
          _ = ‖c - b‖ + ‖c - a‖ := by rw [norm_sub_rev b c]
      have htri2 : ‖c - b‖ ≤ ‖c - a‖ + ‖b - a‖ := by
        calc ‖c - b‖ ≤ ‖c - a‖ + ‖a - b‖ := norm_sub_le_norm_sub_add_norm_sub c a b
          _ = ‖c - a‖ + ‖b - a‖ := by rw [norm_sub_rev a b]
      have hcb1 : h / 2 < ‖c - b‖ := by linarith
      have hcb2 : ‖c - b‖ < 2 * h := by linarith
      refine ⟨by rw [dist_eq_norm]; exact hcb2, ?_⟩
      rw [hlin c]
      calc _ ≤ ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (c - a)) :
              EuclideanSpace ℝ (Fin (m + 1)))‖ +
            ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (a - b)) :
              EuclideanSpace ℝ (Fin (m + 1)))‖ :=
            norm_add_le _ _
        _ < s * h / 4 + s / 4 * ‖b - a‖ := by rw [hneg]; linarith
        _ ≤ s * h / 2 := by nlinarith
        _ < s * ‖c - b‖ := by nlinarith
  have vitali_packing : ∀ (N m : ℕ) (A : Set (EuclideanSpace ℝ (Fin N)))
      (y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (m + 1)))
      (rho : EuclideanSpace ℝ (Fin N) → ℝ) (y0 : EuclideanSpace ℝ (Fin (m + 1))) (R M : ℝ),
      (∀ a ∈ A, 0 < rho a ∧ rho a ≤ R) → (∀ a ∈ A, dist (y a) y0 ≤ M) →
      ∃ I : Set (EuclideanSpace ℝ (Fin N)), I ⊆ A ∧ I.Countable ∧
        I.PairwiseDisjoint (fun b ↦ ball (y b) (rho b)) ∧
        (∀ a ∈ A, ∃ b ∈ I, ball (y a) (rho a) ⊆ ball (y b) (5 * rho b)) ∧
        ∑' b : I, ENNReal.ofReal (rho b ^ (m + 1)) ≤ ENNReal.ofReal ((M + R) ^ (m + 1)) := by
    intro N m A y rho y0 R M hrho hy
    obtain ⟨u, huA, hudisj, hucov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
      (fun a ↦ ball (y a) (rho a)) A rho 2 one_lt_two (fun a ha ↦ (hrho a ha).1.le) R
      (fun a ha ↦ (hrho a ha).2) (fun a ha ↦ nonempty_ball.2 (hrho a ha).1)
    have hucount : u.Countable := hudisj.countable_of_isOpen (fun a _ ↦ isOpen_ball)
      (fun a ha ↦ nonempty_ball.2 (hrho a (huA ha)).1)
    refine ⟨u, huA, hucount, hudisj, ?_, ?_⟩
    · intro a ha
      obtain ⟨b, hbu, ⟨z, hza, hzb⟩, hab⟩ := hucov a ha
      refine ⟨b, hbu, fun w hw ↦ ?_⟩
      rw [mem_ball] at hw hza hzb ⊢
      calc dist w (y b) ≤ dist w (y a) + dist (y a) z + dist z (y b) := dist_triangle4 _ _ _ _
        _ < rho a + rho a + rho b := by rw [dist_comm (y a) z]; linarith
        _ ≤ 5 * rho b := by linarith
    · rcases u.eq_empty_or_nonempty with hu | ⟨b0, hb0⟩
      · subst hu
        simp
      have hR : 0 < R := (hrho b0 (huA hb0)).1.trans_le (hrho b0 (huA hb0)).2
      have hM : 0 ≤ M := dist_nonneg.trans (hy b0 (huA hb0))
      set mu : Measure (EuclideanSpace ℝ (Fin (m + 1))) := volume with hmu
      have homega0 : mu (ball 0 1) ≠ 0 := (measure_ball_pos mu 0 one_pos).ne'
      have homegatop : mu (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
        finrank_euclideanSpace_fin
      have hsub : (⋃ b ∈ u, ball (y b) (rho b)) ⊆ ball y0 (M + R) := by
        intro w hw
        obtain ⟨b, hbu, hwb⟩ := mem_iUnion₂.1 hw
        rw [mem_ball] at hwb ⊢
        calc dist w y0 ≤ dist w (y b) + dist (y b) y0 := dist_triangle _ _ _
          _ < rho b + M := by linarith [hy b (huA hbu)]
          _ ≤ M + R := by linarith [(hrho b (huA hbu)).2]
      have key : (∑' b : u, ENNReal.ofReal (rho b ^ (m + 1))) * mu (ball 0 1) ≤
          ENNReal.ofReal ((M + R) ^ (m + 1)) * mu (ball 0 1) := by
        rw [← ENNReal.tsum_mul_right]
        calc ∑' b : u, ENNReal.ofReal (rho b ^ (m + 1)) * mu (ball 0 1)
            = ∑' b : u, mu (ball (y b) (rho b)) := by
              congr 1
              funext b
              rw [Measure.addHaar_ball_of_pos mu _ (hrho b (huA b.2)).1, hfin]
          _ = mu (⋃ b ∈ u, ball (y b) (rho b)) :=
              (measure_biUnion hucount hudisj (fun b _ ↦ measurableSet_ball)).symm
          _ ≤ mu (ball y0 (M + R)) := measure_mono hsub
          _ = ENNReal.ofReal ((M + R) ^ (m + 1)) * mu (ball 0 1) := by
              rw [Measure.addHaar_ball mu _ (by linarith), hfin]
      exact (ENNReal.mul_le_mul_iff_left homega0 homegatop).1 key
  have conical_density_estimate : ∀ (N m : ℕ) (E : Set (EuclideanSpace ℝ (Fin N)))
      (v : Fin (m + 1) → EuclideanSpace ℝ (Fin N)),
      PurelyUnrectifiable (m + 1) E →
      ∃ C1 : ℝ, 0 < C1 ∧ ∀ (B : Set (EuclideanSpace ℝ (Fin N))) (s delta' l : ℝ),
        B ⊆ E → 0 < s → s < 1 → 0 < delta' → 0 ≤ l →
        (∀ a ∈ B, ∀ r : ℝ, 0 < r → r ≤ delta' →
          (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N)))
            (E ∩ {x | dist x a < r ∧
              ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (x - a)) :
                EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖x - a‖}) ≤
            ENNReal.ofReal (l * (r * s) ^ (m + 1))) →
        ∀ x0 : EuclideanSpace ℝ (Fin N),
          (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (B ∩ ball x0 (delta' / 6)) ≤
            ENNReal.ofReal (C1 * l * delta' ^ (m + 1)) := by
    intro N m E v hE
    let Ll : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) x)
        map_add' := fun x y ↦ by ext i; simp [inner_add_right]
        map_smul' := fun c x ↦ by ext i; simp [inner_smul_right] }
    let Lc : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      LinearMap.toContinuousLinearMap Ll
    let L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun x ↦ WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) x)
    have hLc : ∀ x, Lc x = L x := fun _ ↦ rfl
    set Lam : ℝ := ‖Lc‖ with hLam
    have hLam0 : 0 ≤ Lam := norm_nonneg _
    have hLsub : ∀ x y, L x - L y = L (x - y) := fun x y ↦ by
      rw [← hLc, ← hLc, ← hLc]; exact (map_sub Lc x y).symm
    have hLbound : ∀ x, ‖L x‖ ≤ Lam * ‖x‖ := fun x ↦ by
      rw [← hLc]; exact Lc.le_opNorm x
    have hL0 : L 0 = 0 := by rw [← hLc]; exact map_zero Lc
    refine ⟨2 * (20 / 3) ^ (m + 1) * (Lam + 1) ^ (m + 1), by positivity, ?_⟩
    intro B s delta' l hBE hs0 hs1 hdelta' hl hcone x0
    set F : Set (EuclideanSpace ℝ (Fin N)) := B ∩ ball x0 (delta' / 6) with hFdef
    have hFB : F ⊆ B := inter_subset_left
    have hFE : F ⊆ E := hFB.trans hBE
    have hFdist : ∀ a ∈ F, ∀ b ∈ F, ‖b - a‖ < delta' / 3 := by
      intro a ha b hb
      have h1 : dist a x0 < delta' / 6 := ha.2
      have h2 : dist b x0 < delta' / 6 := hb.2
      rw [← dist_eq_norm]
      calc dist b a ≤ dist b x0 + dist a x0 := dist_triangle_right b a x0
        _ < delta' / 6 + delta' / 6 := add_lt_add h2 h1
        _ = delta' / 3 := by ring
    set F0 : Set (EuclideanSpace ℝ (Fin N)) :=
      {a | a ∈ F ∧ ∀ b ∈ F, s / 4 * ‖b - a‖ ≤ ‖L (b - a)‖} with hF0def
    set F1 : Set (EuclideanSpace ℝ (Fin N)) :=
      {a | a ∈ F ∧ ∃ b ∈ F, ‖L (b - a)‖ < s / 4 * ‖b - a‖} with hF1def
    have hFsplit : F ⊆ F0 ∪ F1 := by
      intro a ha
      by_cases h : ∃ b ∈ F, ‖L (b - a)‖ < s / 4 * ‖b - a‖
      · exact Or.inr ⟨ha, h⟩
      · push Not at h
        exact Or.inl ⟨ha, h⟩
    have hF0null : (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) F0 = 0 :=
      graph_null N m E F0 v (s / 4) hE (fun a ha ↦ hFE ha.1)
        (by positivity) (fun a ha b hb ↦ ha.2 b hb.1)
    let hfun : EuclideanSpace ℝ (Fin N) → ℝ := fun a ↦
      sSup ((fun b ↦ ‖b - a‖) '' {b | b ∈ F ∧ ‖L (b - a)‖ < s / 4 * ‖b - a‖})
    have hbdd : ∀ a ∈ F,
        BddAbove ((fun b ↦ ‖b - a‖) '' {b | b ∈ F ∧ ‖L (b - a)‖ < s / 4 * ‖b - a‖}) := by
      intro a ha
      refine ⟨delta' / 3, ?_⟩
      rintro t ⟨b, hb, rfl⟩
      exact (hFdist a ha b hb.1).le
    have hS_le : ∀ a ∈ F, ∀ c ∈ F, ‖L (c - a)‖ < s / 4 * ‖c - a‖ → ‖c - a‖ ≤ hfun a := by
      intro a ha c hc hc'
      exact le_csSup (hbdd a ha) ⟨c, ⟨hc, hc'⟩, rfl⟩
    have hpos : ∀ a ∈ F1, 0 < hfun a := by
      rintro a ⟨ha, b, hb, hlt⟩
      have hba : b ≠ a := by
        rintro rfl
        simp only [sub_self, hL0, norm_zero, mul_zero, lt_self_iff_false] at hlt
      have : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hba)
      exact this.trans_le (hS_le a ha b hb hlt)
    have hle : ∀ a ∈ F1, hfun a ≤ delta' / 3 := by
      rintro a ⟨ha, b, hb, hlt⟩
      refine csSup_le ⟨‖b - a‖, ⟨b, ⟨hb, hlt⟩, rfl⟩⟩ ?_
      rintro t ⟨c, hc, rfl⟩
      exact (hFdist a ha c hc.1).le
    have hpartner : ∀ a ∈ F1, ∃ b ∈ F, ‖L (b - a)‖ < s / 4 * ‖b - a‖ ∧
        3 * hfun a / 4 < ‖b - a‖ ∧ ‖b - a‖ ≤ hfun a := by
      intro a haF1
      have hp := hpos a haF1
      obtain ⟨ha, b, hb, hlt⟩ := haF1
      have hne : ((fun b ↦ ‖b - a‖) '' {b | b ∈ F ∧ ‖L (b - a)‖ < s / 4 * ‖b - a‖}).Nonempty :=
        ⟨‖b - a‖, ⟨b, ⟨hb, hlt⟩, rfl⟩⟩
      obtain ⟨t, ⟨c, hc, rfl⟩, htc⟩ := exists_lt_of_lt_csSup hne
        (show 3 * hfun a / 4 < hfun a by linarith)
      exact ⟨c, hc.1, hc.2, htc, hS_le a ha c hc.1 hc.2⟩
    have hcyl : ∀ a ∈ F1,
        (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (F ∩ {x | ‖L (x - a)‖ < s * hfun a / 4}) ≤
          2 * ENNReal.ofReal (l * (2 * hfun a * s) ^ (m + 1)) := by
      intro a haF1
      obtain ⟨b, hbF, hb1, hb2, hb3⟩ := hpartner a haF1
      have haF : a ∈ F := haF1.1
      have hincl := two_cone_cover N m v F a b s (hfun a) hs0
        (hS_le a haF) hb1 hb2 hb3
      have h2h0 : 0 < 2 * hfun a := by linarith [hpos a haF1]
      have h2hle : 2 * hfun a ≤ delta' := by linarith [hle a haF1]
      calc (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N)))
              (F ∩ {x | ‖L (x - a)‖ < s * hfun a / 4})
          ≤ (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N)))
              ((E ∩ {x | dist x a < 2 * hfun a ∧ ‖L (x - a)‖ < s * ‖x - a‖}) ∪
                (E ∩ {x | dist x b < 2 * hfun a ∧ ‖L (x - b)‖ < s * ‖x - b‖})) := by
            apply measure_mono
            intro x hx
            rcases hincl hx with h | h
            · exact Or.inl ⟨hFE hx.1, h⟩
            · exact Or.inr ⟨hFE hx.1, h⟩
        _ ≤ (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N)))
              (E ∩ {x | dist x a < 2 * hfun a ∧ ‖L (x - a)‖ < s * ‖x - a‖}) +
            (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N)))
              (E ∩ {x | dist x b < 2 * hfun a ∧ ‖L (x - b)‖ < s * ‖x - b‖}) :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (l * (2 * hfun a * s) ^ (m + 1)) +
            ENNReal.ofReal (l * (2 * hfun a * s) ^ (m + 1)) :=
            add_le_add (hcone a (hFB haF) _ h2h0 h2hle) (hcone b (hFB hbF) _ h2h0 h2hle)
        _ = 2 * ENNReal.ofReal (l * (2 * hfun a * s) ^ (m + 1)) := (two_mul _).symm
    obtain ⟨I, hIF1, hIcount, -, hIcover, hIsum⟩ :=
      vitali_packing N m F1 L (fun a ↦ s * hfun a / 20) (L x0)
        (s * delta' / 60) (Lam * delta' / 6)
        (fun a ha ↦ by
          have h1 := hpos a ha
          have h2 := hle a ha
          refine ⟨by positivity, ?_⟩
          calc s * hfun a / 20 ≤ s * (delta' / 3) / 20 := by gcongr
            _ = s * delta' / 60 := by ring)
        (fun a ha ↦ by
          have hax : ‖a - x0‖ < delta' / 6 := by
            have := ha.1.2
            rwa [mem_ball, dist_eq_norm] at this
          rw [dist_eq_norm, hLsub]
          calc ‖L (a - x0)‖ ≤ Lam * ‖a - x0‖ := hLbound _
            _ ≤ Lam * (delta' / 6) := mul_le_mul_of_nonneg_left hax.le hLam0
            _ = Lam * delta' / 6 := by ring)
    have hcover : F ⊆ F0 ∪ ⋃ b ∈ I, (F ∩ {x | ‖L (x - b)‖ < s * hfun b / 4}) := by
      intro a ha
      rcases hFsplit ha with h0 | h1
      · exact Or.inl h0
      · right
        obtain ⟨b, hbI, hsub⟩ := hIcover a h1
        have hmem : L a ∈ ball (L a) (s * hfun a / 20) := by
          have := hpos a h1
          exact mem_ball_self (by positivity)
        have hab := hsub hmem
        rw [mem_ball, dist_eq_norm, hLsub] at hab
        refine mem_iUnion₂.2 ⟨b, hbI, ha, ?_⟩
        change ‖L (a - b)‖ < s * hfun b / 4
        linarith
    have hsum' : ∑' b : I, ENNReal.ofReal ((s * hfun b / 20) ^ (m + 1)) ≤
        ENNReal.ofReal ((Lam * delta' / 6 + s * delta' / 60) ^ (m + 1)) := hIsum
    calc (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (B ∩ ball x0 (delta' / 6))
        = (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) F := rfl
      _ ≤ (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N)))
            (F0 ∪ ⋃ b ∈ I, (F ∩ {x | ‖L (x - b)‖ < s * hfun b / 4})) := measure_mono hcover
      _ ≤ (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) F0 +
            (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N)))
              (⋃ b ∈ I, (F ∩ {x | ‖L (x - b)‖ < s * hfun b / 4})) := measure_union_le _ _
      _ ≤ 0 + ∑' b : I, (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N)))
            (F ∩ {x | ‖L (x - b)‖ < s * hfun b / 4}) := by
          rw [hF0null]
          gcongr
          exact measure_biUnion_le _ hIcount _
      _ ≤ ∑' b : I, 2 * ENNReal.ofReal (l * (2 * hfun b * s) ^ (m + 1)) := by
          rw [zero_add]
          exact ENNReal.tsum_le_tsum fun b ↦ hcyl b (hIF1 b.2)
      _ = ∑' b : I, ENNReal.ofReal (2 * l * 40 ^ (m + 1)) *
            ENNReal.ofReal ((s * hfun b / 20) ^ (m + 1)) := by
          congr 1
          funext b
          have hreal : 2 * l * 40 ^ (m + 1) * (s * hfun b / 20) ^ (m + 1) =
              2 * (l * (2 * hfun b * s) ^ (m + 1)) := by
            rw [show 2 * hfun b * s = 40 * (s * hfun b / 20) by ring, mul_pow]
            ring
          have h40 : (0 : ℝ) ≤ 2 * l * 40 ^ (m + 1) :=
            mul_nonneg (mul_nonneg (by norm_num) hl) (by positivity)
          rw [← ENNReal.ofReal_mul h40, hreal, ENNReal.ofReal_mul (p := 2) (by norm_num),
            ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal (2 * l * 40 ^ (m + 1)) *
            ∑' b : I, ENNReal.ofReal ((s * hfun b / 20) ^ (m + 1)) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (2 * l * 40 ^ (m + 1)) *
            ENNReal.ofReal ((Lam * delta' / 6 + s * delta' / 60) ^ (m + 1)) := by gcongr
      _ = ENNReal.ofReal (2 * l * 40 ^ (m + 1) *
            (Lam * delta' / 6 + s * delta' / 60) ^ (m + 1)) :=
          (ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) hl) (by positivity))).symm
      _ ≤ ENNReal.ofReal (2 * (20 / 3) ^ (m + 1) * (Lam + 1) ^ (m + 1) * l * delta' ^ (m + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : Lam * delta' / 6 + s * delta' / 60 ≤ (Lam + 1) * delta' / 6 := by nlinarith
          have h2 : (Lam * delta' / 6 + s * delta' / 60) ^ (m + 1) ≤
              ((Lam + 1) * delta' / 6) ^ (m + 1) :=
            pow_le_pow_left₀ (by positivity) h1 _
          calc 2 * l * 40 ^ (m + 1) * (Lam * delta' / 6 + s * delta' / 60) ^ (m + 1)
              ≤ 2 * l * 40 ^ (m + 1) * ((Lam + 1) * delta' / 6) ^ (m + 1) := by gcongr
            _ = 2 * (20 / 3) ^ (m + 1) * (Lam + 1) ^ (m + 1) * l * delta' ^ (m + 1) := by
                rw [show (Lam + 1) * delta' / 6 = (Lam + 1) * delta' * (1 / 6) by ring,
                  mul_pow, mul_pow, show (20 / 3 : ℝ) = 40 * (1 / 6) by norm_num, mul_pow]
                ring
  have uniform_density_null : ∀ (N m : ℕ), ∃ c : ℝ, 0 < c ∧
      ∀ (B : Set (EuclideanSpace ℝ (Fin N))) (rho0 : ℝ), 0 < rho0 →
        (∀ x ∈ B, ∀ rho : ℝ, 0 < rho → rho ≤ rho0 →
          (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (B ∩ closedBall x rho) ≤
            ENNReal.ofReal (c * rho ^ (m + 1))) →
        (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) B = 0 := by
    intro N m
    let d : ℕ := m + 1
    set kappa : ℝ≥0 := Measure.addHaarScalarFactor
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (μH[d] : Measure (EuclideanSpace ℝ (Fin d))) with hkappa
    have hkappa0 : kappa ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]).ne'
    have hkappa0' : (kappa : ℝ≥0∞) ≠ 0 := by exact_mod_cast hkappa0
    have hdef : ∀ S : Set (EuclideanSpace ℝ (Fin N)),
        (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) S =
          (kappa : ℝ≥0∞) * (μH[((m + 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) S := by
      intro S
      rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    have hkappapos : (0 : ℝ) < kappa := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hkappa0)
    refine ⟨(kappa : ℝ) / 2, div_pos hkappapos two_pos, ?_⟩
    intro B rho0 hrho0 hB
    set c : ℝ := (kappa : ℝ) / 2 with hc
    have hc0 : 0 < c := div_pos hkappapos two_pos
    have : NullSingletonClass
        (μH[((m + 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) :=
      Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin N)) (by positivity)
    have hloc : ∀ x1 ∈ B,
        (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (B ∩ ball x1 (rho0 / 2)) = 0 := by
      intro x1 hx1
      set B' : Set (EuclideanSpace ℝ (Fin N)) := B ∩ ball x1 (rho0 / 2) with hB'
      have hfin : (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) B' < ⊤ := by
        calc (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) B'
            ≤ (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N)))
                (B ∩ closedBall x1 (rho0 / 2)) :=
              measure_mono (inter_subset_inter_right _ ball_subset_closedBall)
          _ ≤ ENNReal.ofReal (c * (rho0 / 2) ^ (m + 1)) :=
              hB x1 hx1 _ (by positivity) (by linarith)
          _ < ⊤ := ENNReal.ofReal_lt_top
      have hcov : ∀ t : ℕ → Set (EuclideanSpace ℝ (Fin N)), B' ⊆ ⋃ n, t n →
          (∀ n, ediam (t n) ≤ ENNReal.ofReal rho0) →
          (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) B' ≤
            ENNReal.ofReal c * ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (((m + 1 : ℕ) : ℝ)) := by
        intro t ht hdiam
        have hterm : ∀ n, (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (B' ∩ t n) ≤
            ENNReal.ofReal c * ⨆ _ : (t n).Nonempty, ediam (t n) ^ (((m + 1 : ℕ) : ℝ)) := by
          intro n
          rcases (B' ∩ t n).eq_empty_or_nonempty with he | ⟨x, hxB', hxt⟩
          · rw [he, measure_empty]
            exact zero_le
          · have hne : (t n).Nonempty := ⟨x, hxt⟩
            rw [iSup_pos hne]
            have hdfin : ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam n)
            set d : ℝ := (ediam (t n)).toReal with hd
            have hdeq : ENNReal.ofReal d = ediam (t n) := ENNReal.ofReal_toReal hdfin
            have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
            have hdle : d ≤ rho0 := by
              rw [← ENNReal.ofReal_le_ofReal_iff hrho0.le, hdeq]
              exact hdiam n
            have hpow : ediam (t n) ^ (((m + 1 : ℕ) : ℝ)) = ENNReal.ofReal (d ^ (m + 1)) := by
              rw [← hdeq, ENNReal.rpow_natCast, ENNReal.ofReal_pow hd0]
            rw [hpow, ← ENNReal.ofReal_mul hc0.le]
            rcases hd0.eq_or_lt with hd0' | hdpos
            · have hsub : B' ∩ t n ⊆ {x} := by
                rintro z ⟨-, hz⟩
                have h1 : edist z x ≤ ediam (t n) := edist_le_ediam_of_mem hz hxt
                rw [← hdeq, ← hd0', ENNReal.ofReal_zero, nonpos_iff_eq_zero, edist_eq_zero] at h1
                exact h1
              calc (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (B' ∩ t n)
                  ≤ (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) {x} := measure_mono hsub
                _ = 0 := by rw [hdef, measure_singleton, mul_zero]
                _ ≤ _ := zero_le
            · have hsub : B' ∩ t n ⊆ B ∩ closedBall x d := by
                rintro z ⟨hzB', hz⟩
                refine ⟨hzB'.1, ?_⟩
                rw [mem_closedBall, ← ENNReal.ofReal_le_ofReal_iff hd0, ← edist_dist, hdeq]
                exact edist_le_ediam_of_mem hz hxt
              exact (measure_mono hsub).trans (hB x hxB'.1 d hdpos hdle)
        calc (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) B'
            ≤ (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (⋃ n, B' ∩ t n) := by
              refine measure_mono fun x hx ↦ ?_
              obtain ⟨n, hn⟩ := mem_iUnion.1 (ht hx)
              exact mem_iUnion.2 ⟨n, hx, hn⟩
          _ ≤ ∑' n, (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (B' ∩ t n) :=
              measure_iUnion_le _
          _ ≤ ∑' n, ENNReal.ofReal c *
                ⨆ _ : (t n).Nonempty, ediam (t n) ^ (((m + 1 : ℕ) : ℝ)) :=
              ENNReal.tsum_le_tsum hterm
          _ = ENNReal.ofReal c *
                ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (((m + 1 : ℕ) : ℝ)) :=
              ENNReal.tsum_mul_left
      have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc0).ne'
      have hle : (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) B' ≤
          ENNReal.ofReal c *
            (μH[((m + 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) B' := by
        have hinf : (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) B' ≤ ENNReal.ofReal c *
            ⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin N))) (_ : B' ⊆ ⋃ n, t n)
              (_ : ∀ n, ediam (t n) ≤ ENNReal.ofReal rho0),
              ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (((m + 1 : ℕ) : ℝ)) := by
          rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc') (Or.inl ENNReal.ofReal_ne_top)]
          refine le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun hdiam ↦ ?_
          rw [ENNReal.div_le_iff_le_mul (Or.inl hc') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact hcov t ht hdiam
        refine hinf.trans ?_
        gcongr
        rw [Measure.hausdorffMeasure_apply]
        exact le_iSup₂_of_le (ENNReal.ofReal rho0) (ENNReal.ofReal_pos.2 hrho0) le_rfl
      rw [hdef] at hle hfin ⊢
      have hmuHfin :
          (μH[((m + 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) B' ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.mul_top hkappa0'] at hfin
        exact lt_irrefl _ hfin
      by_contra hne
      have hmuH0 :
          (μH[((m + 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) B' ≠ 0 :=
        fun h0 ↦ hne (by rw [h0, mul_zero])
      have hkappale : (kappa : ℝ≥0∞) ≤ ENNReal.ofReal c :=
        (ENNReal.mul_le_mul_iff_left hmuH0 hmuHfin).1 hle
      have hlt : ENNReal.ofReal c < kappa := by
        rw [hc, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
        exact ENNReal.half_lt_self hkappa0' ENNReal.coe_ne_top
      exact absurd hkappale (not_le.2 hlt)
    obtain ⟨T, hTB, hTc, hTU⟩ := TopologicalSpace.isOpen_biUnion_countable B
      (fun x ↦ ball x (rho0 / 2)) (fun _ _ ↦ isOpen_ball)
    have hcover : B ⊆ ⋃ x ∈ T, (B ∩ ball x (rho0 / 2)) := by
      intro z hz
      have hz' : z ∈ ⋃ x ∈ B, ball x (rho0 / 2) :=
        mem_iUnion₂.2 ⟨z, hz, mem_ball_self (by positivity)⟩
      rw [← hTU] at hz'
      obtain ⟨x, hxT, hzx⟩ := mem_iUnion₂.1 hz'
      exact mem_iUnion₂.2 ⟨x, hxT, hz, hzx⟩
    exact measure_mono_null hcover ((measure_biUnion_null_iff hTc).2 fun x hx ↦ hloc x (hTB hx))
  obtain ⟨c, hc, hudn⟩ := uniform_density_null N m
  obtain ⟨C1, hC1, hcde⟩ := conical_density_estimate N m E v hE
  set eta0 : ℝ := c / (C1 * 24 ^ (m + 1)) with heta0
  have heta0pos : 0 < eta0 := by positivity
  set Bq : ℚ → Set (EuclideanSpace ℝ (Fin N)) := fun q ↦ {a | a ∈ E ∧ ∀ r ∈ Ioo (0 : ℝ) delta,
    (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (E ∩ {x | dist x a < r ∧
      ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (x - a)) :
        EuclideanSpace ℝ (Fin (m + 1)))‖ < (q : ℝ) * ‖x - a‖}) ≤
      ENNReal.ofReal (2 ^ (m + 1) * eta0 * (r * q) ^ (m + 1))} with hBq
  have hsub : {a | a ∈ E ∧ ∀ eta : ℝ, 0 < eta → ∃ s ∈ Ioo (0 : ℝ) 1,
      ∀ r ∈ Ioo (0 : ℝ) delta,
        (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (E ∩ {x | dist x a < r ∧
          ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (x - a)) :
            EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖x - a‖}) ≤
          ENNReal.ofReal (eta * (r * s) ^ (m + 1))} ⊆
      ⋃ (q : ℚ) (_ : 0 < (q : ℝ) ∧ (q : ℝ) < 1), Bq q := by
    rintro a ⟨haE, ha⟩
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := ha eta0 heta0pos
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s / 2 < s by linarith)
    have hq0 : (0 : ℝ) < q := by linarith
    refine mem_iUnion₂.2 ⟨q, ⟨hq0, by linarith⟩, haE, fun r hr ↦ ?_⟩
    calc (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (E ∩ {x | dist x a < r ∧
          ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (x - a)) :
            EuclideanSpace ℝ (Fin (m + 1)))‖ < (q : ℝ) * ‖x - a‖})
        ≤ (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (E ∩ {x | dist x a < r ∧
          ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (x - a)) :
            EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖x - a‖}) := by
          refine measure_mono (inter_subset_inter_right _ fun x hx ↦ ⟨hx.1, hx.2.trans_le ?_⟩)
          exact mul_le_mul_of_nonneg_right hq2.le (norm_nonneg _)
      _ ≤ ENNReal.ofReal (eta0 * (r * s) ^ (m + 1)) := hs r hr
      _ ≤ ENNReal.ofReal (2 ^ (m + 1) * eta0 * (r * q) ^ (m + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          have hr0 : 0 ≤ r := hr.1.le
          have h1 : (r * s) ^ (m + 1) ≤ (2 * (r * q)) ^ (m + 1) := by
            apply pow_le_pow_left₀ (by positivity)
            nlinarith
          calc eta0 * (r * s) ^ (m + 1) ≤ eta0 * (2 * (r * q)) ^ (m + 1) :=
                mul_le_mul_of_nonneg_left h1 heta0pos.le
            _ = 2 ^ (m + 1) * eta0 * (r * q) ^ (m + 1) := by rw [mul_pow]; ring
  have hnull : ∀ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < 1 →
      (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (Bq q) = 0 := by
    rintro q ⟨hq0, hq1⟩
    apply hudn (Bq q) (delta / 13) (by positivity)
    intro x hx rho hrho hrhole
    have hcd := hcde (Bq q) q (12 * rho) (2 ^ (m + 1) * eta0) (fun a ha ↦ ha.1) hq0 hq1
      (by positivity) (by positivity) (fun a ha r hr0 hrle ↦ ha.2 r ⟨hr0, by linarith⟩) x
    calc (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (Bq q ∩ closedBall x rho)
        ≤ (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (Bq q ∩ ball x (12 * rho / 6)) :=
          measure_mono (inter_subset_inter_right _ (closedBall_subset_ball (by linarith)))
      _ ≤ ENNReal.ofReal (C1 * (2 ^ (m + 1) * eta0) * (12 * rho) ^ (m + 1)) := hcd
      _ = ENNReal.ofReal (c * rho ^ (m + 1)) := by
          congr 1
          have h24 : (24 : ℝ) ^ (m + 1) = 2 ^ (m + 1) * 12 ^ (m + 1) := by
            rw [← mul_pow]; norm_num
          rw [heta0, mul_pow, h24]
          field_simp
  apply measure_mono_null hsub
  refine measure_iUnion_null fun q ↦ measure_iUnion_null fun hq ↦ hnull q hq

private theorem mickle_rado_limsup_eq_iInf
    (f : ℝ → ℝ≥0∞) :
    limsup f (𝓝[>] (0 : ℝ)) = ⨅ n : ℕ, ⨆ t ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)), f t := by
  rw [(nhdsGT_basis (0 : ℝ)).limsup_eq_iInf_iSup]
  apply le_antisymm
  · refine le_iInf fun n ↦ ?_
    exact iInf₂_le (1 / ((n : ℝ) + 1)) (by positivity)
  · refine le_iInf₂ fun eps heps ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt heps
    refine (iInf_le _ n).trans ?_
    exact biSup_mono fun t ht ↦ ⟨ht.1, ht.2.trans hn⟩

private theorem mickle_rado_sup_lsc
    (m : ℕ) (psi : OuterMeasure (EuclideanSpace ℝ (Fin (m + 1))))
    (hball : ∀ (c : EuclideanSpace ℝ (Fin (m + 1))) (tau : ℝ),
      psi (ball c tau) = ⨆ tau' ∈ Ioo (0 : ℝ) tau, psi (ball c tau'))
    (r : ℝ) :
    LowerSemicontinuous (fun c : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ⨆ t ∈ Ioo (0 : ℝ) r, psi (ball c t) / ENNReal.ofReal (t ^ (m + 1))) := by
  have hlsc : ∀ tau : ℝ, LowerSemicontinuous (fun c : EuclideanSpace ℝ (Fin (m + 1)) ↦
      psi (ball c tau)) := by
    intro tau c a ha
    change a < psi (ball c tau) at ha
    rw [hball c tau] at ha
    obtain ⟨tau', htau', hlt⟩ := lt_biSup_iff.1 ha
    filter_upwards [ball_mem_nhds c (sub_pos.2 htau'.2)] with c' hc'
    refine hlt.trans_le (measure_mono ?_)
    intro z hz
    rw [mem_ball] at hz hc' ⊢
    calc dist z c' ≤ dist z c + dist c c' := dist_triangle _ _ _
      _ < tau' + (tau - tau') := by rw [dist_comm c c']; exact add_lt_add hz hc'
      _ = tau := by ring
  apply lowerSemicontinuous_biSup
  intro t ht
  have hden : ENNReal.ofReal (t ^ (m + 1)) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos ht.1 _)).ne'
  exact (ENNReal.continuous_div_const _ hden).comp_lowerSemicontinuous (hlsc t)
    (fun _ _ h ↦ ENNReal.div_le_div_right h _)

private theorem mickle_rado_vitali_bound
    (m : ℕ) (psi : OuterMeasure (EuclideanSpace ℝ (Fin (m + 1))))
    (K : Set (EuclideanSpace ℝ (Fin (m + 1)))) (C : ℝ≥0∞) (r : ℝ)
    (hK : IsClosed K) (hpsiK : psi K = 0)
    (hbound : ∀ z ∈ K, ∀ tau ∈ Ioo (0 : ℝ) r, psi (ball z tau) ≤ C * ENNReal.ofReal (tau ^ (m + 1)))
    (c0 : EuclideanSpace ℝ (Fin (m + 1))) (hc0 : c0 ∈ K) (t : ℝ) (_ht : 0 < t) (htr : 6 * t ≤ r) :
    psi (ball c0 t) * (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) (ball 0 1) ≤
      C * 6 ^ (m + 1) * (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) (ball c0 (2 * t) \ K) := by
  set mu : Measure (EuclideanSpace ℝ (Fin (m + 1))) := volume with hmu
  set omega := mu (ball 0 1) with homega
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
    finrank_euclideanSpace_fin
  have hKne : K.Nonempty := ⟨c0, hc0⟩
  have h1 : psi (ball c0 t) ≤ psi (ball c0 t \ K) := by
    calc psi (ball c0 t) ≤ psi ((ball c0 t \ K) ∪ K) := measure_mono (fun x hx ↦ by
          by_cases h : x ∈ K
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩)
      _ ≤ psi (ball c0 t \ K) + psi K := measure_union_le _ _
      _ = psi (ball c0 t \ K) := by rw [hpsiK, add_zero]
  set T := ball c0 t \ K with hT
  set d : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ infDist z K with hd
  have hd_pos : ∀ z ∈ T, 0 < d z := fun z hz ↦ (hK.notMem_iff_infDist_pos hKne).1 hz.2
  have hd_lt : ∀ z ∈ T, d z < t := fun z hz ↦
    (infDist_le_dist_of_mem hc0).trans_lt (mem_ball.1 hz.1)
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    T (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z) d t (fun z hz ↦ (hd_lt z hz).le) 5 (by norm_num)
  have hu_count : u.Countable := hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun z hz ↦ ⟨z, mem_ball_self (hd_pos z (huT hz))⟩)
  have hnear : ∀ z, ∃ y ∈ K, infDist z K = dist z y := fun z ↦ hK.exists_infDist_eq_dist hKne z
  choose z' hz'K hz'd using hnear
  have hcover : T ⊆ ⋃ b ∈ u, ball (z' b) (6 * d b) := by
    intro a ha
    obtain ⟨b, hbu, hab⟩ := hcov a ha
    have hab' : a ∈ ball b (5 * d b) := hab (mem_ball_self (hd_pos a ha))
    refine mem_iUnion₂.2 ⟨b, hbu, ?_⟩
    rw [mem_ball] at hab' ⊢
    have hbz : dist b (z' b) = d b := (hz'd b).symm
    calc dist a (z' b) ≤ dist a b + dist b (z' b) := dist_triangle _ _ _
      _ < 5 * d b + d b := by rw [hbz]; linarith
      _ = 6 * d b := by ring
  have h2 : psi T ≤ ∑' b : u, C * 6 ^ (m + 1) * ENNReal.ofReal ((d b) ^ (m + 1)) := by
    calc psi T ≤ psi (⋃ b ∈ u, ball (z' b) (6 * d b)) := measure_mono hcover
      _ ≤ ∑' b : u, psi (ball (z' b) (6 * d b)) := measure_biUnion_le psi hu_count _
      _ ≤ ∑' b : u, C * 6 ^ (m + 1) * ENNReal.ofReal ((d b) ^ (m + 1)) := by
        refine ENNReal.tsum_le_tsum fun b ↦ ?_
        have hb : (b : EuclideanSpace ℝ (Fin (m + 1))) ∈ T := huT b.2
        have hpos := hd_pos b hb
        have hlt := hd_lt b hb
        calc psi (ball (z' b) (6 * d b)) ≤ C * ENNReal.ofReal ((6 * d b) ^ (m + 1)) :=
              hbound (z' b) (hz'K b) (6 * d b) ⟨by linarith, by linarith⟩
          _ = C * 6 ^ (m + 1) * ENNReal.ofReal ((d b) ^ (m + 1)) := by
            rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
            simp [mul_assoc]
  have h3 : ∑' b : u, ENNReal.ofReal ((d b) ^ (m + 1)) * omega ≤ mu (ball c0 (2 * t) \ K) := by
    have heq : ∀ b : u,
        ENNReal.ofReal ((d b) ^ (m + 1)) * omega =
          mu (ball (b : EuclideanSpace ℝ (Fin (m + 1))) (d b)) := by
      intro b
      rw [Measure.addHaar_ball mu _ (hd_pos b (huT b.2)).le, hfin]
    simp_rw [heq]
    rw [← measure_biUnion hu_count hdisj (fun _ _ ↦ measurableSet_ball)]
    apply measure_mono
    intro y hy
    obtain ⟨b, hbu, hyb⟩ := mem_iUnion₂.1 hy
    have hbT := huT hbu
    refine ⟨?_, ?_⟩
    · rw [mem_ball] at hyb ⊢
      have hbc := mem_ball.1 hbT.1
      have := hd_lt b hbT
      calc dist y c0 ≤ dist y b + dist b c0 := dist_triangle _ _ _
        _ < 2 * t := by linarith
    · intro hyK
      exact Set.disjoint_left.1 (disjoint_ball_infDist (x := b) (s := K)) hyb hyK
  calc psi (ball c0 t) * omega
      ≤ (∑' b : u, C * 6 ^ (m + 1) * ENNReal.ofReal ((d b) ^ (m + 1))) * omega := by
        gcongr; exact h1.trans h2
    _ = C * 6 ^ (m + 1) * ∑' b : u, ENNReal.ofReal ((d b) ^ (m + 1)) * omega := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, mul_assoc]
    _ ≤ C * 6 ^ (m + 1) * mu (ball c0 (2 * t) \ K) := by gcongr

private theorem mickle_rado_density_zero
    (m : ℕ) (psi : OuterMeasure (EuclideanSpace ℝ (Fin (m + 1))))
    (K : Set (EuclideanSpace ℝ (Fin (m + 1)))) (C : ℝ≥0∞) (r : ℝ)
    (hK : IsClosed K) (hpsiK : psi K = 0) (hC : C ≠ ⊤) (hr : 0 < r)
    (hbound : ∀ z ∈ K, ∀ tau ∈ Ioo (0 : ℝ) r, psi (ball z tau) ≤ C * ENNReal.ofReal (tau ^ (m + 1))) :
    ∀ᵐ c ∂((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict K),
      limsup (fun t : ℝ ↦ psi (ball c t) / ENNReal.ofReal (t ^ (m + 1))) (𝓝[>] 0) = 0 := by
  set mu : Measure (EuclideanSpace ℝ (Fin (m + 1))) := volume with hmu
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div mu K, ae_restrict_mem hK.measurableSet]
    with c hc hcK
  apply Tendsto.limsup_eq
  set omega := mu (ball 0 1) with homega
  have homega0 : omega ≠ 0 := (measure_ball_pos mu 0 one_pos).ne'
  have homegatop : omega ≠ ⊤ := measure_ball_lt_top.ne
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
    finrank_euclideanSpace_fin
  have hR2 : Tendsto (fun t : ℝ ↦ mu (K ∩ closedBall c (2 * t)) / mu (closedBall c (2 * t)))
      (𝓝[>] 0) (nhds 1) := by
    refine hc.comp ?_
    have h2 : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] (2 * 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const.mul continuous_id).tendsto' _ _ rfl |>.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with t ht; exact mem_Ioi.2 (by simpa using ht))
    simpa using h2
  have hlim : Tendsto (fun t : ℝ ↦ C * 12 ^ (m + 1) *
      (1 - mu (K ∩ closedBall c (2 * t)) / mu (closedBall c (2 * t)))) (𝓝[>] 0) (nhds 0) := by
    have h1 := ENNReal.Tendsto.sub tendsto_const_nhds hR2 (Or.inl ENNReal.one_ne_top)
    have h12 : C * 12 ^ (m + 1) ≠ ⊤ := ENNReal.mul_ne_top hC (ENNReal.pow_ne_top (by norm_num))
    have h2 := ENNReal.Tendsto.const_mul (a := C * 12 ^ (m + 1)) h1 (Or.inr h12)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r / 6 by positivity)] with t ht
  have ht0 : 0 < t := ht.1
  have h0 := mickle_rado_vitali_bound m psi K C r hK hpsiK hbound c hcK t ht0
    (by linarith [ht.2])
  set V := mu (closedBall c (2 * t)) with hV
  set A := mu (K ∩ closedBall c (2 * t)) with hA
  have hVball : V = ENNReal.ofReal ((2 * t) ^ (m + 1)) * omega := by
    rw [hV, Measure.addHaar_closedBall mu c (by positivity), hfin]
  have hV0 : V ≠ 0 := by
    rw [hVball]; exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' homega0
  have hVtop : V ≠ ⊤ := measure_closedBall_lt_top.ne
  have hAle : A ≤ V := measure_mono inter_subset_right
  have hdiff : mu (ball c (2 * t) \ K) ≤ V * (1 - A / V) := by
    have hsplit : mu (closedBall c (2 * t) \ K) + A = V := by
      rw [hA, inter_comm]; exact measure_sdiff_add_inter _ hK.measurableSet
    have h1 : mu (ball c (2 * t) \ K) ≤ mu (closedBall c (2 * t) \ K) :=
      measure_mono (sdiff_subset_sdiff_left ball_subset_closedBall)
    have h2 : mu (closedBall c (2 * t) \ K) = V - A :=
      ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top hVtop hAle) hsplit
    have h3 : V * (1 - A / V) = V - A := by
      rw [ENNReal.mul_sub (fun _ _ ↦ hVtop), mul_one, ENNReal.mul_div_cancel hV0 hVtop]
    rw [h3, ← h2]; exact h1
  have hpowt : ENNReal.ofReal (t ^ (m + 1)) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos ht0 _)).ne'
  rw [ENNReal.div_le_iff_le_mul (Or.inl hpowt) (Or.inl ENNReal.ofReal_ne_top)]
  have h2t : ENNReal.ofReal ((2 * t) ^ (m + 1)) = 2 ^ (m + 1) * ENNReal.ofReal (t ^ (m + 1)) := by
    rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp
  have key : psi (ball c t) * omega ≤
      (C * 12 ^ (m + 1) * (1 - A / V) * ENNReal.ofReal (t ^ (m + 1))) * omega := by
    calc psi (ball c t) * omega ≤ C * 6 ^ (m + 1) * mu (ball c (2 * t) \ K) := h0
      _ ≤ C * 6 ^ (m + 1) * (V * (1 - A / V)) := by gcongr
      _ = (C * 12 ^ (m + 1) * (1 - A / V) * ENNReal.ofReal (t ^ (m + 1))) * omega := by
        rw [hVball, h2t]
        have : (12 : ℝ≥0∞) ^ (m + 1) = 6 ^ (m + 1) * 2 ^ (m + 1) := by
          rw [← mul_pow]; norm_num
        rw [this]; ring
  exact (ENNReal.mul_le_mul_iff_left homega0 homegatop).1 key

theorem mickle_rado
    (m : ℕ) (psi : OuterMeasure (EuclideanSpace ℝ (Fin (m + 1))))
    (D : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (hball : ∀ (c : EuclideanSpace ℝ (Fin (m + 1))) (tau : ℝ),
      psi (ball c tau) = ⨆ tau' ∈ Ioo (0 : ℝ) tau, psi (ball c tau'))
    (hD : MeasurableSet D) (hpsiD : psi D = 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
      {c | c ∈ D ∧
        0 < limsup (fun t : ℝ ↦ psi (ball c t) / ENNReal.ofReal (t ^ (m + 1))) (𝓝[>] 0) ∧
        limsup (fun t : ℝ ↦ psi (ball c t) / ENNReal.ofReal (t ^ (m + 1))) (𝓝[>] 0) < ⊤} = 0 := by
  let g : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ := fun n c ↦
    ⨆ t ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)), psi (ball c t) / ENNReal.ofReal (t ^ (m + 1))
  let theta : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ := fun c ↦
    limsup (fun t : ℝ ↦ psi (ball c t) / ENNReal.ofReal (t ^ (m + 1))) (𝓝[>] 0)
  have htheta : ∀ c, theta c = ⨅ n, g n c := fun c ↦
    mickle_rado_limsup_eq_iInf (fun t : ℝ ↦ psi (ball c t) / ENNReal.ofReal (t ^ (m + 1)))
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    (mickle_rado_sup_lsc m psi hball _).measurable
  have htheta_meas : Measurable theta := by
    have h : theta = fun c ↦ ⨅ n, g n c := funext htheta
    rw [h]
    exact Measurable.iInf hg_meas
  have hg_anti : ∀ c, Antitone (fun n ↦ g n c) := by
    intro c n n' hnn'
    apply biSup_mono
    intro t ht
    refine ⟨ht.1, lt_of_lt_of_le ht.2 ?_⟩
    have h1 : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
    gcongr
  let S : ℕ → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun n ↦
    {c | c ∈ D ∧ ((n : ℝ≥0∞) + 1)⁻¹ < theta c ∧ g n c ≤ (n : ℝ≥0∞) + 1}
  have hS_meas : ∀ n, MeasurableSet (S n) := by
    intro n
    exact hD.inter ((measurableSet_lt measurable_const htheta_meas).inter
      (measurableSet_le (hg_meas n) measurable_const))
  have hsub : {c | c ∈ D ∧
      0 < limsup (fun t : ℝ ↦ psi (ball c t) / ENNReal.ofReal (t ^ (m + 1))) (𝓝[>] 0) ∧
      limsup (fun t : ℝ ↦ psi (ball c t) / ENNReal.ofReal (t ^ (m + 1))) (𝓝[>] 0) < ⊤} ⊆
      ⋃ n, S n := by
    rintro c ⟨hcD, hpos, hfin⟩
    change theta c < ⊤ at hfin
    change 0 < theta c at hpos
    rw [htheta c] at hfin
    obtain ⟨n0, hn0⟩ := iInf_lt_iff.1 hfin
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hn0.ne
    obtain ⟨n1, hn1⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
    set n := max n0 (max N n1) with hn
    refine mem_iUnion.2 ⟨n, hcD, ?_, ?_⟩
    · refine lt_of_le_of_lt ?_ hn1
      apply ENNReal.inv_le_inv.2
      have : n1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
      have : (n1 : ℝ≥0∞) ≤ n := by exact_mod_cast this
      exact this.trans le_self_add
    · calc g n c ≤ g n0 c := hg_anti c (le_max_left _ _)
        _ ≤ N := hN.le
        _ ≤ (n : ℝ≥0∞) := by
          have : N ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
          exact_mod_cast this
        _ ≤ (n : ℝ≥0∞) + 1 := le_self_add
  have hS_null : ∀ n, (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) (S n) = 0 := by
    intro n
    by_contra hne
    obtain ⟨K, hKS, hKc, hKpos⟩ := (hS_meas n).exists_lt_isCompact (pos_iff_ne_zero.2 hne)
    have hpsiK : psi K = 0 := measure_mono_null (fun x hx ↦ (hKS hx).1) hpsiD
    have hbound : ∀ z ∈ K, ∀ tau ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
        psi (ball z tau) ≤ ((n : ℝ≥0∞) + 1) * ENNReal.ofReal (tau ^ (m + 1)) := by
      intro z hz tau htau
      have h1 : psi (ball z tau) / ENNReal.ofReal (tau ^ (m + 1)) ≤ g n z :=
        le_iSup₂ (f := fun t (_ : t ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))) ↦
          psi (ball z t) / ENNReal.ofReal (t ^ (m + 1))) tau htau
      have h2 := h1.trans (hKS hz).2.2
      rwa [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 (pow_pos htau.1 _)).ne')
        (Or.inl ENNReal.ofReal_ne_top)] at h2
    have hae := mickle_rado_density_zero m psi K ((n : ℝ≥0∞) + 1)
      (1 / ((n : ℝ) + 1)) hKc.isClosed hpsiK (by simp) (by positivity) hbound
    obtain ⟨c, hcK, hc0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hKpos.ne' hae
    have h3 : ((n : ℝ≥0∞) + 1)⁻¹ < theta c := (hKS hcK).2.1
    change _ < limsup _ _ at h3
    rw [hc0] at h3
    exact (ENNReal.not_lt_zero h3).elim
  exact measure_mono_null hsub (measure_iUnion_null hS_null)

private theorem bf_limsup_sup_measurable
    (Z Y : Type) [MeasurableSpace Z] [MeasurableSpace Y] (k : ℕ) (mu : Measure Y) (delta : ℝ)
    (G : ℝ → ℝ → Set (Z × Y)) (hmu : SFinite mu) (hG : ∀ r s, MeasurableSet (G r s))
    (hmono : ∀ r s s', s ≤ s' → G r s ⊆ G r s')
    (hcont : ∀ r s, 0 < r → G r s = ⋃ r' ∈ Ioo (0 : ℝ) r, G r' s) :
    Measurable (fun z : Z ↦ limsup (fun s : ℝ ↦ ⨆ r ∈ Ioo (0 : ℝ) delta,
      mu {y | (z, y) ∈ G r s} / ENNReal.ofReal ((r * s) ^ k)) (𝓝[>] 0)) := by
  let g : Z → ℝ → ℝ → ℝ≥0∞ := fun z r s ↦ mu {y | (z, y) ∈ G r s}
  let F : Z → ℝ → ℝ≥0∞ := fun z s ↦ ⨆ r ∈ Ioo (0 : ℝ) delta, g z r s / ENNReal.ofReal ((r * s) ^ k)
  change Measurable fun z ↦ limsup (F z) (𝓝[>] 0)
  have hgm : ∀ r s, Measurable fun z ↦ g z r s := fun r s ↦
    measurable_measure_prodMk_left (hG r s)
  have hGr : ∀ s r1 r2, 0 < r1 → r1 ≤ r2 → G r1 s ⊆ G r2 s := by
    intro s r1 r2 h1 h12
    rcases h12.lt_or_eq with h | rfl
    · rw [hcont r2 s (h1.trans h)]
      exact subset_biUnion_of_mem (u := fun r' ↦ G r' s) ⟨h1, h⟩
    · exact le_rfl
  have hFq : ∀ z s, 0 < s → F z s = ⨆ q : ℚ, ⨆ (_ : (q : ℝ) ∈ Ioo (0 : ℝ) delta),
      g z q s / ENNReal.ofReal (((q : ℝ) * s) ^ k) := by
    intro z s hs
    apply le_antisymm
    · refine iSup₂_le fun r hr ↦ ?_
      have hU : {y | (z, y) ∈ G r s} =
          ⋃ q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < r}, {y | (z, y) ∈ G (q.1 : ℝ) s} := by
        ext y
        simp only [mem_iUnion, mem_ofPred_eq]
        constructor
        · intro hy
          rw [hcont r s hr.1] at hy
          simp only [mem_iUnion] at hy
          obtain ⟨r', hr', hy'⟩ := hy
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hr'.2
          exact ⟨⟨q, hr'.1.trans hq1, hq2⟩, hGr s r' q hr'.1 hq1.le hy'⟩
        · rintro ⟨q, hy⟩
          exact hGr s q r q.2.1 q.2.2.le hy
      have hdir : Directed (· ⊆ ·)
          (fun q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < r} ↦ {y | (z, y) ∈ G (q.1 : ℝ) s}) := by
        intro q1 q2
        refine ⟨⟨max q1.1 q2.1, ?_, ?_⟩, ?_, ?_⟩
        · exact lt_of_lt_of_le q1.2.1 (by exact_mod_cast le_max_left q1.1 q2.1)
        · rw [Rat.cast_max]; exact max_lt q1.2.2 q2.2.2
        · intro y hy
          exact hGr s q1.1 _ q1.2.1 (by exact_mod_cast le_max_left q1.1 q2.1) hy
        · intro y hy
          exact hGr s q2.1 _ q2.2.1 (by exact_mod_cast le_max_right q1.1 q2.1) hy
      have hgr : g z r s = ⨆ q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < r}, g z (q.1 : ℝ) s := by
        change mu {y | (z, y) ∈ G r s} = _
        rw [hU]
        exact hdir.measure_iUnion
      rw [hgr, ENNReal.iSup_div]
      refine iSup_le fun q ↦ ?_
      refine le_trans ?_ (le_iSup₂ (f := fun (q : ℚ) (_ : (q : ℝ) ∈ Ioo (0 : ℝ) delta) ↦
        g z q s / ENNReal.ofReal (((q : ℝ) * s) ^ k)) q.1 ⟨q.2.1, q.2.2.trans hr.2⟩)
      apply ENNReal.div_le_div_left
      apply ENNReal.ofReal_le_ofReal
      apply pow_le_pow_left₀ (mul_pos q.2.1 hs).le
      exact mul_le_mul_of_nonneg_right q.2.2.le hs.le
    · refine iSup_le fun q ↦ iSup_le fun hq ↦ ?_
      exact le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) delta) ↦ g z r s / ENNReal.ofReal ((r * s) ^ k))
        (q : ℝ) hq
  have hFm : ∀ s, 0 < s → Measurable fun z ↦ F z s := by
    intro s hs
    have : (fun z ↦ F z s) = fun z ↦ ⨆ q : ℚ, ⨆ (_ : (q : ℝ) ∈ Ioo (0 : ℝ) delta),
        g z q s / ENNReal.ofReal (((q : ℝ) * s) ^ k) := funext fun z ↦ hFq z s hs
    rw [this]
    exact Measurable.iSup fun q ↦ Measurable.iSup fun _ ↦ (hgm q s).div_const _
  have hscale : ∀ z s s', 0 < s → s ≤ s' → F z s ≤ ENNReal.ofReal ((s' / s) ^ k) * F z s' := by
    intro z s s' hs hss'
    refine iSup₂_le fun r hr ↦ ?_
    have hs' : 0 < s' := hs.trans_le hss'
    have h1 : g z r s ≤ g z r s' := measure_mono (fun y hy ↦ hmono r s s' hss' hy)
    have hA : ENNReal.ofReal ((r * s') ^ k) =
        ENNReal.ofReal ((s' / s) ^ k) * ENNReal.ofReal ((r * s) ^ k) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      congr 2
      field_simp
    have hc0 : ENNReal.ofReal ((s' / s) ^ k) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    calc g z r s / ENNReal.ofReal ((r * s) ^ k)
        ≤ g z r s' / ENNReal.ofReal ((r * s) ^ k) := ENNReal.div_le_div_right h1 _
      _ = ENNReal.ofReal ((s' / s) ^ k) * (g z r s' / ENNReal.ofReal ((r * s') ^ k)) := by
          rw [hA, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hc0 ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal ((s' / s) ^ k) * F z s' := by
          gcongr
          exact le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) delta) ↦
            g z r s' / ENNReal.ofReal ((r * s') ^ k)) r hr
  have hsupq : ∀ z (eps : ℝ), 0 < eps → ⨆ s ∈ Ioo (0 : ℝ) eps, F z s =
      ⨆ q : ℚ, ⨆ (_ : (q : ℝ) ∈ Ioo (0 : ℝ) eps), F z q := by
    intro z eps heps
    apply le_antisymm
    · refine iSup₂_le fun s hs ↦ ?_
      have hn : ∀ n : ℕ, F z s ≤ ENNReal.ofReal ((1 + 1 / ((n : ℝ) + 1)) ^ k) *
          ⨆ q : ℚ, ⨆ (_ : (q : ℝ) ∈ Ioo (0 : ℝ) eps), F z q := by
        intro n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hlt : s < min eps (s * (1 + 1 / ((n : ℝ) + 1))) := by
          refine lt_min hs.2 ?_
          have := mul_pos hs.1 hpos
          nlinarith
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        have hqeps : (q : ℝ) < eps := hq2.trans_le (min_le_left _ _)
        have hq0 : 0 < (q : ℝ) := hs.1.trans hq1
        calc F z s ≤ ENNReal.ofReal (((q : ℝ) / s) ^ k) * F z q := hscale z s q hs.1 hq1.le
          _ ≤ ENNReal.ofReal ((1 + 1 / ((n : ℝ) + 1)) ^ k) *
              ⨆ q : ℚ, ⨆ (_ : (q : ℝ) ∈ Ioo (0 : ℝ) eps), F z q := by
            gcongr ?_ * ?_
            · apply ENNReal.ofReal_le_ofReal
              apply pow_le_pow_left₀ (div_pos hq0 hs.1).le
              rw [div_le_iff₀ hs.1]
              have := hq2.trans_le (min_le_right _ _)
              linarith
            · exact le_iSup₂ (f := fun (q : ℚ) (_ : (q : ℝ) ∈ Ioo (0 : ℝ) eps) ↦ F z q) q
                ⟨hq0, hqeps⟩
      have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 + 1 / ((n : ℝ) + 1)) ^ k)) atTop
          (nhds 1) := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.tendsto_ofReal
        have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).pow k
        simpa using this
      have htend := ENNReal.Tendsto.mul_const h1
        (Or.inl one_ne_zero) (b := ⨆ q : ℚ, ⨆ (_ : (q : ℝ) ∈ Ioo (0 : ℝ) eps), F z q)
      rw [one_mul] at htend
      exact ge_of_tendsto' htend hn
    · refine iSup_le fun q ↦ iSup_le fun hq ↦ ?_
      exact le_iSup₂ (f := fun s (_ : s ∈ Ioo (0 : ℝ) eps) ↦ F z s) (q : ℝ) hq
  have hform : ∀ z, limsup (F z) (𝓝[>] 0) = ⨅ n : ℕ, ⨆ q : ℚ,
      ⨆ (_ : (q : ℝ) ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))), F z q := by
    intro z
    rw [mickle_rado_limsup_eq_iInf (F z)]
    congr 1
    funext n
    exact hsupq z _ (by positivity)
  rw [funext hform]
  exact Measurable.iInf fun n ↦ Measurable.iSup fun q ↦ Measurable.iSup fun hq ↦ hFm q hq.1

private theorem bf_witness_set_measurable
    (N m : ℕ) (E : Set (EuclideanSpace ℝ (Fin N))) (delta : ℝ) (hE : IsSigmaCompact E) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin N) × (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) |
      ∃ x ∈ E, x ≠ p.1 ∧ dist x p.1 < delta ∧
        (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (p.2 i) x) :
          EuclideanSpace ℝ (Fin (m + 1))) =
        (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (p.2 i) p.1) :
          EuclideanSpace ℝ (Fin (m + 1)))} := by
  obtain ⟨K, hK, hKE⟩ := hE
  have hLc : Continuous (fun q : EuclideanSpace ℝ (Fin N) ×
      (EuclideanSpace ℝ (Fin N) × (Fin (m + 1) → EuclideanSpace ℝ (Fin N))) ↦
      (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (q.2.2 i) q.1) :
        EuclideanSpace ℝ (Fin (m + 1)))) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    exact ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).inner continuous_fst
  have hLc' : Continuous (fun q : EuclideanSpace ℝ (Fin N) ×
      (EuclideanSpace ℝ (Fin N) × (Fin (m + 1) → EuclideanSpace ℝ (Fin N))) ↦
      (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (q.2.2 i) q.2.1) :
        EuclideanSpace ℝ (Fin (m + 1)))) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    exact ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).inner
      (continuous_fst.comp continuous_snd)
  let C : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin N) ×
      (EuclideanSpace ℝ (Fin N) × (Fin (m + 1) → EuclideanSpace ℝ (Fin N)))) := fun n l ↦
    (K n ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin N) ×
      (Fin (m + 1) → EuclideanSpace ℝ (Fin N))) l) ∩
      ({q | 1 / ((l : ℝ) + 1) ≤ dist q.1 q.2.1} ∩
        {q | dist q.1 q.2.1 ≤ delta - 1 / ((l : ℝ) + 1)} ∩
        {q | (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (q.2.2 i) q.1) :
            EuclideanSpace ℝ (Fin (m + 1))) =
          (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (q.2.2 i) q.2.1) :
            EuclideanSpace ℝ (Fin (m + 1)))})
  have hCc : ∀ n l, IsCompact (C n l) := by
    intro n l
    refine ((hK n).prod (isCompact_closedBall _ _)).inter_right ?_
    refine ((isClosed_le continuous_const ?_).inter (isClosed_le ?_ continuous_const)).inter
      (isClosed_eq hLc hLc')
    · exact continuous_fst.dist (continuous_fst.comp continuous_snd)
    · exact continuous_fst.dist (continuous_fst.comp continuous_snd)
  have key : {p : EuclideanSpace ℝ (Fin N) × (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) |
      ∃ x ∈ E, x ≠ p.1 ∧ dist x p.1 < delta ∧
        (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (p.2 i) x) :
          EuclideanSpace ℝ (Fin (m + 1))) =
        (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (p.2 i) p.1) :
          EuclideanSpace ℝ (Fin (m + 1)))} =
      ⋃ n, ⋃ l : ℕ, Prod.snd '' C n l := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨x, hxE, hxa, hxdelta, hL⟩
      rw [← hKE, mem_iUnion] at hxE
      obtain ⟨n, hn⟩ := hxE
      have hd0 : 0 < dist x p.1 := dist_pos.2 hxa
      have hmin : 0 < min (dist x p.1) (delta - dist x p.1) := lt_min hd0 (by linarith)
      obtain ⟨l1, hl1⟩ := exists_nat_one_div_lt hmin
      obtain ⟨l2, hl2⟩ := exists_nat_ge ‖p‖
      refine ⟨n, max l1 l2, (x, p), ?_, rfl⟩
      have hle : 1 / ((max l1 l2 : ℕ) + 1 : ℝ) ≤ 1 / ((l1 : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (l1 : ℝ) ≤ ((max l1 l2 : ℕ) : ℝ) := by exact_mod_cast le_max_left l1 l2
        linarith
      have h1 := lt_of_le_of_lt hle hl1
      refine ⟨⟨hn, ?_⟩, ⟨?_, ?_⟩, hL⟩
      · rw [mem_closedBall, dist_zero_right]
        exact hl2.trans (by exact_mod_cast le_max_right l1 l2)
      · exact (h1.trans_le (min_le_left _ _)).le
      · have := h1.trans_le (min_le_right _ _)
        simp only [mem_ofPred_eq]
        linarith
    · rintro ⟨n, l, q, ⟨⟨hq1, -⟩, ⟨hd1, hd2⟩, hL⟩, rfl⟩
      refine ⟨q.1, ?_, ?_, ?_, hL⟩
      · rw [← hKE]; exact mem_iUnion.2 ⟨n, hq1⟩
      · intro h
        have : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
        simp only [mem_ofPred_eq, h, dist_self] at hd1
        linarith
      · have : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
        simp only [mem_ofPred_eq] at hd2
        linarith
  rw [key]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun l ↦
    ((hCc n l).image continuous_snd).measurableSet

private theorem bf_cone_ratio_measurable
    (N m : ℕ) (mu : Measure (EuclideanSpace ℝ (Fin N))) (delta : ℝ) (hmu : SFinite mu) :
    Measurable (fun p : EuclideanSpace ℝ (Fin N) × (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) ↦
      limsup (fun s : ℝ ↦ ⨆ r ∈ Ioo (0 : ℝ) delta, mu {x | dist x p.1 < r ∧
        ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (p.2 i) (x - p.1)) :
          EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖x - p.1‖} /
        ENNReal.ofReal ((r * s) ^ (m + 1))) (𝓝[>] 0)) := by
  refine bf_limsup_sup_measurable
    (EuclideanSpace ℝ (Fin N) × (Fin (m + 1) → EuclideanSpace ℝ (Fin N)))
    (EuclideanSpace ℝ (Fin N)) (m + 1) mu delta (fun r s ↦ {q | dist q.2 q.1.1 < r ∧
      ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (q.1.2 i) (q.2 - q.1.1)) :
        EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖q.2 - q.1.1‖}) hmu ?_ ?_ ?_
  · intro r s
    have hL : Continuous fun q : (EuclideanSpace ℝ (Fin N) ×
        (Fin (m + 1) → EuclideanSpace ℝ (Fin N))) × EuclideanSpace ℝ (Fin N) ↦
        ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (q.1.2 i) (q.2 - q.1.1)) :
          EuclideanSpace ℝ (Fin (m + 1)))‖ :=
      continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).inner
          (continuous_snd.sub (continuous_fst.comp continuous_fst))))
    have hd : Continuous fun q : (EuclideanSpace ℝ (Fin N) ×
        (Fin (m + 1) → EuclideanSpace ℝ (Fin N))) × EuclideanSpace ℝ (Fin N) ↦
        dist q.2 q.1.1 :=
      by fun_prop
    have hn : Continuous fun q : (EuclideanSpace ℝ (Fin N) ×
        (Fin (m + 1) → EuclideanSpace ℝ (Fin N))) × EuclideanSpace ℝ (Fin N) ↦
        s * ‖q.2 - q.1.1‖ := by fun_prop
    exact ((isOpen_lt hd continuous_const).inter (isOpen_lt hL hn)).measurableSet
  · intro r s s' hss' q hq
    exact ⟨hq.1, hq.2.trans_le (by gcongr)⟩
  · intro r s hr
    ext q
    simp only [mem_iUnion, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(dist q.2 q.1.1 + r) / 2, ⟨by positivity, by linarith⟩, by linarith, h2⟩
    · rintro ⟨r', ⟨-, hr'r⟩, h1, h2⟩
      exact ⟨h1.trans hr'r, h2⟩

private theorem bf_cone_ratio_reduction
    (N m : ℕ) (mu : Measure (EuclideanSpace ℝ (Fin N))) (delta : ℝ)
    (a : EuclideanSpace ℝ (Fin N)) (v : Fin (m + 1) → EuclideanSpace ℝ (Fin N)) :
    (limsup (fun s : ℝ ↦ ⨆ r ∈ Ioo (0 : ℝ) delta, mu {x | dist x a < r ∧
        ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (x - a)) :
          EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖x - a‖} /
        ENNReal.ofReal ((r * s) ^ (m + 1))) (𝓝[>] 0) = 0 →
      ∀ eta : ℝ, 0 < eta → ∃ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) delta,
        mu {x | dist x a < r ∧
          ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (x - a)) :
            EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖x - a‖} ≤
          ENNReal.ofReal (eta * (r * s) ^ (m + 1))) ∧
    (limsup (fun s : ℝ ↦ ⨆ r ∈ Ioo (0 : ℝ) delta, mu {x | dist x a < r ∧
        ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (x - a)) :
          EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖x - a‖} /
        ENNReal.ofReal ((r * s) ^ (m + 1))) (𝓝[>] 0) = ⊤ →
      dimensionalUpperDensity (Measure.map (fun x : EuclideanSpace ℝ (Fin N) ↦
        (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) x) :
          EuclideanSpace ℝ (Fin (m + 1)))) mu).toOuterMeasure
        ((m + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) univ
        (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) a) :
          EuclideanSpace ℝ (Fin (m + 1))) = ⊤) := by
  set X : ℝ → ℝ → Set (EuclideanSpace ℝ (Fin N)) := fun r s ↦ {x | dist x a < r ∧
    ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (x - a)) :
      EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖x - a‖}
  set F : ℝ → ℝ≥0∞ := fun s ↦
    ⨆ r ∈ Ioo (0 : ℝ) delta, mu (X r s) / ENNReal.ofReal ((r * s) ^ (m + 1)) with hF
  constructor
  · intro h0 eta heta
    have hlt : limsup F (𝓝[>] 0) < ENNReal.ofReal eta := by
      rw [h0]; exact ENNReal.ofReal_pos.2 heta
    obtain ⟨s, hs1, hs2⟩ :=
      ((eventually_lt_of_limsup_lt hlt).and (Ioo_mem_nhdsGT one_pos)).exists
    refine ⟨s, hs2, fun r hr ↦ ?_⟩
    have hpos : 0 < (r * s) ^ (m + 1) := pow_pos (mul_pos hr.1 hs2.1) _
    have h3 : mu (X r s) / ENNReal.ofReal ((r * s) ^ (m + 1)) < ENNReal.ofReal eta :=
      (le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) delta) ↦
        mu (X r s) / ENNReal.ofReal ((r * s) ^ (m + 1))) r hr).trans_lt hs1
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hpos).ne') (Or.inl ENNReal.ofReal_ne_top)]
      at h3
    rw [ENNReal.ofReal_mul heta.le]
    exact h3.le
  · intro htop
    set L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (m + 1)) := fun x ↦
      (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) x) :
        EuclideanSpace ℝ (Fin (m + 1))) with hL
    have hLc : Continuous L :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_const.inner continuous_id)
    have hLsub : ∀ x y, L x - L y = L (x - y) := by
      intro x y
      simp only [hL, ← WithLp.toLp_sub]
      congr 1
      funext i
      simp [inner_sub_right]
    set omega := realUnitBallVolume ((m + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) with homega
    have homega0 : omega ≠ 0 := (realUnitBallVolume_pos (Nat.cast_nonneg _)).ne'
    have homegat : omega ≠ ⊤ := realUnitBallVolume_ne_top _ (Nat.cast_nonneg _)
    have hdelta : 0 < delta := by
      by_contra hdelta
      have hF0 : F = fun _ ↦ 0 := by
        funext s
        rw [hF, Ioo_eq_empty (not_lt.2 (not_lt.1 hdelta))]
        simp
      rw [hF0, limsup_const] at htop
      exact ENNReal.zero_ne_top htop
    unfold dimensionalUpperDensity
    refine ENNReal.eq_top_of_forall_nnreal_le fun b ↦ ?_
    refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [(nhdsGT_basis (0 : ℝ)).frequently_iff]
    intro rho0 hrho0
    have hLam : (b : ℝ≥0∞) * omega < limsup F (𝓝[>] 0) := by
      rw [htop]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 homegat)
    obtain ⟨s, hs1, hs2⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault) hLam).and_eventually
      (Ioo_mem_nhdsGT (div_pos hrho0 hdelta))).exists
    obtain ⟨r, hr, hrs⟩ := lt_biSup_iff.1 hs1
    have hrs0 : 0 < r * s := mul_pos hr.1 hs2.1
    have hrsrho : r * s < rho0 := by
      have h1 : r * s < delta * (rho0 / delta) := mul_lt_mul'' hr.2 hs2.2 hr.1.le hs2.1.le
      rwa [mul_div_cancel₀ _ hdelta.ne'] at h1
    refine ⟨r * s, ⟨hrs0, hrsrho⟩, ?_⟩
    have hpos : 0 < (r * s) ^ (m + 1) := pow_pos hrs0 _
    have hsub : X r s ⊆ L ⁻¹' closedBall (L a) (r * s) := by
      intro x hx
      simp only [mem_preimage, mem_closedBall, dist_eq_norm, hLsub]
      have h1 : ‖x - a‖ < r := by rw [← dist_eq_norm]; exact hx.1
      calc ‖L (x - a)‖ ≤ s * ‖x - a‖ := hx.2.le
        _ ≤ s * r := by gcongr; exact hs2.1.le
        _ = r * s := mul_comm _ _
    have hmap :
        mu (X r s) ≤ (Measure.map L mu).toOuterMeasure (univ ∩ closedBall (L a) (r * s)) := by
      rw [Measure.coe_toOuterMeasure, univ_inter,
        Measure.map_apply hLc.measurable isClosed_closedBall.measurableSet]
      exact measure_mono hsub
    unfold dimensionalDensityQuotient
    rw [ENNReal.ofReal_rpow_of_nonneg hrs0.le (by positivity), Real.rpow_natCast,
      ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero homega0 (ENNReal.ofReal_pos.2 hpos).ne'))
        (Or.inl (ENNReal.mul_ne_top homegat ENNReal.ofReal_ne_top))]
    refine le_trans ?_ hmap
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.2 hpos).ne')
      (Or.inl ENNReal.ofReal_ne_top)] at hrs
    rw [← mul_assoc]
    exact hrs.le

private theorem bf_fibre_cone_comparison
    (N m : ℕ) (mu : Measure (EuclideanSpace ℝ (Fin N))) (delta : ℝ)
    (a : EuclideanSpace ℝ (Fin N)) (u : Fin (m + 1) → EuclideanSpace ℝ (Fin N)) :
    (∀ j : Fin N, limsup (fun t : ℝ ↦ ⨆ r ∈ Ioo (0 : ℝ) delta, mu (ball a r ∩ {x | x ≠ a ∧
      ∃ c ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t,
        (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
          inner ℝ (u i + c i • EuclideanSpace.single j (1 : ℝ)) (x - a)) :
          EuclideanSpace ℝ (Fin (m + 1))) = 0}) /
        ENNReal.ofReal ((r * t) ^ (m + 1))) (𝓝[>] 0) ≤
      limsup (fun s : ℝ ↦ ⨆ r ∈ Ioo (0 : ℝ) delta, mu {x | dist x a < r ∧
        ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (u i) (x - a)) :
          EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖x - a‖} /
        ENNReal.ofReal ((r * s) ^ (m + 1))) (𝓝[>] 0)) ∧
    limsup (fun s : ℝ ↦ ⨆ r ∈ Ioo (0 : ℝ) delta, mu {x | dist x a < r ∧
        ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (u i) (x - a)) :
          EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖x - a‖} /
        ENNReal.ofReal ((r * s) ^ (m + 1))) (𝓝[>] 0) ≤
      ENNReal.ofReal (Real.sqrt (N : ℝ) ^ (m + 1)) * ∑ j : Fin N,
        limsup (fun t : ℝ ↦ ⨆ r ∈ Ioo (0 : ℝ) delta, mu (ball a r ∩ {x | x ≠ a ∧
          ∃ c ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t,
            (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
              inner ℝ (u i + c i • EuclideanSpace.single j (1 : ℝ)) (x - a)) :
              EuclideanSpace ℝ (Fin (m + 1))) = 0}) /
          ENNReal.ofReal ((r * t) ^ (m + 1))) (𝓝[>] 0) := by
  let L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y ↦ (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (u i) y) :
      EuclideanSpace ℝ (Fin (m + 1)))
  let K : Fin N → ℝ → Set (EuclideanSpace ℝ (Fin N)) := fun j t ↦
    {x | x ≠ a ∧ ∃ c ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t,
      (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
        inner ℝ (u i + c i • EuclideanSpace.single j (1 : ℝ)) (x - a)) :
        EuclideanSpace ℝ (Fin (m + 1))) = 0}
  let X : ℝ → ℝ → Set (EuclideanSpace ℝ (Fin N)) :=
    fun r s ↦ {x | dist x a < r ∧ ‖L (x - a)‖ < s * ‖x - a‖}
  let F : ℝ → ℝ≥0∞ :=
    fun s ↦ ⨆ r ∈ Ioo (0 : ℝ) delta, mu (X r s) / ENNReal.ofReal ((r * s) ^ (m + 1))
  let Fj : Fin N → ℝ → ℝ≥0∞ :=
    fun j t ↦ ⨆ r ∈ Ioo (0 : ℝ) delta, mu (ball a r ∩ K j t) / ENNReal.ofReal ((r * t) ^ (m + 1))
  change (∀ j, limsup (Fj j) (𝓝[>] 0) ≤ limsup F (𝓝[>] 0)) ∧
    limsup F (𝓝[>] 0) ≤ ENNReal.ofReal (Real.sqrt (N : ℝ) ^ (m + 1)) *
      ∑ j : Fin N, limsup (Fj j) (𝓝[>] 0)
  have hfib : ∀ (j : Fin N) (c : EuclideanSpace ℝ (Fin (m + 1)))
      (y : EuclideanSpace ℝ (Fin N)),
      (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
        inner ℝ (u i + c i • EuclideanSpace.single j (1 : ℝ)) y) :
        EuclideanSpace ℝ (Fin (m + 1))) =
        L y + (y j) • c := by
    intro j c y
    ext i
    simp [L, inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left, mul_comm]
  have hincl2 : ∀ (j : Fin N) (r t : ℝ), 0 < t → ball a r ∩ K j t ⊆ X r t := by
    rintro j r t _ht x ⟨hxr, hxa, c, hc, hx0⟩
    refine ⟨hxr, ?_⟩
    rw [hfib] at hx0
    have hL : L (x - a) = -((x - a) j • c) := eq_neg_of_add_eq_zero_left hx0
    rw [hL, norm_neg, norm_smul]
    have hy : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hxa)
    have hc' : ‖c‖ < t := by simpa using hc
    have hyj : ‖(x - a) j‖ ≤ ‖x - a‖ := PiLp.norm_apply_le _ _
    calc ‖(x - a) j‖ * ‖c‖ ≤ ‖x - a‖ * ‖c‖ := by gcongr
      _ < ‖x - a‖ * t := mul_lt_mul_of_pos_left hc' hy
      _ = t * ‖x - a‖ := mul_comm _ _
  refine ⟨fun j ↦ ?_, ?_⟩
  · refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [self_mem_nhdsWithin] with t _
    refine iSup₂_mono fun r _ ↦ ?_
    exact ENNReal.div_le_div_right (measure_mono (hincl2 j r t ‹_›)) _
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have hF0 : F = fun _ ↦ 0 := by
        funext s
        have hX : ∀ r, X r s = ∅ := by
          intro r
          ext x
          have hxa : x - a = 0 := Subsingleton.elim _ _
          simp [X, hxa]
        simp [F, hX]
      rw [hF0, limsup_const]
      exact zero_le
    · set sigma : ℝ := Real.sqrt (N : ℝ) with hsigmadef
      have hsigma : 0 < sigma := Real.sqrt_pos.2 (by exact_mod_cast hN)
      have hsigmasq : sigma ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
      have hincl1 : ∀ r s, 0 < s → X r s ⊆ ⋃ j, ball a r ∩ K j (sigma * s) := by
        rintro r s hs x ⟨hxr, hx⟩
        set y := x - a with hydef
        have hy : 0 < ‖y‖ := by
          rcases (norm_nonneg y).lt_or_eq with h | h
          · exact h
          · exfalso
            rw [← h, mul_zero] at hx
            exact (norm_nonneg _).not_gt hx
        obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ‖y j‖)
          (Finset.univ_nonempty_iff.2 ⟨⟨0, hN⟩⟩)
        have hsq : ‖y‖ ^ 2 ≤ (sigma * ‖y j‖) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, mul_pow, hsigmasq]
          calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin N, ‖y j‖ ^ 2 :=
                Finset.sum_le_sum fun i _ ↦
                  pow_le_pow_left₀ (norm_nonneg _) (hj i (Finset.mem_univ i)) 2
            _ = (N : ℝ) * ‖y j‖ ^ 2 := by simp
        have hle : ‖y‖ ≤ sigma * ‖y j‖ :=
          (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
        have hyj : 0 < ‖y j‖ := by
          by_contra hcon
          have : ‖y j‖ = 0 := le_antisymm (not_lt.1 hcon) (norm_nonneg _)
          rw [this, mul_zero] at hle
          linarith
        have hyj0 : y j ≠ 0 := norm_pos_iff.1 hyj
        refine mem_iUnion.2 ⟨j, mem_ball.2 hxr, ?_, (-(y j)⁻¹) • L y, ?_, ?_⟩
        · intro h
          rw [hydef, h, sub_self, norm_zero] at hy
          exact lt_irrefl _ hy
        · rw [mem_ball_zero_iff, norm_smul, norm_neg, norm_inv]
          rw [inv_mul_lt_iff₀ hyj]
          calc ‖L y‖ < s * ‖y‖ := hx
            _ ≤ s * (sigma * ‖y j‖) := by gcongr
            _ = ‖y j‖ * (sigma * s) := by ring
        · rw [hfib, smul_smul, mul_neg, mul_inv_cancel₀ hyj0, neg_smul, one_smul, add_neg_cancel]
      have hpt : ∀ s, 0 < s → F s ≤ ENNReal.ofReal (sigma ^ (m + 1)) * ∑ j, Fj j (sigma * s) := by
        intro s hs
        refine iSup₂_le fun r hr ↦ ?_
        have hc0 : ENNReal.ofReal (sigma ^ (m + 1)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
        have hA : ENNReal.ofReal ((r * (sigma * s)) ^ (m + 1)) =
            ENNReal.ofReal (sigma ^ (m + 1)) * ENNReal.ofReal ((r * s) ^ (m + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
          congr 2
          ring
        calc mu (X r s) / ENNReal.ofReal ((r * s) ^ (m + 1))
            ≤ (∑ j, mu (ball a r ∩ K j (sigma * s))) / ENNReal.ofReal ((r * s) ^ (m + 1)) := by
              refine ENNReal.div_le_div_right ?_ _
              exact (measure_mono (hincl1 r s hs)).trans (measure_iUnion_fintype_le mu _)
          _ = ∑ j, ENNReal.ofReal (sigma ^ (m + 1)) *
                (mu (ball a r ∩ K j (sigma * s)) / ENNReal.ofReal ((r * (sigma * s)) ^ (m + 1))) := by
              rw [ENNReal.sum_div]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hA, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hc0 ENNReal.ofReal_ne_top]
          _ ≤ ∑ j, ENNReal.ofReal (sigma ^ (m + 1)) * Fj j (sigma * s) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              gcongr
              exact le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) delta) ↦
                mu (ball a r ∩ K j (sigma * s)) / ENNReal.ofReal ((r * (sigma * s)) ^ (m + 1))) r hr
          _ = ENNReal.ofReal (sigma ^ (m + 1)) * ∑ j, Fj j (sigma * s) := by rw [Finset.mul_sum]
      have hadd : ∀ (v w : ℝ → ℝ≥0∞), limsup (fun s ↦ v s + w s) (𝓝[>] (0 : ℝ)) ≤
          limsup v (𝓝[>] 0) + limsup w (𝓝[>] 0) := by
        intro v w
        refine ENNReal.le_of_forall_pos_le_add fun eps heps hlt ↦ ?_
        have hv : limsup v (𝓝[>] (0 : ℝ)) < ⊤ := lt_of_le_of_lt le_self_add hlt
        have hw : limsup w (𝓝[>] (0 : ℝ)) < ⊤ := lt_of_le_of_lt le_add_self hlt
        have heps2 : (eps : ℝ≥0∞) / 2 ≠ 0 := by
          simp [ENNReal.div_eq_zero_iff, heps.ne']
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv.ne heps2),
          eventually_lt_of_limsup_lt (ENNReal.lt_add_right hw.ne heps2)] with x h1 h2
        calc v x + w x ≤ (limsup v (𝓝[>] 0) + (eps : ℝ≥0∞) / 2) +
              (limsup w (𝓝[>] 0) + (eps : ℝ≥0∞) / 2) :=
              add_le_add h1.le h2.le
          _ = limsup v (𝓝[>] 0) + limsup w (𝓝[>] 0) + eps := by
              rw [add_add_add_comm, ENNReal.add_halves]
      have hsum : ∀ (S : Finset (Fin N)) (h : Fin N → ℝ → ℝ≥0∞),
          limsup (fun s ↦ ∑ j ∈ S, h j s) (𝓝[>] (0 : ℝ)) ≤ ∑ j ∈ S, limsup (h j) (𝓝[>] 0) := by
        intro S h
        induction S using Finset.induction_on with
        | empty => simp
        | insert j S hj ih =>
          simp only [Finset.sum_insert hj]
          exact (hadd (h j) (fun s ↦ ∑ i ∈ S, h i s)).trans (add_le_add le_rfl ih)
      have hT : Tendsto (fun s : ℝ ↦ sigma * s) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have : Tendsto (fun s : ℝ ↦ sigma * s) (nhds 0) (nhds (sigma * 0)) :=
            ((continuous_const.mul continuous_id).tendsto 0)
          rw [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact mul_pos hsigma hs
      have hcv : ∀ j, limsup (fun s ↦ Fj j (sigma * s)) (𝓝[>] (0 : ℝ)) ≤
          limsup (Fj j) (𝓝[>] 0) := by
        intro j
        calc limsup (fun s ↦ Fj j (sigma * s)) (𝓝[>] (0 : ℝ))
            = limsup (Fj j) (map (fun s : ℝ ↦ sigma * s) (𝓝[>] 0)) := Filter.limsup_comp (Fj j) _ _
          _ ≤ limsup (Fj j) (𝓝[>] 0) :=
              limsup_le_limsup_of_le hT (by isBoundedDefault) (by isBoundedDefault)
      calc limsup F (𝓝[>] 0) ≤
            limsup (fun s ↦ ENNReal.ofReal (sigma ^ (m + 1)) * ∑ j, Fj j (sigma * s)) (𝓝[>] 0) := by
            refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
            filter_upwards [self_mem_nhdsWithin] with s hs
            exact hpt s hs
        _ = ENNReal.ofReal (sigma ^ (m + 1)) *
              limsup (fun s ↦ ∑ j, Fj j (sigma * s)) (𝓝[>] 0) :=
            ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (sigma ^ (m + 1)) *
              ∑ j, limsup (fun s ↦ Fj j (sigma * s)) (𝓝[>] 0) := by
            gcongr
            exact hsum Finset.univ (fun j s ↦ Fj j (sigma * s))
        _ ≤ ENNReal.ofReal (sigma ^ (m + 1)) * ∑ j, limsup (Fj j) (𝓝[>] 0) := by
            gcongr with j
            exact hcv j

private theorem bf_slice_density_null
    (N m : ℕ) (mu : Measure (EuclideanSpace ℝ (Fin N)))
    (E : Set (EuclideanSpace ℝ (Fin N))) (delta : ℝ) (a : EuclideanSpace ℝ (Fin N)) (j : Fin N)
    (hmu : SFinite mu) (hE : IsSigmaCompact E) (hEc : mu Eᶜ = 0) :
    (volume : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin N)))
      {u : Fin (m + 1) → EuclideanSpace ℝ (Fin N) |
        ¬ (∃ x ∈ E, x ≠ a ∧ dist x a < delta ∧
          (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (u i) x) :
            EuclideanSpace ℝ (Fin (m + 1))) =
          (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (u i) a) :
            EuclideanSpace ℝ (Fin (m + 1)))) ∧
        0 < limsup (fun t : ℝ ↦ ⨆ r ∈ Ioo (0 : ℝ) delta, mu (ball a r ∩ {x | x ≠ a ∧
          ∃ c ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t,
            (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
              inner ℝ (u i + c i • EuclideanSpace.single j (1 : ℝ)) (x - a)) :
              EuclideanSpace ℝ (Fin (m + 1))) = 0}) /
          ENNReal.ofReal ((r * t) ^ (m + 1))) (𝓝[>] 0) ∧
        limsup (fun t : ℝ ↦ ⨆ r ∈ Ioo (0 : ℝ) delta, mu (ball a r ∩ {x | x ≠ a ∧
          ∃ c ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t,
            (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
              inner ℝ (u i + c i • EuclideanSpace.single j (1 : ℝ)) (x - a)) :
              EuclideanSpace ℝ (Fin (m + 1))) = 0}) /
          ENNReal.ofReal ((r * t) ^ (m + 1))) (𝓝[>] 0) < ⊤} = 0 := by
  let Lu : (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) → EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin (m + 1)) := fun u y ↦
    (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (u i) y) : EuclideanSpace ℝ (Fin (m + 1)))
  let T3 : (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) → Prop := fun u ↦
    ∃ x ∈ E, x ≠ a ∧ dist x a < delta ∧
      (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (u i) x) :
        EuclideanSpace ℝ (Fin (m + 1))) =
      (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (u i) a) :
        EuclideanSpace ℝ (Fin (m + 1)))
  let Ks : (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) → ℝ → Set (EuclideanSpace ℝ (Fin N)) :=
    fun u t ↦ {x | x ≠ a ∧ ∃ c ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t,
      (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
        inner ℝ (u i + c i • EuclideanSpace.single j (1 : ℝ)) (x - a)) :
        EuclideanSpace ℝ (Fin (m + 1))) = 0}
  let theta : (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) → ℝ≥0∞ := fun u ↦
    limsup (fun t : ℝ ↦ ⨆ r ∈ Ioo (0 : ℝ) delta,
      mu (ball a r ∩ Ks u t) / ENNReal.ofReal ((r * t) ^ (m + 1))) (𝓝[>] 0)
  let B : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) := {u | ¬ T3 u ∧ 0 < theta u ∧ theta u < ⊤}
  change (volume : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin N))) B = 0
  have hfib : ∀ (u : Fin (m + 1) → EuclideanSpace ℝ (Fin N))
      (c : EuclideanSpace ℝ (Fin (m + 1))) (y : EuclideanSpace ℝ (Fin N)),
      (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
        inner ℝ (u i + c i • EuclideanSpace.single j (1 : ℝ)) y) :
        EuclideanSpace ℝ (Fin (m + 1))) = Lu u y + (y j) • c := by
    intro u c y
    ext i
    simp [Lu, inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left, mul_comm]
  have hLsub : ∀ (v : Fin (m + 1) → EuclideanSpace ℝ (Fin N))
      (x y : EuclideanSpace ℝ (Fin N)), Lu v (x - y) = Lu v x - Lu v y := by
    intro v x y
    ext i
    simp [Lu, inner_sub_right]
  have hKs : ∀ u t, 0 < t → Ks u t = {x | ‖Lu u (x - a)‖ < t * ‖(x - a) j‖} ∪
      {x | x ≠ a ∧ (x - a) j = 0 ∧ Lu u (x - a) = 0} := by
    intro u t ht
    ext x
    simp only [Ks, mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨hxa, c, hc, h0⟩
      rw [hfib] at h0
      by_cases hyj : (x - a) j = 0
      · right
        refine ⟨hxa, hyj, ?_⟩
        rw [hyj, zero_smul, add_zero] at h0
        exact h0
      · left
        have hL : Lu u (x - a) = -((x - a) j • c) := eq_neg_of_add_eq_zero_left h0
        rw [hL, norm_neg, norm_smul]
        have hc' : ‖c‖ < t := mem_ball_zero_iff.1 hc
        have hpos : 0 < ‖(x - a) j‖ := norm_pos_iff.2 hyj
        calc ‖(x - a) j‖ * ‖c‖ < ‖(x - a) j‖ * t := mul_lt_mul_of_pos_left hc' hpos
          _ = t * ‖(x - a) j‖ := mul_comm _ _
    · rintro (h | ⟨hxa, hyj, h0⟩)
      · have hyj : (x - a) j ≠ 0 := by
          intro h'
          rw [h', norm_zero, mul_zero] at h
          exact (norm_nonneg _).not_gt h
        have hxa : x ≠ a := by
          intro h'
          apply hyj
          rw [h', sub_self]
          rfl
        refine ⟨hxa, (-((x - a) j)⁻¹) • Lu u (x - a), ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_smul, norm_neg, norm_inv,
            inv_mul_lt_iff₀ (norm_pos_iff.2 hyj)]
          linarith [h]
        · rw [hfib, smul_smul, mul_neg, mul_inv_cancel₀ hyj, neg_smul, one_smul, add_neg_cancel]
      · refine ⟨hxa, 0, mem_ball_self ht, ?_⟩
        rw [hfib, smul_zero, add_zero]
        exact h0
  let G : ℝ → ℝ → Set ((Fin (m + 1) → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N)) :=
    fun r t ↦ {q | q.2 ∈ ball a r ∩ Ks q.1 t}
  have hc1 : Continuous fun q : (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) ×
      EuclideanSpace ℝ (Fin N) ↦ Lu q.1 (q.2 - a) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    exact ((continuous_apply i).comp continuous_fst).inner (continuous_snd.sub continuous_const)
  have hc2 : Continuous fun q : (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) ×
      EuclideanSpace ℝ (Fin N) ↦ (q.2 - a) j :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_snd.sub continuous_const)
  have hGm : ∀ r t, MeasurableSet (G r t) := by
    intro r t
    rcases le_or_gt t 0 with ht | ht
    · have : G r t = ∅ := by
        ext q
        simp only [G, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨-, -, c, hc, -⟩
        rw [ball_eq_empty.2 ht] at hc
        exact hc
      rw [this]
      exact MeasurableSet.empty
    · have : G r t = {q | dist q.2 a < r} ∩ ({q | ‖Lu q.1 (q.2 - a)‖ < t * ‖(q.2 - a) j‖} ∪
          ({q | q.2 ≠ a} ∩ {q | (q.2 - a) j = 0} ∩ {q | Lu q.1 (q.2 - a) = 0})) := by
        ext q
        simp only [G, mem_ofPred_eq, mem_inter_iff, mem_ball]
        rw [hKs q.1 t ht]
        simp only [mem_union, mem_ofPred_eq, mem_inter_iff, and_assoc]
      rw [this]
      refine (isOpen_lt (continuous_snd.dist continuous_const) continuous_const).measurableSet.inter
        (MeasurableSet.union ?_ ?_)
      · exact (isOpen_lt hc1.norm (continuous_const.mul hc2.norm)).measurableSet
      · exact ((isOpen_ne_fun continuous_snd continuous_const).measurableSet.inter
          (isClosed_eq hc2 continuous_const).measurableSet).inter
          (isClosed_eq hc1 continuous_const).measurableSet
  have hGmono : ∀ r t t', t ≤ t' → G r t ⊆ G r t' := by
    rintro r t t' htt' q ⟨hq1, hxa, c, hc, h0⟩
    exact ⟨hq1, hxa, c, ball_subset_ball htt' hc, h0⟩
  have hGcont : ∀ r t, 0 < r → G r t = ⋃ r' ∈ Ioo (0 : ℝ) r, G r' t := by
    intro r t hr
    ext q
    simp only [G, mem_iUnion, mem_ofPred_eq, mem_inter_iff, mem_ball, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(dist q.2 a + r) / 2, ⟨by positivity, by linarith⟩, by linarith, h2⟩
    · rintro ⟨r', ⟨-, hr'r⟩, h1, h2⟩
      exact ⟨h1.trans hr'r, h2⟩
  have hthetam : Measurable theta :=
    bf_limsup_sup_measurable (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))
      (m + 1) mu delta G hmu hGm hGmono hGcont
  have hW := bf_witness_set_measurable N m E delta hE
  have hT3m : MeasurableSet {u : Fin (m + 1) → EuclideanSpace ℝ (Fin N) | ¬ T3 u} :=
    (measurable_const.prodMk measurable_id) hW.compl
  have hBm : MeasurableSet B :=
    hT3m.inter ((measurableSet_lt measurable_const hthetam).inter
      (measurableSet_lt hthetam measurable_const))
  let sh : EuclideanSpace ℝ (Fin (m + 1)) → (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) :=
    fun c i ↦ c i • EuclideanSpace.single j (1 : ℝ)
  have hsh : Continuous sh :=
    continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ i).smul continuous_const
  have hslice : ∀ w : Fin (m + 1) → EuclideanSpace ℝ (Fin N),
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) {c | w + sh c ∈ B} = 0 := by
    intro w
    let KC : Set (EuclideanSpace ℝ (Fin (m + 1))) → Set (EuclideanSpace ℝ (Fin N)) :=
      fun C ↦ {x | x ≠ a ∧ ∃ c ∈ C,
        (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
          inner ℝ (w i + c i • EuclideanSpace.single j (1 : ℝ)) (x - a)) :
          EuclideanSpace ℝ (Fin (m + 1))) = 0}
    have hKCmono : ∀ C1 C2, C1 ⊆ C2 → KC C1 ⊆ KC C2 := by
      rintro C1 C2 h x ⟨hxa, c, hc, h0⟩
      exact ⟨hxa, c, h hc, h0⟩
    have hKCunion : ∀ (s : ℕ → Set (EuclideanSpace ℝ (Fin (m + 1)))),
        KC (⋃ i, s i) = ⋃ i, KC (s i) := by
      intro s
      ext x
      simp only [KC, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨hxa, c, ⟨i, hci⟩, h0⟩
        exact ⟨i, hxa, c, hci, h0⟩
      · rintro ⟨i, hxa, c, hci, h0⟩
        exact ⟨hxa, c, ⟨i, hci⟩, h0⟩
    let psi : OuterMeasure (EuclideanSpace ℝ (Fin (m + 1))) :=
      { measureOf := fun C ↦
          ⨆ r ∈ Ioo (0 : ℝ) delta, mu (ball a r ∩ KC C) / ENNReal.ofReal (r ^ (m + 1))
        empty := by
          have : KC ∅ = ∅ := by
            ext x
            simp [KC]
          simp [this]
        mono := fun {s1 s2} h ↦ iSup₂_mono fun r _ ↦
          ENNReal.div_le_div_right (measure_mono (inter_subset_inter_right _ (hKCmono _ _ h))) _
        iUnion_nat := fun s _ ↦ by
          refine iSup₂_le fun r hr ↦ ?_
          rw [hKCunion, inter_iUnion]
          calc mu (⋃ i, ball a r ∩ KC (s i)) / ENNReal.ofReal (r ^ (m + 1))
              ≤ (∑' i, mu (ball a r ∩ KC (s i))) / ENNReal.ofReal (r ^ (m + 1)) :=
                ENNReal.div_le_div_right (measure_iUnion_le _) _
            _ = ∑' i, mu (ball a r ∩ KC (s i)) / ENNReal.ofReal (r ^ (m + 1)) := by
                simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
            _ ≤ ∑' i, ⨆ r ∈ Ioo (0 : ℝ) delta,
                  mu (ball a r ∩ KC (s i)) / ENNReal.ofReal (r ^ (m + 1)) :=
                ENNReal.tsum_le_tsum fun i ↦ le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) delta) ↦
                  mu (ball a r ∩ KC (s i)) / ENNReal.ofReal (r ^ (m + 1))) r hr }
    have hpsi : ∀ C,
        psi C = ⨆ r ∈ Ioo (0 : ℝ) delta, mu (ball a r ∩ KC C) / ENNReal.ofReal (r ^ (m + 1)) :=
      fun _ ↦ rfl
    have hball : ∀ (c : EuclideanSpace ℝ (Fin (m + 1))) (tau : ℝ),
        psi (ball c tau) = ⨆ tau' ∈ Ioo (0 : ℝ) tau, psi (ball c tau') := by
      intro c tau
      apply le_antisymm
      · rcases le_or_gt tau 0 with htau | htau
        · rw [ball_eq_empty.2 htau, measure_empty]
          exact zero_le
        · rw [hpsi]
          refine iSup₂_le fun r hr ↦ ?_
          let taun : ℕ → ℝ := fun n ↦ tau - tau / ((n : ℝ) + 2)
          have htaun_mono : Monotone taun := by
            intro n n' hnn'
            simp only [taun]
            have : tau / ((n' : ℝ) + 2) ≤ tau / ((n : ℝ) + 2) := by
              apply div_le_div_of_nonneg_left htau.le (by positivity)
              have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
              linarith
            linarith
          have htaun_mem : ∀ n, taun n ∈ Ioo 0 tau := by
            intro n
            have h1 : tau / ((n : ℝ) + 2) < tau := by
              rw [div_lt_iff₀ (by positivity)]
              have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              nlinarith
            have h2 : 0 < tau / ((n : ℝ) + 2) := by positivity
            exact ⟨by simp only [taun]; linarith, by simp only [taun]; linarith⟩
          have hballU : ball c tau = ⋃ n, ball c (taun n) := by
            ext c'
            simp only [mem_ball, mem_iUnion]
            constructor
            · intro hd
              obtain ⟨n, hn⟩ := exists_nat_gt (tau / (tau - dist c' c))
              refine ⟨n, ?_⟩
              simp only [taun]
              have hpos : 0 < tau - dist c' c := by linarith
              have : tau / ((n : ℝ) + 2) < tau - dist c' c := by
                rw [div_lt_iff₀ (by positivity)]
                rw [div_lt_iff₀ hpos] at hn
                nlinarith
              linarith
            · rintro ⟨n, hn⟩
              exact hn.trans (htaun_mem n).2
          have hmono_sets : Monotone (fun n ↦ ball a r ∩ KC (ball c (taun n))) := by
            intro n n' hnn'
            exact inter_subset_inter_right _ (hKCmono _ _ (ball_subset_ball (htaun_mono hnn')))
          have hmeas : mu (ball a r ∩ KC (ball c tau)) =
              ⨆ n, mu (ball a r ∩ KC (ball c (taun n))) := by
            rw [hballU, hKCunion, inter_iUnion]
            exact hmono_sets.measure_iUnion
          rw [hmeas, ENNReal.iSup_div]
          refine iSup_le fun n ↦ ?_
          refine le_trans ?_
            (le_iSup₂ (f := fun tau' (_ : tau' ∈ Ioo (0 : ℝ) tau) ↦ psi (ball c tau'))
              (taun n) (htaun_mem n))
          rw [hpsi]
          exact le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) delta) ↦
            mu (ball a r ∩ KC (ball c (taun n))) / ENNReal.ofReal (r ^ (m + 1))) r hr
      · exact iSup₂_le fun tau' htau' ↦ psi.mono (ball_subset_ball htau'.2.le)
    let D : Set (EuclideanSpace ℝ (Fin (m + 1))) := {c | ¬ T3 (w + sh c)}
    have hDm : MeasurableSet D :=
      (measurable_const.prodMk (continuous_const.add hsh).measurable) hW.compl
    have hpsiD : psi D = 0 := by
      rw [hpsi]
      refine le_antisymm (iSup₂_le fun r hr ↦ ?_) zero_le
      have : mu (ball a r ∩ KC D) = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) hEc
        obtain ⟨hxr, hxa, c, hcD, hx0⟩ := hx
        intro hxE
        apply hcD
        refine ⟨x, hxE, hxa, (mem_ball.1 hxr).trans hr.2, ?_⟩
        have h0 : Lu (w + sh c) (x - a) = 0 := hx0
        rw [hLsub] at h0
        exact sub_eq_zero.1 h0
      rw [this, ENNReal.zero_div]
    have hMR := mickle_rado m psi D hball hDm hpsiD
    have hKCtr : ∀ (c : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ),
        KC (ball c t) = Ks (w + sh c) t := by
      intro c t
      ext x
      simp only [KC, Ks, mem_ofPred_eq]
      constructor
      · rintro ⟨hxa, c', hc', h0⟩
        refine ⟨hxa, c' - c, ?_, ?_⟩
        · rw [mem_ball_zero_iff, ← mem_ball_iff_norm]
          exact hc'
        · have hv : ∀ i, (w + sh c) i + (c' - c) i • EuclideanSpace.single j (1 : ℝ) =
              w i + c' i • EuclideanSpace.single j (1 : ℝ) := by
            intro i
            simp only [sh, Pi.add_apply, PiLp.sub_apply, sub_smul]
            abel
          simp only [hv]
          exact h0
      · rintro ⟨hxa, c'', hc'', h0⟩
        refine ⟨hxa, c + c'', ?_, ?_⟩
        · rw [mem_ball_iff_norm, add_sub_cancel_left, ← mem_ball_zero_iff]
          exact hc''
        · have hv : ∀ i, w i + (c + c'') i • EuclideanSpace.single j (1 : ℝ) =
              (w + sh c) i + c'' i • EuclideanSpace.single j (1 : ℝ) := by
            intro i
            simp only [sh, Pi.add_apply, PiLp.add_apply, add_smul]
            abel
          simp only [hv]
          exact h0
    have hid : ∀ c : EuclideanSpace ℝ (Fin (m + 1)),
        limsup (fun t : ℝ ↦ psi (ball c t) / ENNReal.ofReal (t ^ (m + 1))) (𝓝[>] 0) =
          theta (w + sh c) := by
      intro c
      apply limsup_congr
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      rw [hpsi, ENNReal.iSup_div]
      refine iSup_congr fun r ↦ ?_
      rw [ENNReal.iSup_div]
      refine iSup_congr fun hr ↦ ?_
      rw [hKCtr c t]
      have hr0 : 0 < r := hr.1
      have hA0 : ENNReal.ofReal (r ^ (m + 1)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
        ← ENNReal.mul_inv (Or.inl hA0) (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    refine le_antisymm (le_trans (measure_mono ?_) hMR.le) zero_le
    intro c hc
    refine ⟨hc.1, ?_, ?_⟩
    · rw [hid c]; exact hc.2.1
    · rw [hid c]; exact hc.2.2
  have hP : MeasurableSet ((fun p : (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) ×
      EuclideanSpace ℝ (Fin (m + 1)) ↦ p.1 + sh p.2) ⁻¹' B) :=
    (continuous_fst.add (hsh.comp continuous_snd)).measurable hBm
  have h1 : ((volume : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin N))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))))
      ((fun p : (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) ×
        EuclideanSpace ℝ (Fin (m + 1)) ↦ p.1 + sh p.2) ⁻¹' B) = 0 := by
    rw [Measure.prod_apply hP]
    have : ∀ w : Fin (m + 1) → EuclideanSpace ℝ (Fin N),
        (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
          (Prod.mk w ⁻¹' ((fun p : (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) ×
            EuclideanSpace ℝ (Fin (m + 1)) ↦ p.1 + sh p.2) ⁻¹' B)) = 0 :=
      fun w ↦ hslice w
    simp [this]
  have h2 : ((volume : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin N))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))))
      ((fun p : (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) ×
        EuclideanSpace ℝ (Fin (m + 1)) ↦ p.1 + sh p.2) ⁻¹' B) =
        (volume : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin N))) B * ⊤ := by
    rw [Measure.prod_apply_symm hP]
    have : ∀ c : EuclideanSpace ℝ (Fin (m + 1)),
        (volume : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin N)))
          ((fun w ↦ (w, c)) ⁻¹' ((fun p : (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) ×
            EuclideanSpace ℝ (Fin (m + 1)) ↦ p.1 + sh p.2) ⁻¹' B)) =
            (volume : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin N))) B :=
      fun c ↦ measure_preimage_add_right
        (volume : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin N))) (sh c) B
    simp only [this]
    rw [lintegral_const, measure_univ_of_isAddLeftInvariant]
  rw [h1] at h2
  rcases mul_eq_zero.1 h2.symm with h | h
  · exact h
  · exact absurd h ENNReal.top_ne_zero

theorem besicovitch_federer_trichotomy
    (N m : ℕ) (E : Set (EuclideanSpace ℝ (Fin N))) (delta : ℝ)
    (hE : IsSigmaCompact E) (hEfin : (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) E < ∞)
    (_hdelta : 0 < delta) :
    ∀ᵐ v ∂(volume : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin N))),
      ∀ᵐ a ∂((μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict E),
        (∀ eta : ℝ, 0 < eta → ∃ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) delta,
          (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (E ∩ {x | dist x a < r ∧
            ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) (x - a)) :
              EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖x - a‖}) ≤
            ENNReal.ofReal (eta * (r * s) ^ (m + 1))) ∨
        dimensionalUpperDensity (Measure.map (fun x : EuclideanSpace ℝ (Fin N) ↦
          (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) x) :
            EuclideanSpace ℝ (Fin (m + 1))))
          ((μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict E)).toOuterMeasure
          ((m + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) univ
          (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) a) :
            EuclideanSpace ℝ (Fin (m + 1))) = ⊤ ∨
        ∃ x ∈ E, x ≠ a ∧ dist x a < delta ∧
          (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) x) :
            EuclideanSpace ℝ (Fin (m + 1))) =
          (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) a) :
            EuclideanSpace ℝ (Fin (m + 1))) := by
  have hEmeas : MeasurableSet E := by
    obtain ⟨K, hK, hKE⟩ := hE
    rw [← hKE]
    exact MeasurableSet.iUnion fun n ↦ (hK n).measurableSet
  have : IsFiniteMeasure ((μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict E) :=
    isFiniteMeasure_restrict.2 hEfin.ne
  have hmuE : ((μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict E) Eᶜ = 0 := by
    rw [Measure.restrict_apply' hEmeas, compl_inter_self, measure_empty]
  have hmuS : ∀ S : Set (EuclideanSpace ℝ (Fin N)),
      (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (E ∩ S) =
        ((μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict E) S := by
    intro S
    rw [Measure.restrict_apply' hEmeas, inter_comm]
  set mu : Measure (EuclideanSpace ℝ (Fin N)) :=
    (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict E
  set Phi : EuclideanSpace ℝ (Fin N) × (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) → ℝ≥0∞ :=
    fun p ↦ limsup (fun s : ℝ ↦ ⨆ r ∈ Ioo (0 : ℝ) delta, mu {x | dist x p.1 < r ∧
      ‖(WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (p.2 i) (x - p.1)) :
        EuclideanSpace ℝ (Fin (m + 1)))‖ < s * ‖x - p.1‖} /
      ENNReal.ofReal ((r * s) ^ (m + 1))) (𝓝[>] 0)
  set W : Set (EuclideanSpace ℝ (Fin N) × (Fin (m + 1) → EuclideanSpace ℝ (Fin N))) :=
    {p | ∃ x ∈ E, x ≠ p.1 ∧ dist x p.1 < delta ∧
      (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (p.2 i) x) :
        EuclideanSpace ℝ (Fin (m + 1))) =
      (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (p.2 i) p.1) :
        EuclideanSpace ℝ (Fin (m + 1)))}
  have hPhi : Measurable Phi := bf_cone_ratio_measurable N m mu delta inferInstance
  have hW : MeasurableSet W := bf_witness_set_measurable N m E delta hE
  have hG : MeasurableSet
      {p : EuclideanSpace ℝ (Fin N) × (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) |
        (Phi (p.1, p.2) = 0 ∨ Phi (p.1, p.2) = ⊤) ∨ (p.1, p.2) ∈ W} :=
    ((hPhi (measurableSet_singleton 0)).union (hPhi (measurableSet_singleton ⊤))).union hW
  have hslice : ∀ a : EuclideanSpace ℝ (Fin N),
      ∀ᵐ v ∂(volume : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin N))),
        (Phi (a, v) = 0 ∨ Phi (a, v) = ⊤) ∨ (a, v) ∈ W := by
    intro a
    set theta : Fin N → (Fin (m + 1) → EuclideanSpace ℝ (Fin N)) → ℝ≥0∞ := fun j u ↦
      limsup (fun t : ℝ ↦ ⨆ r ∈ Ioo (0 : ℝ) delta, mu (ball a r ∩ {x | x ≠ a ∧
        ∃ c ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t,
          (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
            inner ℝ (u i + c i • EuclideanSpace.single j (1 : ℝ)) (x - a)) :
            EuclideanSpace ℝ (Fin (m + 1))) = 0}) /
        ENNReal.ofReal ((r * t) ^ (m + 1))) (𝓝[>] 0)
    have hnull : ∀ j : Fin N, ∀ᵐ u ∂(volume : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin N))),
        ¬ ((a, u) ∉ W ∧ 0 < theta j u ∧ theta j u < ⊤) := by
      intro j
      filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (bf_slice_density_null N m mu E delta a j inferInstance hE hmuE)] with u hu
      exact hu
    filter_upwards [ae_all_iff.2 hnull] with u hu
    by_cases hT3 : (a, u) ∈ W
    · exact Or.inr hT3
    refine Or.inl ?_
    obtain ⟨hle, hge⟩ := bf_fibre_cone_comparison N m mu delta a u
    have hle' : ∀ j, theta j u ≤ Phi (a, u) := hle
    have hge' : Phi (a, u) ≤
        ENNReal.ofReal (Real.sqrt (N : ℝ) ^ (m + 1)) * ∑ j : Fin N, theta j u :=
      hge
    have h0top : ∀ j, theta j u = 0 ∨ theta j u = ⊤ := by
      intro j
      by_contra hcon
      exact hu j ⟨hT3, pos_iff_ne_zero.2 (not_or.1 hcon).1, lt_top_iff_ne_top.2 (not_or.1 hcon).2⟩
    by_cases htop : ∃ j, theta j u = ⊤
    · obtain ⟨j, hj⟩ := htop
      have h := hle' j
      rw [hj, top_le_iff] at h
      exact Or.inr h
    · refine Or.inl (nonpos_iff_eq_zero.1 (hge'.trans_eq ?_))
      rw [Finset.sum_eq_zero fun j _ ↦ (h0top j).resolve_right (not_exists.1 htop j), mul_zero]
  have hswap : ∀ᵐ v ∂(volume : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin N))), ∀ᵐ a ∂mu,
      (Phi (a, v) = 0 ∨ Phi (a, v) = ⊤) ∨ (a, v) ∈ W :=
    (Measure.ae_ae_comm (μ := mu)
      (ν := (volume : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin N))))
      (p := fun a v ↦ (Phi (a, v) = 0 ∨ Phi (a, v) = ⊤) ∨ (a, v) ∈ W) hG).1
      (Eventually.of_forall hslice)
  filter_upwards [hswap] with v hv
  filter_upwards [hv] with a ha
  rcases ha with (h0 | htop) | hT3
  · refine Or.inl fun eta heta ↦ ?_
    obtain ⟨s, hs, hsr⟩ := (bf_cone_ratio_reduction N m mu delta a v).1 h0 eta heta
    exact ⟨s, hs, fun r hr ↦ (hmuS _).trans_le (hsr r hr)⟩
  · exact Or.inr (Or.inl ((bf_cone_ratio_reduction N m mu delta a v).2 htop))
  · exact Or.inr (Or.inr hT3)

theorem besicovitch_federer_projection_null_ae
    (N m : ℕ) (E : Set (EuclideanSpace ℝ (Fin N))) (hE : MeasurableSet E)
    (hEfin : (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) E < ∞)
    (hPU : PurelyUnrectifiable (m + 1) E) :
    ∀ᵐ v ∂(volume : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin N))),
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
        ((fun x : EuclideanSpace ℝ (Fin N) ↦
          (WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) x) :
            EuclideanSpace ℝ (Fin (m + 1)))) '' E) = 0 := by
  have hvol : (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin (m + 1)))) = volume := by
    simpa only [finrank_euclideanSpace_fin] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume
        (V := EuclideanSpace ℝ (Fin (m + 1))))
  have : IsFiniteMeasure ((μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict E) :=
    isFiniteMeasure_restrict.2 hEfin.ne
  obtain ⟨C, hCc, hCE, hCnull⟩ := locally_lipschitz_image_inner_compact_approx N
    (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) E hE.nullMeasurableSet inferInstance
  set E' := ⋃ k, C k
  have hE'E : E' ⊆ E := iUnion_subset hCE
  have hE'm : MeasurableSet E' := MeasurableSet.iUnion fun k ↦ (hCc k).measurableSet
  have hE'fin : (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) E' < ∞ :=
    (measure_mono hE'E).trans_lt hEfin
  have htri := fun l : ℕ ↦ besicovitch_federer_trichotomy N m E' (1 / ((l : ℝ) + 1))
    (isSigmaCompact_iUnion_of_isCompact C hCc) hE'fin (by positivity)
  filter_upwards [ae_all_iff.2 htri] with v hv
  set L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin (m + 1) ↦ inner ℝ (v i) x) with hL
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, LipschitzWith K L := by
    let l : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      { toFun := L
        map_add' := fun x y ↦ by ext i; simp [hL, inner_add_right]
        map_smul' := fun c x ↦ by ext i; simp [hL, inner_smul_right] }
    exact ⟨_, (LinearMap.toContinuousLinearMap l).lipschitzWith⟩
  have himage : ∀ S : Set (EuclideanSpace ℝ (Fin N)),
      (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) S = 0 →
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) (L '' S) = 0 := by
    intro S hS
    have h := (hK.lipschitzOnWith (s := S)).euclideanHausdorffMeasure_image_le (m + 1)
    rw [hvol, hS, mul_zero] at h
    exact nonpos_iff_eq_zero.1 h
  rw [← union_sdiff_cancel hE'E, image_union]
  refine measure_union_null ?_ (himage _ hCnull)
  obtain ⟨G, hG, hGP⟩ :=
    eventually_iff_exists_mem.1 ((ae_restrict_iff' hE'm).1 (ae_all_iff.2 hv))
  set E1 : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun l ↦
    {a | a ∈ E' ∧ ∀ eta : ℝ, 0 < eta → ∃ s ∈ Ioo (0 : ℝ) 1,
      ∀ r ∈ Ioo (0 : ℝ) (1 / ((l : ℝ) + 1)),
        (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N)))
          (E' ∩ {x | dist x a < r ∧ ‖L (x - a)‖ < s * ‖x - a‖}) ≤
          ENNReal.ofReal (eta * (r * s) ^ (m + 1))}
  have hE1null : ∀ l, (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))) (E1 l) = 0 := fun l ↦
    bf_cone_density N m E' v (1 / ((l : ℝ) + 1)) (hPU.mono hE'E) (by positivity)
  set Y2 : Set (EuclideanSpace ℝ (Fin (m + 1))) := {y | dimensionalUpperDensity
    (Measure.map L ((μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict E')).toOuterMeasure
      ((m + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) univ y = ⊤}
  have hY2null : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Y2 = 0 := by
    have h := density_comparison (m + 1) (m + 1)
      (Measure.map L ((μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict E'))
      Y2 univ ⊤ isOpen_univ (subset_univ _) fun _ hy ↦ ge_of_eq hy
    rw [hvol, Measure.map_apply hK.continuous.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at h
    by_contra hne
    rw [ENNReal.top_mul hne] at h
    exact lt_irrefl _ (h.trans_lt hE'fin)
  set Y3 : Set (EuclideanSpace ℝ (Fin (m + 1))) := {y | (E' ∩ L ⁻¹' {y}).Infinite}
  have hY3null : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Y3 = 0 :=
    bf_infinite_fibre_null N m E' L K hE'm hE'fin hK
  have hinf : ∀ a ∈ E', (∀ l : ℕ, ∃ x ∈ E', x ≠ a ∧ dist x a < 1 / ((l : ℝ) + 1) ∧
      L x = L a) → L a ∈ Y3 := by
    intro a ha h3 hfin
    have hcl : IsClosed ((E' ∩ L ⁻¹' {L a}) \ {a}) := hfin.sdiff.isClosed
    obtain ⟨eps, heps, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl a fun h ↦ h.2 rfl
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt heps
    obtain ⟨x, hxE, hxa, hdist, hLx⟩ := h3 l
    exact hball (mem_ball.2 (hdist.trans hl)) ⟨⟨hxE, hLx⟩, hxa⟩
  refine measure_mono_null (t := ((L '' Gᶜ ∪ ⋃ l, L '' E1 l) ∪ Y2) ∪ Y3) ?_
    (measure_union_null (measure_union_null (measure_union_null (himage _ (mem_ae_iff.1 hG))
      (measure_iUnion_null fun l ↦ himage _ (hE1null l))) hY2null) hY3null)
  rintro _ ⟨a, ha, rfl⟩
  by_cases haG : a ∈ G
  swap
  · exact Or.inl (Or.inl (Or.inl ⟨a, haG, rfl⟩))
  by_cases h2 : L a ∈ Y2
  · exact Or.inl (Or.inr h2)
  by_cases h3 : L a ∈ Y3
  · exact Or.inr h3
  obtain ⟨l, hl⟩ : ∃ l, a ∈ E1 l := by
    by_contra hno
    refine h3 (hinf a ha fun l ↦ ?_)
    rcases hGP a haG ha l with h1 | h2' | h3'
    · exact (hno ⟨l, ha, h1⟩).elim
    · exact (h2 h2').elim
    · exact h3'
  exact Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨l, a, hl, rfl⟩)))

end

end DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
