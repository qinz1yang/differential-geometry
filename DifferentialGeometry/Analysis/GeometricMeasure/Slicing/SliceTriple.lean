/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.MassCompactness
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.IntegerSeries
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.CoareaPieces
public import DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.Integrality

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

local notation "Eucl " n:max => EuclideanSpace ℝ (Fin n)

namespace DifferentialGeometry.Analysis.GeometricMeasure.Slicing

open Currents
open CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

private theorem hasDerivAt_line_of_comp : ∀ (n P Q : ℕ) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (w : EuclideanSpace ℝ (Fin n)), (∃ K : ℝ≥0, ∃ V ∈ 𝓝 (Φ w), LipschitzOnWith K f V) → DifferentiableAt ℝ Φ w → DifferentiableAt ℝ (f ∘ Φ) w → ∀ s : EuclideanSpace ℝ (Fin n), HasDerivAt (fun t : ℝ => f (Φ w + t • fderiv ℝ Φ w s)) (fderiv ℝ (f ∘ Φ) w s) 0 := by
  rintro n P Q f Φ w ⟨K, V, hV, hfV⟩ hΦ hfΦ s
  have hℓ : HasDerivAt (fun t : ℝ => w + t • s) s 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add w
  have hℓ0 : w = w + (0 : ℝ) • s := by simp
  have hφ : HasDerivAt (fun t : ℝ => Φ (w + t • s)) (fderiv ℝ Φ w s) 0 :=
    hΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hℓ hℓ0
  have hg : HasDerivAt (fun t : ℝ => f (Φ (w + t • s))) (fderiv ℝ (f ∘ Φ) w s) 0 :=
    hfΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hℓ hℓ0
  have hrem : (fun t : ℝ => Φ (w + t • s) - Φ w - t • fderiv ℝ Φ w s) =o[𝓝 0] fun t : ℝ => t := by
    simpa using hφ.isLittleO
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, Φ w + t • fderiv ℝ Φ w s ∈ V := by
    have hc : Continuous fun t : ℝ => Φ w + t • fderiv ℝ Φ w s := by fun_prop
    have : Tendsto (fun t : ℝ => Φ w + t • fderiv ℝ Φ w s) (𝓝 0) (𝓝 (Φ w)) := by
      simpa using hc.tendsto 0
    exact this.eventually_mem hV
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, Φ (w + t • s) ∈ V := by
    have : Tendsto (fun t : ℝ => Φ (w + t • s)) (𝓝 0) (𝓝 (Φ w)) := by
      simpa using hφ.continuousAt.tendsto
    exact this.eventually_mem hV
  have hO : (fun t : ℝ => f (Φ w + t • fderiv ℝ Φ w s) - f (Φ (w + t • s))) =O[𝓝 0]
      fun t : ℝ => Φ (w + t • s) - Φ w - t • fderiv ℝ Φ w s := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [h₁, h₂] with t ht₁ ht₂
    have hK := hfV.dist_le_mul _ ht₁ _ ht₂
    rw [dist_eq_norm, dist_eq_norm] at hK
    rw [sub_sub, norm_sub_rev (Φ (w + t • s))]
    exact hK
  have hh : HasDerivAt (fun t : ℝ => f (Φ w + t • fderiv ℝ Φ w s) - f (Φ (w + t • s))) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simpa using hO.trans_isLittleO hrem
  have hsum := hg.add hh
  rw [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp


private theorem slice_null_measurable :
    ∀ (P m : ℕ) (M : Set (Eucl P)) (f : Eucl P → ℝ),
      NullMeasurableSet M (μHE[m + 1] : Measure (Eucl P)) → Measurable f →
      (∀ p : Eucl P → Prop, (∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), p x) →
        ∀ᵐ t ∂(volume : Measure ℝ),
          ∀ᵐ x ∂((μHE[m] : Measure (Eucl P)).restrict (M ∩ f ⁻¹' {t})), p x) →
      ∀ᵐ t ∂(volume : Measure ℝ),
        NullMeasurableSet (M ∩ f ⁻¹' {t}) (μHE[m] : Measure (Eucl P)) := by
  intro P m M f hM hf hNT
  
  obtain ⟨B, hBM, hB, hBM_ae⟩ := hM.exists_measurable_subset_ae_eq
  have hmemB : ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), x ∈ B := by
    rw [← Measure.restrict_congr_set hBM_ae]
    exact ae_restrict_mem hB
  filter_upwards [hNT (· ∈ B) hmemB] with t ht
  
  have hnull : (μHE[m] : Measure (Eucl P)) ({x | x ∉ B} ∩ (M ∩ f ⁻¹' {t})) = 0 :=
    nonpos_iff_eq_zero.1 ((Measure.le_restrict_apply _ _).trans_eq (ae_iff.1 ht))
  
  have hsplit : M ∩ f ⁻¹' {t} = B ∩ f ⁻¹' {t} ∪ {x | x ∉ B} ∩ (M ∩ f ⁻¹' {t}) := by
    ext x
    by_cases hx : x ∈ B
    · simp [hx, hBM hx]
    · simp [hx]
  rw [hsplit]
  exact (hB.inter (hf (measurableSet_singleton t))).nullMeasurableSet.union_null hnull

 
private theorem exists_small_lipschitz_partition :
    ∀ (n : ℕ) (h : Eucl n → ℝ) (E : Set (Eucl n)) (ε : ℝ≥0), ContDiff ℝ 1 h → MeasurableSet E →
      (∀ w ∈ E, fderiv ℝ h w = 0) → 0 < ε →
      ∃ D : ℕ → Set (Eucl n), (∀ k, MeasurableSet (D k)) ∧ Pairwise (Function.onFun Disjoint D) ∧
        (⋃ k, D k) = E ∧ ∀ k, LipschitzOnWith ε h (D k) := by
  intro n h E ε hh hE hE0 hε
  
  have hdiff : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hcont : Continuous fun z => ‖fderiv ℝ h z‖₊ := (hh.continuous_fderiv one_ne_zero).nnnorm
  
  have hrad : ∀ w ∈ E, ∃ r > 0, ∀ z ∈ ball w r, ‖fderiv ℝ h z‖₊ < ε := fun w hw =>
    Metric.eventually_nhds_iff_ball.1 <|
      (hcont.tendsto' w 0 (by simp [hE0 w hw])).eventually (gt_mem_nhds hε)
  choose! r hr0 hr using hrad
  
  have hlip : ∀ w ∈ E, LipschitzOnWith ε h (ball w (r w)) := fun w hw =>
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun z _ => hdiff z)
      (fun z hz => (hr w hw z hz).le) (convex_ball w (r w))
  
  obtain ⟨T, hTE, hTc, hET⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun w => ball w (r w)) fun w hw => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w (hr0 w hw))
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · have hE' : E = ∅ := by simpa using hET
    exact ⟨fun _ => ∅, fun _ => MeasurableSet.empty, fun _ _ _ => disjoint_bot_left,
      by simp [hE'], fun _ => lipschitzOnWith_empty ε h⟩
  · obtain ⟨w, rfl⟩ := hTc.exists_eq_range hTne
    rw [biUnion_range] at hET
    refine ⟨fun k => E ∩ disjointed (fun j => ball (w j) (r (w j))) k,
      fun k => hE.inter (MeasurableSet.disjointed (fun _ => measurableSet_ball) k),
      (disjoint_disjointed _).mono fun _ _ hij =>
        Disjoint.mono inter_subset_right inter_subset_right hij,
      ?_, fun k => (hlip (w k) (hTE (mem_range_self k))).mono
        (inter_subset_right.trans (disjointed_subset _ k))⟩
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left]
    exact hET

 
private theorem null_of_small_majorants :
    ∀ (X : Type) [MeasurableSpace X] (ν : Measure X) (f : X → ℝ) (S : Set X) (M : ℝ≥0∞),
      M ≠ ∞ → (∀ ε : ℝ≥0, 0 < ε → ∃ (A : ℕ → Set X) (φ : ℕ → ℝ → ℝ≥0∞),
        S ⊆ ⋃ k, A k ∧ (∀ k, Measurable (φ k)) ∧ (∀ k t, ν (A k ∩ f ⁻¹' {t}) ≤ φ k t) ∧
          ∑' k, ∫⁻ t, φ k t ≤ (ε : ℝ≥0∞) * M) →
      ∀ᵐ t ∂(volume : Measure ℝ), ν (S ∩ f ⁻¹' {t}) = 0 := by
  intro X _ ν f S M hM h
  
  choose A φ hSA hφ hle hsum using fun j : ℕ => h (1 / ((j : ℝ≥0) + 1)) (by positivity)
  
  
  have hψ : ∀ j, Measurable fun t => ∑' k, φ j k t := fun j => Measurable.tsum (hφ j)
  have hFψ : ∀ j t, ν (S ∩ f ⁻¹' {t}) ≤ ∑' k, φ j k t := by
    intro j t
    calc ν (S ∩ f ⁻¹' {t}) ≤ ν (⋃ k, A j k ∩ f ⁻¹' {t}) := by
          refine measure_mono fun x hx => ?_
          obtain ⟨k, hk⟩ := mem_iUnion.1 (hSA j hx.1)
          exact mem_iUnion.2 ⟨k, hk, hx.2⟩
      _ ≤ ∑' k, ν (A j k ∩ f ⁻¹' {t}) := measure_iUnion_le _
      _ ≤ ∑' k, φ j k t := ENNReal.tsum_le_tsum fun k => hle j k t
  
  have hψint : ∀ j, ∫⁻ t, ∑' k, φ j k t ≤ ((1 / ((j : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) * M := by
    intro j
    rw [lintegral_tsum fun k => (hφ j k).aemeasurable]
    exact hsum j
  
  have hg : Measurable fun t => ⨅ i, ∑' k, φ i k t := Measurable.iInf hψ
  have hgint : ∀ j : ℕ, ∫⁻ t, ⨅ i, ∑' k, φ i k t ≤ ((1 / ((j : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) * M :=
    fun j => (lintegral_mono fun t => iInf_le _ j).trans (hψint j)
  
  have htend : Tendsto (fun j : ℕ => ((1 / ((j : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) * M) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j : ℕ => ((1 / ((j : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      rw [← ENNReal.coe_zero]
      exact ENNReal.tendsto_coe.2 tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const h0 (Or.inr hM)
  have hg0 : ∫⁻ t, ⨅ i, ∑' k, φ i k t = 0 := le_antisymm (ge_of_tendsto' htend hgint) bot_le
  
  filter_upwards [(lintegral_eq_zero_iff hg).1 hg0] with t ht
  exact le_antisymm ((le_iInf fun j => hFψ j t).trans_eq ht) bot_le

 
private theorem eilenberg_near_optimal_cover :
    ∀ (X : Type) [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (d : ℝ) (A : Set X) (r ε : ℝ≥0∞), 0 ≤ d → 0 < r → 0 < ε → (μH[d] : Measure X) A ≠ ∞ → ∃ S : ℕ → Set X, (∀ i, S i ⊆ A) ∧ A ⊆ ⋃ i, S i ∧ (∀ i, ediam (S i) ≤ r) ∧ ∑' i, ⨆ (_ : (S i).Nonempty), ediam (S i) ^ d ≤ (μH[d] : Measure X) A + ε := by
  intro X _ _ _ d A r ε hd hr hε hA
  
  have hlt : (⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) < (μH[d] : Measure X) A + ε := by
    refine lt_of_le_of_lt ?_ (ENNReal.lt_add_right hA hε.ne')
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup₂ (f := fun ρ (_ : 0 < ρ) => ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n)
      (_ : ∀ n, ediam (t n) ≤ ρ), ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) r hr
  
  simp only [iInf_lt_iff] at hlt
  obtain ⟨t, hAt, htr, hsum⟩ := hlt
  
  
  refine ⟨fun i => t i ∩ A, fun i => inter_subset_right, fun x hx => ?_, fun i => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hAt hx)
    exact mem_iUnion.2 ⟨i, hi, hx⟩
  · exact (ediam_mono inter_subset_left).trans (htr i)
  · refine le_trans (ENNReal.tsum_le_tsum fun i => iSup_le fun hne => ?_) hsum.le
    exact le_iSup_of_le (hne.mono inter_subset_left)
      (ENNReal.rpow_le_rpow (ediam_mono inter_subset_left) hd)

 
private theorem eilenberg_liminf_cover_bound :
    ∀ (X : Type) [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (d : ℝ) (s : Set X) (r : ℕ → ℝ≥0∞) (T : ℕ → ℕ → Set X), Tendsto r atTop (𝓝 0) → (∀ k i, ediam (T k i) ≤ r k) → (∀ k, s ⊆ ⋃ i, T k i) → (μH[d] : Measure X) s ≤ liminf (fun k => ∑' i, ⨆ (_ : (T k i).Nonempty), ediam (T k i) ^ d) atTop := by
  intro X _ _ _ d s r T hr hT hs
  calc (μH[d] : Measure X) s
      ≤ liminf (fun k => ∑' j : {i // (T k i).Nonempty}, ediam (T k j) ^ d) atTop :=
        Measure.hausdorffMeasure_le_liminf_tsum (ι := fun k => {i // (T k i).Nonempty}) d s r hr
          (fun k j => T k j) (.of_forall fun k j => hT k j) (.of_forall fun k x hx => by
            
            obtain ⟨i, hi⟩ := mem_iUnion.1 (hs k hx)
            exact mem_iUnion.2 ⟨⟨i, x, hi⟩, hi⟩)
    _ ≤ liminf (fun k => ∑' i, ⨆ (_ : (T k i).Nonempty), ediam (T k i) ^ d) atTop :=
        liminf_le_liminf (.of_forall fun k =>
          (ENNReal.tsum_le_tsum fun j => le_iSup_of_le j.2 le_rfl).trans
            (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
              fun i => ⨆ (_ : (T k i).Nonempty), ediam (T k i) ^ d))

 
private theorem eilenberg_cover_majorant :
    ∀ (X : Type) [EMetricSpace X] (m : ℕ) (f : X → ℝ) (L : ℝ≥0) (A : Set X) (S : ℕ → Set X),
      LipschitzOnWith L f A → (∀ i, S i ⊆ A) →
      ∃ ψ : ℝ → ℝ≥0∞, Measurable ψ ∧
        (∀ t : ℝ, ∑' i, ⨆ (_ : (S i ∩ (A ∩ f ⁻¹' {t})).Nonempty),
          ediam (S i ∩ (A ∩ f ⁻¹' {t})) ^ (m : ℝ) ≤ ψ t) ∧
        ∫⁻ t, ψ t ≤ 2 * (L : ℝ≥0∞) *
          ∑' i, ⨆ (_ : (S i).Nonempty), ediam (S i) ^ ((m + 1 : ℕ) : ℝ) := by
  intro X _ m f L A S hf hSA
  
  have hcen : ∀ i, ∃ a : ℝ, ∀ y ∈ S i, edist (f y) a ≤ L * ediam (S i) := by
    intro i
    rcases (S i).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨f x, fun y hy => (hf (hSA i hy) (hSA i hx)).trans
        (mul_le_mul_right (edist_le_ediam_of_mem hy hx) _)⟩
  choose a ha using hcen
  have hI : ∀ i, MeasurableSet (closedEBall (a i) (L * ediam (S i))) :=
    fun i => isClosed_closedEBall.measurableSet
  refine ⟨fun t => ∑' i, (closedEBall (a i) (L * ediam (S i))).indicator
      (fun _ => ⨆ (_ : (S i).Nonempty), ediam (S i) ^ (m : ℝ)) t,
    Measurable.tsum fun i => measurable_const.indicator (hI i), fun t => ?_, ?_⟩
  · refine ENNReal.tsum_le_tsum fun i => iSup_le fun ⟨y, hyS, _, hyt⟩ => ?_
    have htI : t ∈ closedEBall (a i) (L * ediam (S i)) := by
      rw [mem_closedEBall, ← show f y = t from hyt]
      exact ha i y hyS
    rw [indicator_of_mem htI]
    exact le_iSup_of_le ⟨y, hyS⟩
      (ENNReal.rpow_le_rpow (ediam_mono inter_subset_left) (Nat.cast_nonneg m))
  · rw [lintegral_tsum fun i => (measurable_const.indicator (hI i)).aemeasurable,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [lintegral_indicator_const (hI i), Real.volume_closedEBall]
    rcases (S i).eq_empty_or_nonempty with h | h
    · simp [h]
    · simp only [iSup_pos h, ENNReal.rpow_natCast]
      exact le_of_eq (by ring)

 
private theorem slice_integrable :
    ∀ (P m : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ) (f : Eucl P → ℝ) (L : ℝ≥0)
      (G : Eucl P → Eucl P), IsOpen U → M ⊆ U →
      (∀ K : Set (Eucl P), IsCompact K → K ⊆ U →
        IntegrableOn θ (M ∩ K) (μHE[m + 1] : Measure (Eucl P))) →
      (∀ x, ‖G x‖ ≤ L) →
      (∀ g : Eucl P → ℝ≥0∞, Measurable g →
        AEMeasurable (fun t : ℝ => ∫⁻ x in M ∩ f ⁻¹' {t}, g x ∂(μHE[m] : Measure (Eucl P)))
          (volume : Measure ℝ) ∧
        ∫⁻ t, (∫⁻ x in M ∩ f ⁻¹' {t}, g x ∂(μHE[m] : Measure (Eucl P))) ∂(volume : Measure ℝ) =
          ∫⁻ x in M, ‖G x‖ₑ * g x ∂(μHE[m + 1] : Measure (Eucl P))) →
      (∀ p : Eucl P → Prop, (∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), p x) →
        ∀ᵐ t ∂(volume : Measure ℝ),
          ∀ᵐ x ∂((μHE[m] : Measure (Eucl P)).restrict (M ∩ f ⁻¹' {t})), p x) →
      ∀ᵐ t ∂(volume : Measure ℝ), ∀ K : Set (Eucl P), IsCompact K → K ⊆ U →
        IntegrableOn θ (M ∩ f ⁻¹' {t} ∩ K) (μHE[m] : Measure (Eucl P)) := by
  intro P m U M θ f L G hU hMU hθ hG hCA hNT
  
  obtain ⟨W, hW, hWK⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compactlyContainedOpen_exhaustion P U hU
  have hKU : ∀ i, closure (W i) ⊆ U := fun i => (hW i).2.2
  have hKm : ∀ i, MeasurableSet (closure (W i)) := fun _ => isClosed_closure.measurableSet
  have hK : ∀ C : Set (Eucl P), IsCompact C → C ⊆ U → ∃ i, C ⊆ closure (W i) := fun C hC hCU =>
    (hWK C hC hCU).imp fun _ h => h.trans subset_closure
  
  have hM : M = ⋃ i, M ∩ closure (W i) := by
    refine (iUnion_subset fun _ => inter_subset_left).antisymm' fun x hx => ?_
    obtain ⟨i, hi⟩ := hK {x} isCompact_singleton (singleton_subset_iff.2 (hMU hx))
    exact mem_iUnion.2 ⟨i, hx, hi rfl⟩
  have hθm : AEStronglyMeasurable θ ((μHE[m + 1] : Measure (Eucl P)).restrict M) := by
    rw [hM, aestronglyMeasurable_iUnion_iff]
    exact fun i => (hθ _ (hW i).2.1 (hKU i)).aestronglyMeasurable
  obtain ⟨θ₀, hθ₀, hθθ₀⟩ := hθm
  have hGL : ∀ x, ‖G x‖ₑ ≤ (L : ℝ≥0∞) := fun x =>
    enorm_le_coe.2 (NNReal.coe_le_coe.1 (by simpa only [coe_nnnorm] using hG x))
  
  
  have hfin : ∀ᵐ t ∂(volume : Measure ℝ), ∀ i, ∫⁻ x in M ∩ f ⁻¹' {t},
      (closure (W i)).indicator (fun y => ‖θ₀ y‖ₑ) x ∂(μHE[m] : Measure (Eucl P)) < ∞ := by
    refine ae_all_iff.2 fun i => ?_
    obtain ⟨hJm, hJ⟩ := hCA _ (hθ₀.measurable.enorm.indicator (hKm i))
    refine ae_lt_top' hJm (ne_top_of_le_ne_top ?_ hJ.le)
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun x => mul_le_mul_left (hGL x) _)
    have h₁ : ∫⁻ x in M ∩ closure (W i), ‖θ x‖ₑ ∂(μHE[m + 1] : Measure (Eucl P)) =
        ∫⁻ x in M ∩ closure (W i), ‖θ₀ x‖ₑ ∂(μHE[m + 1] : Measure (Eucl P)) :=
      lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset inter_subset_left hθθ₀).mono
        fun x hx => congrArg (‖·‖ₑ) hx)
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_indicator (hKm i),
      Measure.restrict_restrict (hKm i), inter_comm (closure (W i)), ← h₁]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hθ _ (hW i).2.1 (hKU i)).2.ne
  
  
  filter_upwards [hNT (fun x => θ x = θ₀ x) hθθ₀, hfin] with t ht hti K hKc hKsub
  obtain ⟨i, hi⟩ := hK K hKc hKsub
  have hS : ∀ᵐ x ∂(μHE[m] : Measure (Eucl P)).restrict (M ∩ f ⁻¹' {t} ∩ closure (W i)),
      θ x = θ₀ x := ae_restrict_of_ae_restrict_of_subset inter_subset_left ht
  have h₂ : ∫⁻ x in M ∩ f ⁻¹' {t} ∩ closure (W i), ‖θ x‖ₑ ∂(μHE[m] : Measure (Eucl P)) =
      ∫⁻ x in M ∩ f ⁻¹' {t}, (closure (W i)).indicator (fun y => ‖θ₀ y‖ₑ) x
        ∂(μHE[m] : Measure (Eucl P)) := by
    rw [lintegral_indicator (hKm i), Measure.restrict_restrict (hKm i),
      inter_comm (closure (W i))]
    exact lintegral_congr_ae (hS.mono fun x hx => congrArg (‖·‖ₑ) hx)
  have hint : IntegrableOn θ (M ∩ f ⁻¹' {t} ∩ closure (W i)) (μHE[m] : Measure (Eucl P)) :=
    ⟨hθ₀.aestronglyMeasurable.congr (hS.mono fun x hx => hx.symm), h₂.trans_lt (hti i)⟩
  exact hint.mono_set (inter_subset_inter_right _ hi)

 
private theorem ae_transfer :
    ∀ (P m : ℕ) (M : Set (Eucl P)) (f : Eucl P → ℝ) (G : Eucl P → Eucl P),
      (∀ g : Eucl P → ℝ≥0∞, Measurable g →
        AEMeasurable (fun t : ℝ => ∫⁻ x in M ∩ f ⁻¹' {t}, g x ∂(μHE[m] : Measure (Eucl P)))
          (volume : Measure ℝ) ∧
        ∫⁻ t, (∫⁻ x in M ∩ f ⁻¹' {t}, g x ∂(μHE[m] : Measure (Eucl P))) ∂(volume : Measure ℝ) =
          ∫⁻ x in M, ‖G x‖ₑ * g x ∂(μHE[m + 1] : Measure (Eucl P))) →
      ∀ p : Eucl P → Prop, (∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), p x) →
        ∀ᵐ t ∂(volume : Measure ℝ),
          ∀ᵐ x ∂((μHE[m] : Measure (Eucl P)).restrict (M ∩ f ⁻¹' {t})), p x := by
  intro P m M f G hcoarea p hp
  
  set Z := toMeasurable ((μHE[m + 1] : Measure (Eucl P)).restrict M) {x | ¬p x}
  have hZ : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ0 : (μHE[m + 1] : Measure (Eucl P)).restrict M Z = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hp
  
  obtain ⟨hmeas, hint⟩ := hcoarea (Z.indicator 1) (measurable_one.indicator hZ)
  have hright : ∫⁻ x in M, ‖G x‖ₑ * Z.indicator 1 x ∂(μHE[m + 1] : Measure (Eucl P)) = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with x hx
    simp [hx]
  rw [hright, lintegral_eq_zero_iff' hmeas] at hint
  
  filter_upwards [hint] with t ht
  rw [Pi.zero_apply, lintegral_indicator_one hZ] at ht
  exact ae_iff.2 (measure_mono_null (subset_toMeasurable _ _) ht)

 
private theorem contraction_lipschitz :
    ∀ (P m : ℕ), LipschitzWith ((m : ℝ≥0) + 1) (fun v : Eucl P =>
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).comp
        (ContinuousLinearMap.smulRightL ℝ (Eucl P) (Covector (Eucl P) m) (innerSL ℝ v))) := by
  intro P m
  let ι : Eucl P → (Covector (Eucl P) m →L[ℝ] Covector (Eucl P) (m + 1)) := fun v =>
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).comp
      (ContinuousLinearMap.smulRightL ℝ (Eucl P) (Covector (Eucl P) m) (innerSL ℝ v))
  
  have hform (v : Eucl P) (α : Covector (Eucl P) m) :
      ι v α = ContinuousAlternatingMap.alternatizeUncurryFin ((innerSL ℝ v).smulRight α) := rfl
  
  have hsub (v w : Eucl P) : ι v - ι w = ι (v - w) := by
    ext α σ
    simp only [_root_.sub_apply, ContinuousAlternatingMap.sub_apply, hform,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousAlternatingMap.smul_apply, innerSL_apply_apply, inner_sub_left, sub_smul,
      smul_sub, Finset.sum_sub_distrib]
  
  have hnorm (u : Eucl P) : ‖ι u‖ ≤ ((m : ℝ) + 1) * ‖u‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun α => ?_
    rw [hform]
    calc ‖ContinuousAlternatingMap.alternatizeUncurryFin ((innerSL ℝ u).smulRight α)‖
        ≤ ((m : ℝ) + 1) * ‖(innerSL ℝ u).smulRight α‖ :=
          ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _
      _ = ((m : ℝ) + 1) * ‖u‖ * ‖α‖ := by
          rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_assoc]
  
  change LipschitzWith ((m : ℝ≥0) + 1) ι
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [dist_eq_norm, dist_eq_norm, hsub, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  exact hnorm (v - w)

 
private theorem slice_orientation_aesm :
    ∀ (P m : ℕ) (M : Set (Eucl P)) (ξ : Eucl P → NVector (Eucl P) (m + 1)) (f : Eucl P → ℝ)
      (G : Eucl P → Eucl P),
      AEStronglyMeasurable ξ ((μHE[m + 1] : Measure (Eucl P)).restrict M) → Measurable G →
      (∀ p : Eucl P → Prop, (∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), p x) →
        ∀ᵐ t ∂(volume : Measure ℝ),
          ∀ᵐ x ∂((μHE[m] : Measure (Eucl P)).restrict (M ∩ f ⁻¹' {t})), p x) →
      ∀ᵐ t ∂(volume : Measure ℝ), AEStronglyMeasurable (fun x => (ξ x).comp
        ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).comp
          (ContinuousLinearMap.smulRightL ℝ (Eucl P) (Covector (Eucl P) m)
            (innerSL ℝ (‖G x‖⁻¹ • G x)))))
        ((μHE[m] : Measure (Eucl P)).restrict (M ∩ f ⁻¹' {t})) := by
  intro P m M ξ f G hξ hG hNT
  
  have hν : StronglyMeasurable fun x => ‖G x‖⁻¹ • G x :=
    (hG.norm.inv.smul hG).stronglyMeasurable
  have hιν := (contraction_lipschitz P m).continuous
    |>.comp_stronglyMeasurable hν
  
  
  have hF : StronglyMeasurable fun x => (hξ.mk ξ x).comp
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).comp
        (ContinuousLinearMap.smulRightL ℝ (Eucl P) (Covector (Eucl P) m)
          (innerSL ℝ (‖G x‖⁻¹ • G x)))) :=
    (continuous_fst.clm_comp continuous_snd).comp_stronglyMeasurable
      (hξ.stronglyMeasurable_mk.prodMk hιν)
  
  filter_upwards [hNT (fun x => ξ x = hξ.mk ξ x) hξ.ae_eq_mk] with t ht
  exact hF.aestronglyMeasurable.congr (ht.mono fun x hx => by simp only [hx])

 
private theorem measure_fields : ∀ (P m : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) (m + 1)) (f : Eucl P → ℝ) (L : ℝ≥0) (G : Eucl P → Eucl P), IsOpen U → IsRectifiableTriple U (m + 1) M θ ξ → Measurable f → Measurable G → (∀ x, ‖G x‖ ≤ L) → (∀ g : Eucl P → ℝ≥0∞, Measurable g → AEMeasurable (fun t : ℝ => ∫⁻ x in M ∩ f ⁻¹' {t}, g x ∂(μHE[m] : Measure (Eucl P))) (volume : Measure ℝ) ∧ ∫⁻ t, (∫⁻ x in M ∩ f ⁻¹' {t}, g x ∂(μHE[m] : Measure (Eucl P))) ∂(volume : Measure ℝ) = ∫⁻ x in M, ‖G x‖ₑ * g x ∂(μHE[m + 1] : Measure (Eucl P))) → ∀ᵐ t ∂(volume : Measure ℝ), NullMeasurableSet {x | x ∈ M ∧ f x = t ∧ G x ≠ 0} (μHE[m] : Measure (Eucl P)) ∧ (∀ K : Set (Eucl P), IsCompact K → K ⊆ U → IntegrableOn θ ({x | x ∈ M ∧ f x = t ∧ G x ≠ 0} ∩ K) (μHE[m] : Measure (Eucl P))) ∧ AEStronglyMeasurable (fun x => (ξ x).comp ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).comp (ContinuousLinearMap.smulRightL ℝ (Eucl P) (Covector (Eucl P) m) (innerSL ℝ (‖G x‖⁻¹ • G x))))) ((μHE[m] : Measure (Eucl P)).restrict {x | x ∈ M ∧ f x = t ∧ G x ≠ 0}) := by
  intro P m U M θ ξ f L G hU hT hf hG hGL hcoarea
  
  have hNT := ae_transfer P m M f G hcoarea
  
  have hnull := slice_null_measurable P m M f hT.nullMeasurableSet
    hf hNT
  have hint := slice_integrable P m U M θ f L G hU hT.subset
    hT.integrableOn hGL hcoarea hNT
  have haesm := slice_orientation_aesm P m M ξ f G
    hT.aestronglyMeasurable hG hNT
  filter_upwards [hnull, hint, haesm] with t hnull_t hint_t haesm_t
  
  have hMt : {x | x ∈ M ∧ f x = t ∧ G x ≠ 0} = M ∩ f ⁻¹' {t} ∩ G ⁻¹' {0}ᶜ :=
    Set.ext fun _ => and_assoc.symm
  have hsub : {x | x ∈ M ∧ f x = t ∧ G x ≠ 0} ⊆ M ∩ f ⁻¹' {t} := fun x hx => ⟨hx.1, hx.2.1⟩
  refine ⟨?_, fun K hK hKU => (hint_t K hK hKU).mono_set (inter_subset_inter_left K hsub),
    haesm_t.mono_set hsub⟩
  rw [hMt]
  exact hnull_t.inter (hG (measurableSet_singleton 0).compl).nullMeasurableSet

 
private theorem box_integrand_measurable : (∀ (P m : ℕ) (Φ : Eucl (m + 1) → Eucl P) (B : Set (Eucl (m + 1))) (χ : Eucl (m + 1) → Eucl (m + 1)) (S : Set (Eucl (m + 1))) (g : Eucl P → ℝ≥0∞), ContDiff ℝ 1 Φ → IsOpen B → ContDiffOn ℝ 1 χ B → MeasurableSet S → Measurable g → Measurable ((B ∩ χ ⁻¹' S).indicator (fun y => g (Φ (χ y)) * ENNReal.ofReal (Real.sqrt (Matrix.of fun i j : Fin m => inner ℝ (fderiv ℝ Φ (χ y) (fderiv ℝ χ y (EuclideanSpace.single i.succ 1))) (fderiv ℝ Φ (χ y) (fderiv ℝ χ y (EuclideanSpace.single j.succ 1)))).det)))) := by
  intro P m Φ B χ S g hΦ hB hχ hS hg
  classical
  
  obtain ⟨χt, hχt, hχtB⟩ : ∃ χt : Eucl (m + 1) → Eucl (m + 1), Measurable χt ∧ EqOn χt χ B :=
    ⟨B.piecewise χ 0, hχ.continuousOn.measurable_piecewise continuousOn_const hB.measurableSet,
      piecewise_eqOn B χ 0⟩
  
  have hS' : MeasurableSet (B ∩ χ ⁻¹' S) := by
    rw [hχtB.symm.inter_preimage_eq S]
    exact hB.measurableSet.inter (hχt hS)
  
  have h₁ : Measurable fun y => g (Φ (χt y)) := hg.comp (hΦ.continuous.measurable.comp hχt)
  
  have ha : ∀ k : Fin (m + 1), Measurable fun y =>
      fderiv ℝ Φ (χt y) (fderiv ℝ χ y (EuclideanSpace.single k 1)) := fun k =>
    (hΦ.continuous_fderiv_apply one_ne_zero).measurable.comp
      (hχt.prodMk (measurable_fderiv_apply_const ℝ χ (EuclideanSpace.single k (1 : ℝ))))
  
  have hM : ∀ i j : Fin m, Measurable fun y =>
      inner ℝ (fderiv ℝ Φ (χt y) (fderiv ℝ χ y (EuclideanSpace.single i.succ 1)))
        (fderiv ℝ Φ (χt y) (fderiv ℝ χ y (EuclideanSpace.single j.succ 1))) := fun i j =>
    continuous_inner.measurable.comp ((ha i.succ).prodMk (ha j.succ))
  
  
  have hdet : Continuous fun N : Fin m → Fin m → ℝ => (Matrix.of N).det :=
    Continuous.matrix_det (continuous_matrix fun i j => continuous_apply_apply i j)
  have h₂ : Measurable fun y => ENNReal.ofReal (Real.sqrt (Matrix.of fun i j : Fin m =>
      inner ℝ (fderiv ℝ Φ (χt y) (fderiv ℝ χ y (EuclideanSpace.single i.succ 1)))
        (fderiv ℝ Φ (χt y) (fderiv ℝ χ y (EuclideanSpace.single j.succ 1)))).det) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
      (hdet.measurable.comp (Measurable.of_eval fun i => Measurable.of_eval fun j => hM i j)))
  
  convert (h₁.mul h₂).indicator hS' using 1
  exact indicator_congr fun y hy => by simp only [Pi.mul_apply, hχtB hy.1]

 
private theorem jacobian_identity : ∀ (P m : ℕ) (A : Eucl (m + 1) →L[ℝ] Eucl P) (D : Eucl (m + 1) →L[ℝ] Eucl (m + 1)) (γ : Eucl P), γ ∈ LinearMap.range A.toLinearMap → (∀ y : Eucl (m + 1), inner ℝ γ (A (D y)) = y 0) → Real.sqrt (Matrix.of fun i j : Fin m => inner ℝ (A (D (EuclideanSpace.single i.succ 1))) (A (D (EuclideanSpace.single j.succ 1)))).det = ‖γ‖ * Real.sqrt (Matrix.of fun i j : Fin (m + 1) => inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single j 1))).det * |D.det| := by
  intro P m A D γ hγ hdual
  
  
  have hexp : ∀ x : Eucl (m + 1), ∑ k, x k • EuclideanSpace.single k (1 : ℝ) = x := fun x => by
    simpa using (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr x
  have hAD : ∀ x : Eucl (m + 1),
      A (D x) = ∑ k, x k • A (D (EuclideanSpace.single k 1)) := fun x => by
    conv_lhs => rw [← hexp x]
    simp only [map_sum, map_smul]
  have hgram : ∀ x y : Eucl (m + 1), inner ℝ (A x) (A y) = ∑ k, x k *
      ∑ l, inner ℝ (A (EuclideanSpace.single k 1)) (A (EuclideanSpace.single l 1)) * y l := by
    intro x y
    conv_lhs => rw [← hexp x, ← hexp y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  
  set G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j =>
    inner ℝ (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single j 1))
  set Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j =>
    inner ℝ (A (D (EuclideanSpace.single i 1))) (A (D (EuclideanSpace.single j 1)))
  set M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun k i => D (EuclideanSpace.single i 1) k
  have hMdet : M.det = D.det := by
    have hDM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis D.toLinearMap = M := by
      ext k i
      simp [LinearMap.toMatrix_apply, M]
    rw [← hDM, LinearMap.det_toMatrix]
  
  have hΓM : Γ = M.transpose * (G * M) := by
    ext i j
    simp only [Γ, G, M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    exact hgram _ _
  have hΓdet : Γ.det = D.det ^ 2 * G.det := by
    rw [hΓM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hMdet]
    ring
  
  have hclaim : (Γ.submatrix Fin.succ Fin.succ).det = ‖γ‖ ^ 2 * Γ.det := by
    by_cases hD : D.det = 0
    · rw [hΓdet, hD, show ‖γ‖ ^ 2 * ((0 : ℝ) ^ 2 * G.det) = 0 by ring]
      obtain ⟨y, hyker, hyne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (LinearMap.bot_lt_ker_of_det_eq_zero hD).ne'
      have hDy : D y = 0 := by simpa using LinearMap.mem_ker.1 hyker
      have hy0 : y 0 = 0 := by rw [← hdual y, hDy, map_zero, inner_zero_right]
      have hsum : ∑ j : Fin m, y j.succ • A (D (EuclideanSpace.single j.succ 1)) = 0 := by
        rw [← map_zero A, ← hDy, hAD y, Fin.sum_univ_succ, hy0, zero_smul, zero_add]
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨fun i => y i.succ, fun hz => hyne ?_, ?_⟩
      · ext k
        refine Fin.cases ?_ (fun i => ?_) k
        · simpa using hy0
        · simpa using congrFun hz i
      · ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Γ, Matrix.of_apply,
          Pi.zero_apply]
        rw [← inner_zero_right (A (D (EuclideanSpace.single i.succ 1))), ← hsum, inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_right, mul_comm]
    · obtain ⟨u, hu⟩ := LinearMap.mem_range.1 hγ
      obtain ⟨c, hDc⟩ : ∃ c, D c = u :=
        ⟨_, (D.toContinuousLinearEquivOfDetNeZero hD).apply_symm_apply u⟩
      have hγc : A (D c) = γ := by rw [hDc]; simpa using hu
      have hnorm : ‖γ‖ ^ 2 = c 0 := by
        rw [← hdual c, hγc, real_inner_self_eq_norm_sq]
      
      have hΓc : Γ.mulVec (fun j => c j) = Pi.single 0 1 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Γ, Matrix.of_apply]
        have hi : ∑ j, inner ℝ (A (D (EuclideanSpace.single i 1)))
            (A (D (EuclideanSpace.single j 1))) * c j =
            inner ℝ (A (D (EuclideanSpace.single i 1))) (A (D c)) := by
          rw [hAD c, inner_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_smul_right, mul_comm]
        rw [hi, hγc, real_inner_comm, hdual]
        by_cases h0 : i = 0
        · subst h0; simp
        · simp [h0, Ne.symm h0]
      have hadj : Γ.adjugate 0 0 = Γ.det * c 0 := by
        have h1 : Γ.adjugate.mulVec (Γ.mulVec fun j => c j) = Γ.det • fun j => c j := by
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        have h2 := congrFun h1 0
        rw [hΓc] at h2
        simpa using h2
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at hadj
      simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero] at hadj
      rw [hadj, hnorm, mul_comm]
  
  have hfinal : (Γ.submatrix Fin.succ Fin.succ).det = (‖γ‖ * |D.det|) ^ 2 * G.det := by
    rw [hclaim, hΓdet, mul_pow, sq_abs]
    ring
  change Real.sqrt (Γ.submatrix Fin.succ Fin.succ).det = ‖γ‖ * Real.sqrt G.det * |D.det|
  rw [hfinal, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
  ring

 
private theorem lintegral_cons :
    ∀ (m : ℕ) (F : Eucl (m + 1) → ℝ≥0∞), Measurable F → Measurable (fun t : ℝ => ∫⁻ v : Eucl m, F ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v)))) ∧ ∫⁻ y, F y = ∫⁻ t : ℝ, ∫⁻ v : Eucl m, F ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v))) := by
  intro m F hF
  
  set e : ℝ × Eucl m → Eucl (m + 1) := fun p =>
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons p.1 (EuclideanSpace.equiv (Fin m) ℝ p.2))
  have he : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure (Eucl m)))
      (volume : Measure (Eucl (m + 1))) := by
    have h := (PiLp.volume_preserving_toLp (Fin (m + 1))).comp
      (((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm _).comp
        ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin m))))
    convert h using 1
    funext p
    simp only [e, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_zero]
    rfl
  have hFe : Measurable fun p : ℝ × Eucl m => F (e p) := hF.comp he.measurable
  exact ⟨hFe.lintegral_prod_right', by
    rw [← he.lintegral_comp hF, lintegral_prod _ hFe.aemeasurable]⟩

 
private theorem straightening : ∀ (m : ℕ) (h : Eucl (m + 1) → ℝ) (Ω : Set (Eucl (m + 1))) (w₀ : Eucl (m + 1)), IsOpen Ω → w₀ ∈ Ω → ContDiff ℝ 1 h → fderiv ℝ h w₀ ≠ 0 → ∃ (B : Set (Eucl (m + 1))) (χ : Eucl (m + 1) → Eucl (m + 1)), IsOpen B ∧ ContDiffOn ℝ 1 χ B ∧ IsOpen (χ '' B) ∧ w₀ ∈ χ '' B ∧ χ '' B ⊆ Ω ∧ (∃ Λ : ℝ≥0, LipschitzOnWith Λ χ B) ∧ (∀ y ∈ B, h (χ y) = y 0) ∧ ∀ (t : ℝ) (v v' : Eucl m), (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v)) ∈ B → (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v')) ∈ B → ‖v - v'‖ ≤ ‖χ ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v))) - χ ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v')))‖ := by
  intro m h Ω w₀ hΩ hw₀ hh hDh
  
  obtain ⟨J, hJ⟩ : ∃ J : ℝ × Eucl m →L[ℝ] Eucl (m + 1), ∀ a b, J (a, b) =
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
        (Fin.cons a (EuclideanSpace.equiv (Fin m) ℝ b)) := by
    refine ⟨LinearMap.toContinuousLinearMap
      { toFun := fun p => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons p.1 (EuclideanSpace.equiv (Fin m) ℝ p.2))
        map_add' := fun p q => ?_
        map_smul' := fun c p => ?_ }, fun a b => rfl⟩
    · ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have hJ0 : ∀ a b, J (a, b) 0 = a := fun a b => by simp [hJ]
  have hJs : ∀ a b (j : Fin m), J (a, b) j.succ = b j := fun a b j => by simp [hJ]
  have hJinj : ∀ a a' b b', J (a, b) = J (a', b') → a = a' ∧ b = b' := fun a a' b b' hab =>
    ⟨by rw [← hJ0 a b, hab, hJ0], by ext j; rw [← hJs a b j, hab, hJs]⟩
  
  
  obtain ⟨pr, hprn, hprk⟩ : ∃ pr : Eucl (m + 1) →L[ℝ] Eucl m, (∀ u, ‖pr u‖ ≤ ‖u‖) ∧
      ∀ u, fderiv ℝ h w₀ u = 0 → pr u = 0 → u = 0 := by
    let ℓ : Module.Dual ℝ (Eucl (m + 1)) := (fderiv ℝ h w₀ : Eucl (m + 1) →ₗ[ℝ] ℝ)
    have hℓ : ℓ ≠ 0 := fun h0 => hDh (ContinuousLinearMap.ext fun u => LinearMap.congr_fun h0 u)
    have hK : Module.finrank ℝ (LinearMap.ker ℓ) = m := by
      have := Module.Dual.finrank_ker_add_one_of_ne_zero hℓ
      rw [finrank_euclideanSpace_fin] at this
      omega
    let b := (stdOrthonormalBasis ℝ (LinearMap.ker ℓ)).reindex (finCongr hK)
    refine ⟨b.repr.toLinearIsometry.toContinuousLinearMap ∘L
      (LinearMap.ker ℓ).orthogonalProjectionOnto, fun u => ?_, fun u hu hpu => ?_⟩
    · simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
      exact (LinearMap.ker ℓ).norm_orthogonalProjectionOnto_apply_le u
    · have huK : u ∈ LinearMap.ker ℓ := LinearMap.mem_ker.2 hu
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.map_eq_zero_iff,
        Submodule.orthogonalProjectionOnto_eq_zero_iff] at hpu
      simpa using Submodule.inner_right_of_mem_orthogonal huK hpu
  
  have hΨs : HasStrictFDerivAt (fun w => J (h w, pr w)) (J ∘L ((fderiv ℝ h w₀).prod pr)) w₀ :=
    J.hasStrictFDerivAt.comp w₀
      ((hh.contDiffAt.hasStrictFDerivAt one_ne_zero).prodMk pr.hasStrictFDerivAt)
  have hΨc : ContDiff ℝ 1 (fun w => J (h w, pr w)) := J.contDiff.comp (hh.prodMk pr.contDiff)
  have hLinj : Function.Injective (J ∘L ((fderiv ℝ h w₀).prod pr)) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h1 : J (fderiv ℝ h w₀ u, pr u) = J (0, 0) := by
      rw [Prod.mk_zero_zero, map_zero]
      exact hu
    obtain ⟨h1a, h1b⟩ := hJinj _ _ _ _ h1
    exact hprk u h1a h1b
  let e₀ : Eucl (m + 1) ≃L[ℝ] Eucl (m + 1) :=
    (LinearEquiv.ofInjectiveEndo (J ∘L ((fderiv ℝ h w₀).prod pr) :
      Eucl (m + 1) →ₗ[ℝ] Eucl (m + 1)) hLinj).toContinuousLinearEquiv
  have he₀ : (e₀ : Eucl (m + 1) →L[ℝ] Eucl (m + 1)) = J ∘L ((fderiv ℝ h w₀).prod pr) :=
    ContinuousLinearMap.ext fun u => by simp [e₀, LinearEquiv.coe_ofInjectiveEndo]
  have hΨe : HasStrictFDerivAt (fun w => J (h w, pr w))
      (e₀ : Eucl (m + 1) →L[ℝ] Eucl (m + 1)) w₀ := by
    rw [he₀]
    exact hΨs
  
  obtain ⟨Φ, hΦ, hw₀s⟩ : ∃ Φ : OpenPartialHomeomorph (Eucl (m + 1)) (Eucl (m + 1)),
      ⇑Φ = (fun w => J (h w, pr w)) ∧ w₀ ∈ Φ.source :=
    ⟨hΨe.toOpenPartialHomeomorph _, hΨe.toOpenPartialHomeomorph_coe,
      hΨe.mem_toOpenPartialHomeomorph_source⟩
  have hy₀ : Φ w₀ ∈ Φ.target := Φ.map_source hw₀s
  have hχy₀ : Φ.symm (Φ w₀) = w₀ := Φ.left_inv hw₀s
  have hχC : ContDiffAt ℝ 1 Φ.symm (Φ w₀) := by
    refine Φ.contDiffAt_symm (f₀' := e₀) hy₀ ?_ ?_
    · rw [hχy₀, hΦ]
      exact hΨe.hasFDerivAt
    · rw [hχy₀, hΦ]
      exact hΨc.contDiffAt
  
  
  obtain ⟨Λ, T, hT, hΛ⟩ := hχC.exists_lipschitzOnWith
  have hΩ' : Φ.symm ⁻¹' Ω ∈ 𝓝 (Φ w₀) :=
    (Φ.continuousAt_symm hy₀).preimage_mem_nhds (by rw [hχy₀]; exact hΩ.mem_nhds hw₀)
  have hev : ∀ᶠ y in 𝓝 (Φ w₀),
      (y ∈ Φ.target ∧ ContDiffAt ℝ 1 Φ.symm y ∧ Φ.symm y ∈ Ω) ∧ y ∈ T := by
    filter_upwards [Φ.open_target.mem_nhds hy₀, hχC.eventually (by simp), hΩ', hT]
      with y h1 h2 h3 h4
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  obtain ⟨ε, hε, hεB⟩ := Metric.eventually_nhds_iff_ball.1 hev
  
  have hΨχ : ∀ y ∈ ball (Φ w₀) ε, J (h (Φ.symm y), pr (Φ.symm y)) = y := fun y hy => by
    have h1 := Φ.right_inv (hεB y hy).1.1
    rw [hΦ] at h1
    exact h1
  refine ⟨ball (Φ w₀) ε, Φ.symm, isOpen_ball,
    fun y hy => (hεB y hy).1.2.1.contDiffWithinAt,
    Φ.isOpen_image_symm_of_subset_target isOpen_ball fun y hy => (hεB y hy).1.1,
    ⟨Φ w₀, mem_ball_self hε, hχy₀⟩, ?_, ⟨Λ, hΛ.mono fun y hy => (hεB y hy).2⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hεB y hy).1.2.2
  · intro y hy
    conv_rhs => rw [← hΨχ y hy]
    exact (hJ0 _ _).symm
  · intro s v v' hv hv'
    simp only [← hJ] at hv hv' ⊢
    have hpv : ∀ v : Eucl m, J (s, v) ∈ ball (Φ w₀) ε → pr (Φ.symm (J (s, v))) = v :=
      fun v hv => (hJinj _ _ _ _ (hΨχ _ hv)).2
    calc ‖v - v'‖ = ‖pr (Φ.symm (J (s, v))) - pr (Φ.symm (J (s, v')))‖ := by
          rw [hpv v hv, hpv v' hv']
      _ = ‖pr (Φ.symm (J (s, v)) - Φ.symm (J (s, v')))‖ := by rw [map_sub]
      _ ≤ ‖Φ.symm (J (s, v)) - Φ.symm (J (s, v'))‖ := hprn _

 
private theorem local_to_global : ∀ (P n : ℕ) (Φ : Eucl n → Eucl P) (Ω : Set (Eucl n)) (W : Set (Eucl P)) (f : Eucl P → ℝ) (J g : Eucl P → ℝ≥0∞) (μ ν : Measure (Eucl P)), IsOpen Ω → Continuous Φ → InjOn Φ Ω → Measurable f → MeasurableSet W → W ⊆ Φ '' Ω → (∀ w₀ ∈ Ω, Φ w₀ ∈ W → ∃ O : Set (Eucl n), IsOpen O ∧ w₀ ∈ O ∧ ∀ S : Set (Eucl n), MeasurableSet S → S ⊆ O ∩ (Ω ∩ Φ ⁻¹' W) → AEMeasurable (fun t : ℝ => ∫⁻ x in Φ '' S ∩ f ⁻¹' {t}, g x ∂ν) (volume : Measure ℝ) ∧ ∫⁻ t, (∫⁻ x in Φ '' S ∩ f ⁻¹' {t}, g x ∂ν) ∂(volume : Measure ℝ) = ∫⁻ x in Φ '' S, J x * g x ∂μ) → AEMeasurable (fun t : ℝ => ∫⁻ x in W ∩ f ⁻¹' {t}, g x ∂ν) (volume : Measure ℝ) ∧ ∫⁻ t, (∫⁻ x in W ∩ f ⁻¹' {t}, g x ∂ν) ∂(volume : Measure ℝ) = ∫⁻ x in W, J x * g x ∂μ := by
  intro P n Φ Ω W f J g μ ν hΩ hΦ hinj hf hW hWΦ hloc
  
  have hEm : MeasurableSet (Ω ∩ Φ ⁻¹' W) := hΩ.measurableSet.inter (hΦ.measurable hW)
  have hΦE : Φ '' (Ω ∩ Φ ⁻¹' W) = W := by
    refine Subset.antisymm (image_subset_iff.2 inter_subset_right) fun x hx => ?_
    obtain ⟨w, hwΩ, rfl⟩ := hWΦ hx
    exact ⟨w, ⟨hwΩ, hx⟩, rfl⟩
  
  
  have hloc' : ∀ w : Eucl n, ∃ O : Set (Eucl n), IsOpen O ∧ (w ∈ Ω ∩ Φ ⁻¹' W → w ∈ O) ∧
      ∀ S : Set (Eucl n), MeasurableSet S → S ⊆ O ∩ (Ω ∩ Φ ⁻¹' W) →
        AEMeasurable (fun t : ℝ => ∫⁻ x in Φ '' S ∩ f ⁻¹' {t}, g x ∂ν) (volume : Measure ℝ) ∧
        ∫⁻ t, (∫⁻ x in Φ '' S ∩ f ⁻¹' {t}, g x ∂ν) ∂(volume : Measure ℝ) =
          ∫⁻ x in Φ '' S, J x * g x ∂μ := by
    intro w
    by_cases hw : w ∈ Ω ∩ Φ ⁻¹' W
    · obtain ⟨O, hO, hwO, hS⟩ := hloc w hw.1 hw.2
      exact ⟨O, hO, fun _ => hwO, hS⟩
    · refine ⟨∅, isOpen_empty, fun h => absurd h hw, fun S _ hS => ?_⟩
      rw [empty_inter, subset_empty_iff] at hS
      subst hS
      simp
  choose O hO hwO hOS using hloc'
  
  obtain ⟨T, hTc, hTO⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  obtain ⟨e, hTe⟩ := Set.countable_iff_exists_subset_range.1 hTc
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set (Eucl n), ∀ k, A k = (Ω ∩ Φ ⁻¹' W) ∩ O (e k) :=
    ⟨_, fun _ => rfl⟩
  have hAm : ∀ k, MeasurableSet (A k) := fun k => by
    rw [hA k]
    exact hEm.inter (hO (e k)).measurableSet
  have hAU : ⋃ k, A k = Ω ∩ Φ ⁻¹' W := by
    refine Subset.antisymm (iUnion_subset fun k => (hA k).symm ▸ inter_subset_left) fun w hw => ?_
    have hwT : w ∈ ⋃ i ∈ T, O i := by
      rw [hTO]
      exact mem_iUnion.2 ⟨w, hwO w hw⟩
    obtain ⟨i, hiT, hwi⟩ := mem_iUnion₂.1 hwT
    obtain ⟨k, rfl⟩ := hTe hiT
    exact mem_iUnion.2 ⟨k, (hA k).symm ▸ ⟨hw, hwi⟩⟩
  
  have hDm : ∀ k, MeasurableSet (disjointed A k) := MeasurableSet.disjointed hAm
  have hDE : ∀ k, disjointed A k ⊆ O (e k) ∩ (Ω ∩ Φ ⁻¹' W) := fun k w hw => by
    have h := disjointed_subset A k hw
    rw [hA k] at h
    exact ⟨h.2, h.1⟩
  have hDΩ : ∀ k, disjointed A k ⊆ Ω := fun k =>
    (hDE k).trans (inter_subset_right.trans inter_subset_left)
  have hDU : ⋃ k, disjointed A k = Ω ∩ Φ ⁻¹' W := by rw [iUnion_disjointed, hAU]
  have hLP := fun k => hOS (e k) (disjointed A k) (hDm k) (hDE k)
  
  have hWm : ∀ k, MeasurableSet (Φ '' disjointed A k) := fun k =>
    (hDm k).image_of_continuousOn_injOn hΦ.continuousOn (hinj.mono (hDΩ k))
  have hWd : Pairwise (Function.onFun Disjoint fun k => Φ '' disjointed A k) := fun i j hij =>
    Disjoint.image (disjoint_disjointed A hij) hinj (hDΩ i) (hDΩ j)
  have hWU : ⋃ k, Φ '' disjointed A k = W := by rw [← image_iUnion, hDU, hΦE]
  
  have hslice : (fun t : ℝ => ∫⁻ x in W ∩ f ⁻¹' {t}, g x ∂ν) =
      fun t => ∑' k, ∫⁻ x in Φ '' disjointed A k ∩ f ⁻¹' {t}, g x ∂ν := by
    funext t
    rw [← hWU, iUnion_inter]
    exact lintegral_iUnion (fun k => (hWm k).inter (hf (measurableSet_singleton t)))
      (fun i j hij => (hWd hij).mono inter_subset_left inter_subset_left) _
  
  refine ⟨by rw [hslice]; exact AEMeasurable.tsum fun k => (hLP k).1, ?_⟩
  rw [hslice, lintegral_tsum fun k => (hLP k).1, ← hWU, lintegral_iUnion hWm hWd]
  exact tsum_congr fun k => (hLP k).2

 
private theorem coarea_glue :
    ∀ (X : Type) [MeasurableSpace X] (μ ν : Measure X) (f : X → ℝ) (J g : X → ℝ≥0∞)
      (M : Set X) (W : ℕ → Set X), Measurable f → (∀ i, MeasurableSet (W i)) →
      (∀ i, W i ⊆ M) → Pairwise (Function.onFun Disjoint W) →
      (∀ᵐ x ∂(μ.restrict (M \ ⋃ i, W i)), J x * g x = 0) →
      (∀ᵐ t ∂(volume : Measure ℝ), ν ((M \ ⋃ i, W i) ∩ f ⁻¹' {t}) = 0) →
      (∀ i, AEMeasurable (fun t : ℝ => ∫⁻ x in W i ∩ f ⁻¹' {t}, g x ∂ν) (volume : Measure ℝ) ∧
        ∫⁻ t, (∫⁻ x in W i ∩ f ⁻¹' {t}, g x ∂ν) ∂(volume : Measure ℝ) =
          ∫⁻ x in W i, J x * g x ∂μ) →
      AEMeasurable (fun t : ℝ => ∫⁻ x in M ∩ f ⁻¹' {t}, g x ∂ν) (volume : Measure ℝ) ∧
        ∫⁻ t, (∫⁻ x in M ∩ f ⁻¹' {t}, g x ∂ν) ∂(volume : Measure ℝ) =
          ∫⁻ x in M, J x * g x ∂μ := by
  intro X _ μ ν f J g M W hf hW hWM hdisj hZ hslice hpieces
  
  
  have hsum : (fun t : ℝ => ∫⁻ x in M ∩ f ⁻¹' {t}, g x ∂ν) =ᵐ[volume]
      fun t => ∑' i, ∫⁻ x in W i ∩ f ⁻¹' {t}, g x ∂ν := by
    filter_upwards [hslice] with t ht
    have hset : M ∩ f ⁻¹' {t} =ᵐ[ν] ⋃ i, W i ∩ f ⁻¹' {t} := by
      rw [← iUnion_inter]
      refine ae_eq_set.2 ⟨measure_mono_null (fun x hx => ?_) ht, ?_⟩
      · exact ⟨⟨hx.1.1, fun hxW => hx.2 ⟨hxW, hx.1.2⟩⟩, hx.1.2⟩
      · rw [sdiff_eq_empty.2 (inter_subset_inter_left _ (iUnion_subset hWM)), measure_empty]
    rw [setLIntegral_congr hset]
    exact lintegral_iUnion (fun i => (hW i).inter (hf (measurableSet_singleton t)))
      (fun i j hij => (hdisj hij).mono inter_subset_left inter_subset_left) g
  
  have hM : ∫⁻ x in M, J x * g x ∂μ = ∫⁻ x in ⋃ i, W i, J x * g x ∂μ := by
    rw [← lintegral_inter_add_sdiff (fun x => J x * g x) M (MeasurableSet.iUnion hW),
      inter_eq_right.2 (iUnion_subset hWM), lintegral_congr_ae hZ, lintegral_zero, add_zero]
  refine ⟨(AEMeasurable.tsum fun i => (hpieces i).1).congr hsum.symm, ?_⟩
  rw [lintegral_congr_ae hsum, lintegral_tsum fun i => (hpieces i).1, hM,
    lintegral_iUnion hW hdisj]
  exact tsum_congr fun i => (hpieces i).2

 
private theorem c1_pieces_of_lipschitzOn : ∀ (n : ℕ) (Ω : Set (Eucl n)) (u : Eucl n → ℝ) (K : ℝ≥0), IsOpen Ω → LipschitzOnWith K u Ω → ∃ (h : ℕ → Eucl n → ℝ) (A : ℕ → Set (Eucl n)), (∀ k, ContDiff ℝ 1 (h k)) ∧ (∀ k, A k ⊆ Ω) ∧ (∀ k, ∀ w ∈ A k, u w = h k w ∧ HasFDerivAt u (fderiv ℝ (h k) w) w) ∧ (volume : Measure (Eucl n)) (Ω \ ⋃ k, A k) = 0 := by
  intro n Ω u K hΩ hu
  
  obtain ⟨g, hg, hug⟩ := hu.extend_real
  
  
  choose C h _ hC hh hgh using fun k : ℕ => DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.c1_approximation_real n g K hg
    ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _))
  refine ⟨h, fun k => Ω ∩ C k, hh, fun k => inter_subset_left, fun k w hw => ?_, ?_⟩
  · obtain ⟨hgw, hDw⟩ := hgh k w hw.2
    exact ⟨(hug hw.1).trans hgw,
      hDw.congr_of_eventuallyEq (hug.eventuallyEq_of_mem (hΩ.mem_nhds hw.1))⟩
  · refine nonpos_iff_eq_zero.1 (ge_of_tendsto'
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) fun k => ?_)
    have hsub : Ω \ ⋃ l, Ω ∩ C l ⊆ (C k)ᶜ := fun w hw hwC => hw.2 (mem_iUnion.2 ⟨k, hw.1, hwC⟩)
    exact (measure_mono hsub).trans (hC k).le

 
private theorem lsc_kernel_frame :
    ∀ (m : ℕ) (ℓ : Eucl (m + 1) →L[ℝ] ℝ), ℓ ≠ 0 → ∃ (ι : Eucl m →L[ℝ] Eucl (m + 1)) (p : Eucl (m + 1) →L[ℝ] Eucl m) (e : Eucl (m + 1)), ℓ e = 1 ∧ (∀ v, ‖ι v‖ = ‖v‖) ∧ (∀ v, inner ℝ (ι v) e = 0) ∧ ∀ u, ι (p u) + ℓ u • e = u := by
  intro m ℓ hℓ
  
  set a : Eucl (m + 1) := (InnerProductSpace.toDual ℝ (Eucl (m + 1))).symm ℓ with ha
  have hℓa : ∀ u, ℓ u = inner ℝ a u := fun u => by
    rw [ha, InnerProductSpace.toDual_symm_apply]
  have ha0 : a ≠ 0 := by
    intro h0
    apply hℓ
    ext u
    simp [hℓa, h0]
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha0
  set e : Eucl (m + 1) := (‖a‖ ^ 2)⁻¹ • a with he
  have hℓe : ℓ e = 1 := by
    rw [hℓa, he, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  
  set K : Submodule ℝ (Eucl (m + 1)) := LinearMap.ker ℓ.toLinearMap with hKdef
  have htop : LinearMap.range ℓ.toLinearMap = ⊤ := by
    obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by
      by_contra hcon
      apply hℓ
      ext u
      by_contra hu
      exact hcon ⟨u, by simpa using hu⟩
    rw [eq_top_iff]
    rintro y -
    refine ⟨(y / ℓ u) • u, ?_⟩
    simp [hu]
  have hK : Module.finrank ℝ K = m := by
    rw [hKdef]
    have hrn := LinearMap.finrank_range_add_finrank_ker ℓ.toLinearMap
    rw [htop, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrn
    omega
  
  
  let J : Eucl m ≃ₗᵢ[ℝ] K := ((stdOrthonormalBasis ℝ K).reindex (finCongr hK)).repr.symm
  let ι : Eucl m →L[ℝ] Eucl (m + 1) :=
    K.subtypeL.comp J.toContinuousLinearEquiv.toContinuousLinearMap
  have hιK : ∀ v, ι v ∈ K := fun v => (J v).2
  have hmemK : ∀ u, u - ℓ u • e ∈ K := by
    intro u
    simp [hKdef, LinearMap.mem_ker, hℓe]
  let q : Eucl (m + 1) →L[ℝ] K :=
    (ContinuousLinearMap.id ℝ (Eucl (m + 1)) - ℓ.smulRight e).codRestrict K (by
      intro u
      simpa using hmemK u)
  let p : Eucl (m + 1) →L[ℝ] Eucl m :=
    J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp q
  refine ⟨ι, p, e, hℓe, ?_, ?_, ?_⟩
  · intro v
    change ‖((J v : K) : Eucl (m + 1))‖ = ‖v‖
    rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map]
  · intro v
    have h1 : ℓ (ι v) = 0 := hιK v
    rw [hℓa] at h1
    rw [he, inner_smul_right, real_inner_comm, h1, mul_zero]
  · intro u
    change ((J (J.symm (q u)) : K) : Eucl (m + 1)) + ℓ u • e = u
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp [q]

 
private theorem lsc_c1_extension :
    ∀ (m : ℕ) (g : Eucl m → ℝ) (x : Eucl m), ContDiffAt ℝ 1 g x → ∃ ρ : ℝ, 0 < ρ ∧ ∃ g' : Eucl m → ℝ, ContDiff ℝ 1 g' ∧ ∀ v ∈ ball x ρ, g' v = g v := by
  intro m g x hg
  
  have hev := hg.eventually (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  set ρ := ε / 3 with hρdef
  have hρ : 0 < ρ := by positivity
  
  let χ : ContDiffBump x := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  refine ⟨ρ, hρ, fun y => χ y * g y, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : dist y x < ε
    · exact χ.contDiffAt.mul (hball hy)
    · have hopen : IsOpen {z : Eucl m | 2 * ρ < dist z x} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hy2 : 2 * ρ < dist y x := by
        have := not_lt.1 hy
        linarith
      have hzero : (fun y => χ y * g y) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hy2] with z hz
        have : χ z = 0 := χ.zero_of_le_dist (le_of_lt hz)
        simp [this]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · intro v hv
    have : χ v = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hv)
    simp [this]

 
private theorem lsc_local_graph :
    ∀ (m : ℕ) (h : Eucl (m + 1) → ℝ) (U : Set (Eucl (m + 1))) (w₀ : Eucl (m + 1)), ContDiff ℝ 1 h → IsOpen U → w₀ ∈ U → fderiv ℝ h w₀ ≠ 0 → ∃ (ψ : Eucl m → Eucl (m + 1)) (r : ℝ) (W : Set (Eucl (m + 1))), ContDiff ℝ 1 ψ ∧ 0 < r ∧ IsOpen W ∧ w₀ ∈ W ∧ (∀ v v' : Eucl m, ‖v - v'‖ ≤ ‖ψ v - ψ v'‖) ∧ (∀ v ∈ ball (0 : Eucl m) r, ψ v ∈ U ∧ h (ψ v) = h w₀ ∧ fderiv ℝ h (ψ v) ≠ 0) ∧ ∀ w ∈ W, h w = h w₀ → ∃ v ∈ ball (0 : Eucl m) r, ψ v = w := by
  have hKF := lsc_kernel_frame
  have hC1E := lsc_c1_extension
  intro m h U w₀ hh hU hw₀ hdh
  
  obtain ⟨ι, p, e, hℓe, hιn, hιe, hdec⟩ := hKF m (fderiv ℝ h w₀) hdh
  set ℓ := fderiv ℝ h w₀ with hℓdef
  
  let L : Eucl m × ℝ →L[ℝ] Eucl (m + 1) :=
    ι.comp (ContinuousLinearMap.fst ℝ (Eucl m) ℝ) +
      (ContinuousLinearMap.snd ℝ (Eucl m) ℝ).smulRight e
  let A : Eucl m × ℝ → Eucl (m + 1) := fun q => w₀ + L q
  have hAapp : ∀ q : Eucl m × ℝ, A q = w₀ + ι q.1 + q.2 • e := by
    intro q
    simp [A, L, add_assoc]
  let H : Eucl m × ℝ → ℝ := fun q => h (A q)
  have hAd : ∀ q, HasFDerivAt A L q := fun q => (L.hasFDerivAt).const_add w₀
  have hA0 : A (0, 0) = w₀ := by
    rw [hAapp]
    simp
  have hH : ContDiff ℝ 1 H := hh.comp (contDiff_const.add L.contDiff)
  have hHd : HasFDerivAt H (ℓ.comp L) ((0 : Eucl m), (0 : ℝ)) := by
    have h1 := (hh.differentiable one_ne_zero (A (0, 0))).hasFDerivAt.comp ((0 : Eucl m), (0 : ℝ))
      (hAd (0, 0))
    rw [hA0] at h1
    exact h1
  
  
  let Φ : Eucl m × ℝ → Eucl m × ℝ := fun q => (q.1, H q)
  have hΦC : ContDiff ℝ 1 Φ := contDiff_fst.prodMk hH
  let Φ₀ : (Eucl m × ℝ) →L[ℝ] Eucl m × ℝ :=
    (ContinuousLinearMap.fst ℝ (Eucl m) ℝ).prod (ℓ.comp L)
  let Ψ₀ : (Eucl m × ℝ) →L[ℝ] Eucl m × ℝ :=
    (ContinuousLinearMap.fst ℝ (Eucl m) ℝ).prod
      (ContinuousLinearMap.snd ℝ (Eucl m) ℝ - (ℓ.comp ι).comp (ContinuousLinearMap.fst ℝ (Eucl m) ℝ))
  have hleft : Function.LeftInverse Ψ₀ Φ₀ := by
    rintro ⟨v, s⟩
    simp [Φ₀, Ψ₀, L, hℓe]
  have hright : Function.RightInverse Ψ₀ Φ₀ := by
    rintro ⟨v, t⟩
    simp [Φ₀, Ψ₀, L, hℓe]
  let Φ₀e : (Eucl m × ℝ) ≃L[ℝ] Eucl m × ℝ := ContinuousLinearEquiv.equivOfInverse Φ₀ Ψ₀ hleft hright
  have hΦd : HasFDerivAt Φ (Φ₀e : (Eucl m × ℝ) →L[ℝ] Eucl m × ℝ) ((0 : Eucl m), (0 : ℝ)) :=
    hasFDerivAt_fst.prodMk hHd
  have hΦs : HasStrictFDerivAt Φ (Φ₀e : (Eucl m × ℝ) →L[ℝ] Eucl m × ℝ) ((0 : Eucl m), (0 : ℝ)) := by
    have h1 := hΦC.contDiffAt.hasStrictFDerivAt (x := ((0 : Eucl m), (0 : ℝ))) one_ne_zero
    rwa [hΦd.fderiv] at h1
  
  let T := hΦs.toOpenPartialHomeomorph Φ
  have hsrc : ((0 : Eucl m), (0 : ℝ)) ∈ T.source := hΦs.mem_toOpenPartialHomeomorph_source
  have htgt : ((0 : Eucl m), H ((0 : Eucl m), (0 : ℝ))) ∈ T.target :=
    hΦs.image_mem_toOpenPartialHomeomorph_target
  have hT0 : T.symm ((0 : Eucl m), H ((0 : Eucl m), (0 : ℝ))) = ((0 : Eucl m), (0 : ℝ)) :=
    T.left_inv hsrc
  have hTC : ContDiffAt ℝ 1 T.symm ((0 : Eucl m), H ((0 : Eucl m), (0 : ℝ))) := by
    refine T.contDiffAt_symm (f₀' := Φ₀e) htgt ?_ ?_
    · rw [hT0]
      exact hΦd
    · rw [hT0]
      exact hΦC.contDiffAt
  
  
  let g : Eucl m → ℝ := fun v => (T.symm (v, H ((0 : Eucl m), (0 : ℝ)))).2
  have hg0 : g 0 = 0 := by
    simp only [g, hT0]
  have hgC1 : ContDiffAt ℝ 1 g 0 := by
    have hin : ContDiffAt ℝ 1 (fun v : Eucl m => (v, H ((0 : Eucl m), (0 : ℝ)))) 0 :=
      contDiffAt_id.prodMk contDiffAt_const
    exact contDiffAt_snd.comp (0 : Eucl m)
      (ContDiffAt.comp (f := fun v : Eucl m => (v, H ((0 : Eucl m), (0 : ℝ)))) (0 : Eucl m) hTC hin)
  have hiff : ∀ᶠ q in 𝓝 ((0 : Eucl m), (0 : ℝ)), H q = H ((0 : Eucl m), (0 : ℝ)) ↔ g q.1 = q.2 := by
    have hsrc' : ∀ᶠ q in 𝓝 ((0 : Eucl m), (0 : ℝ)), q ∈ T.source := T.open_source.mem_nhds hsrc
    have htgt' : ∀ᶠ q in 𝓝 ((0 : Eucl m), (0 : ℝ)),
        (q.1, H ((0 : Eucl m), (0 : ℝ))) ∈ T.target :=
      (continuous_fst.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (T.open_target.mem_nhds htgt)
    filter_upwards [hsrc', htgt'] with q hq1 hq2
    constructor
    · intro hq
      have hΦq : T q = (q.1, H ((0 : Eucl m), (0 : ℝ))) := Prod.ext rfl hq
      change (T.symm (q.1, H ((0 : Eucl m), (0 : ℝ)))).2 = q.2
      rw [← hΦq, T.left_inv hq1]
    · intro hq
      have hr : Φ (T.symm (q.1, H ((0 : Eucl m), (0 : ℝ)))) = (q.1, H ((0 : Eucl m), (0 : ℝ))) :=
        T.right_inv hq2
      have hr1 := congrArg Prod.fst hr
      have hr2 := congrArg Prod.snd hr
      have hq' : T.symm (q.1, H ((0 : Eucl m), (0 : ℝ))) = q := Prod.ext hr1 hq
      rw [hq'] at hr2
      exact hr2
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.1 hiff
  
  obtain ⟨ρ, hρ, g', hg'C, hg'eq⟩ := hC1E m g 0 hgC1
  let ψ : Eucl m → Eucl (m + 1) := fun v => w₀ + ι v + g' v • e
  have hψC : ContDiff ℝ 1 ψ := (contDiff_const.add ι.contDiff).add (hg'C.smul contDiff_const)
  have hψ0 : ψ 0 = w₀ := by
    simp [ψ, hg'eq 0 (mem_ball_self hρ), hg0]
  
  have hanti : ∀ v v' : Eucl m, ‖v - v'‖ ≤ ‖ψ v - ψ v'‖ := by
    intro v v'
    have hdiff : ψ v - ψ v' = ι (v - v') + (g' v - g' v') • e := by
      simp only [ψ, map_sub, sub_smul]
      abel
    have horth : inner ℝ (ι (v - v')) ((g' v - g' v') • e) = 0 := by
      rw [inner_smul_right, hιe, mul_zero]
    have hsq : ‖ψ v - ψ v'‖ ^ 2 = ‖v - v'‖ ^ 2 + ‖(g' v - g' v') • e‖ ^ 2 := by
      rw [hdiff, norm_add_sq_real, horth, hιn]
      ring
    have hle : ‖v - v'‖ ^ 2 ≤ ‖ψ v - ψ v'‖ ^ 2 := by
      rw [hsq]
      nlinarith [sq_nonneg ‖(g' v - g' v') • e‖]
    exact le_of_sq_le_sq hle (norm_nonneg _)
  
  have hopen : IsOpen (U ∩ {w | fderiv ℝ h w ≠ 0}) :=
    hU.inter (isOpen_ne_fun (hh.continuous_fderiv one_ne_zero) continuous_const)
  have h1 : ∀ᶠ v in 𝓝 (0 : Eucl m), ψ v ∈ U ∩ {w | fderiv ℝ h w ≠ 0} := by
    apply hψC.continuous.continuousAt.preimage_mem_nhds
    rw [hψ0]
    exact hopen.mem_nhds ⟨hw₀, hdh⟩
  have h2 : ∀ᶠ v in 𝓝 (0 : Eucl m), g v ∈ ball (0 : ℝ) ε := by
    apply hgC1.continuousAt.preimage_mem_nhds
    rw [hg0]
    exact ball_mem_nhds _ hε
  obtain ⟨r₀, hr₀, hr₀ball⟩ := Metric.mem_nhds_iff.1 (h1.and h2)
  set r := min r₀ (min ρ ε) with hrdef
  have hr : 0 < r := lt_min hr₀ (lt_min hρ hε)
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrρ : r ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hrε : r ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  
  
  let W : Set (Eucl (m + 1)) := {w | p (w - w₀) ∈ ball (0 : Eucl m) r ∧ ℓ (w - w₀) ∈ ball (0 : ℝ) ε}
  have hWo : IsOpen W := by
    apply IsOpen.inter
    · exact isOpen_ball.preimage (p.continuous.comp (continuous_id.sub continuous_const))
    · exact isOpen_ball.preimage (ℓ.continuous.comp (continuous_id.sub continuous_const))
  have hw₀W : w₀ ∈ W := by
    simp [W, hr, hε]
  refine ⟨ψ, r, W, hψC, hr, hWo, hw₀W, hanti, ?_, ?_⟩
  
  · intro v hv
    have hvr₀ : v ∈ ball (0 : Eucl m) r₀ := ball_subset_ball hrr₀ hv
    obtain ⟨⟨hU', hd'⟩, hgv⟩ := hr₀ball hvr₀
    refine ⟨hU', ?_, hd'⟩
    have hvρ : v ∈ ball (0 : Eucl m) ρ := ball_subset_ball hrρ hv
    have hvε : v ∈ ball (0 : Eucl m) ε := ball_subset_ball hrε hv
    have hq : ((v, g v) : Eucl m × ℝ) ∈ ball ((0 : Eucl m), (0 : ℝ)) ε := by
      rw [← ball_prod_same]
      exact ⟨hvε, hgv⟩
    have hHq : H (v, g v) = H ((0 : Eucl m), (0 : ℝ)) := (hεball hq).2 rfl
    have hψv : ψ v = A (v, g v) := by
      rw [hAapp]
      simp [ψ, hg'eq v hvρ]
    rw [hψv]
    simpa [H, hA0] using hHq
  
  · intro w hw hhw
    obtain ⟨hpw, hℓw⟩ := hw
    have hAw : A (p (w - w₀), ℓ (w - w₀)) = w := by
      rw [hAapp]
      have := hdec (w - w₀)
      simp only at this ⊢
      rw [add_assoc, this]
      abel
    have hvε : p (w - w₀) ∈ ball (0 : Eucl m) ε := ball_subset_ball hrε hpw
    have hq : ((p (w - w₀), ℓ (w - w₀)) : Eucl m × ℝ) ∈ ball ((0 : Eucl m), (0 : ℝ)) ε := by
      rw [← ball_prod_same]
      exact ⟨hvε, hℓw⟩
    have hHq : H (p (w - w₀), ℓ (w - w₀)) = H ((0 : Eucl m), (0 : ℝ)) := by
      simp only [H]
      rw [hAw, hA0]
      exact hhw
    have hgs : g (p (w - w₀)) = ℓ (w - w₀) := (hεball hq).1 hHq
    refine ⟨p (w - w₀), hpw, ?_⟩
    have hvρ : p (w - w₀) ∈ ball (0 : Eucl m) ρ := ball_subset_ball hrρ hpw
    calc ψ (p (w - w₀)) = w₀ + ι (p (w - w₀)) + g' (p (w - w₀)) • e := rfl
      _ = w₀ + ι (p (w - w₀)) + ℓ (w - w₀) • e := by rw [hg'eq _ hvρ, hgs]
      _ = A (p (w - w₀), ℓ (w - w₀)) := (hAapp (p (w - w₀), ℓ (w - w₀))).symm
      _ = w := hAw

 
private theorem eilenberg_unnormalized : ∀ (X : Type) [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (m : ℕ) (f : X → ℝ) (L : ℝ≥0) (A : Set X), LipschitzOnWith L f A → ∃ ψ : ℝ → ℝ≥0∞, Measurable ψ ∧ (∀ t : ℝ, (μH[(m : ℝ)] : Measure X) (A ∩ f ⁻¹' {t}) ≤ ψ t) ∧ ∫⁻ t, ψ t ≤ 2 * (L : ℝ≥0∞) * (μH[((m + 1 : ℕ) : ℝ)] : Measure X) A := by
  intro X _ _ _ m f L A hf
  
  rcases eq_or_ne L 0 with rfl | hL
  · have hc : (f '' A).Countable := Set.Subsingleton.countable <| by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simpa using hf hx hy
    refine ⟨(f '' A).indicator fun _ => ∞, measurable_const.indicator hc.measurableSet,
      fun t => ?_, ?_⟩
    · by_cases ht : t ∈ f '' A
      · simp [indicator_of_mem ht]
      · have h : A ∩ f ⁻¹' {t} = ∅ :=
          eq_empty_of_forall_notMem fun x hx => ht ⟨x, hx.1, hx.2⟩
        simp [h]
    · rw [lintegral_indicator_const hc.measurableSet, hc.measure_zero, mul_zero]
      exact zero_le
  have h2L : 2 * (L : ℝ≥0∞) ≠ 0 := mul_ne_zero two_ne_zero (ENNReal.coe_ne_zero.2 hL)
  
  by_cases hA : (μH[((m + 1 : ℕ) : ℝ)] : Measure X) A = ∞
  · refine ⟨fun _ => ∞, measurable_const, fun _ => le_top, ?_⟩
    rw [hA, ENNReal.mul_top h2L]
    exact le_top
  
  obtain ⟨ρ, hρpos, hρlim⟩ : ∃ ρ : ℕ → ℝ≥0∞, (∀ k, 0 < ρ k) ∧ Tendsto ρ atTop (𝓝 0) :=
    ⟨fun k => ((k + 1 : ℕ) : ℝ≥0∞)⁻¹, fun k => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _),
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)⟩
  
  choose S hSA hAS hSd hSsum using fun k =>
    eilenberg_near_optimal_cover X ((m + 1 : ℕ) : ℝ) A (ρ k) (ρ k)
      (Nat.cast_nonneg _) (hρpos k) (hρpos k) hA
  choose φ hφm hφt hφi using fun k =>
    eilenberg_cover_majorant X m f L A (S k) hf (hSA k)
  refine ⟨fun t => liminf (fun k => φ k t) atTop, Measurable.liminf hφm, fun t => ?_, ?_⟩
  · calc (μH[(m : ℝ)] : Measure X) (A ∩ f ⁻¹' {t})
        ≤ liminf (fun k => ∑' i, ⨆ (_ : (S k i ∩ (A ∩ f ⁻¹' {t})).Nonempty),
            ediam (S k i ∩ (A ∩ f ⁻¹' {t})) ^ (m : ℝ)) atTop :=
          eilenberg_liminf_cover_bound X (m : ℝ) (A ∩ f ⁻¹' {t}) ρ
            (fun k i => S k i ∩ (A ∩ f ⁻¹' {t})) hρlim
            (fun k i => (ediam_mono inter_subset_left).trans (hSd k i))
            (fun k x hx => by
              obtain ⟨i, hi⟩ := mem_iUnion.1 (hAS k hx.1)
              exact mem_iUnion.2 ⟨i, hi, hx⟩)
      _ ≤ liminf (fun k => φ k t) atTop := liminf_le_liminf (.of_forall fun k => hφt k t)
  · have hlim : Tendsto (fun k => 2 * (L : ℝ≥0∞) *
        ((μH[((m + 1 : ℕ) : ℝ)] : Measure X) A + ρ k)) atTop
        (𝓝 (2 * (L : ℝ≥0∞) * (μH[((m + 1 : ℕ) : ℝ)] : Measure X) A)) := by
      have h := ENNReal.Tendsto.const_mul (a := 2 * (L : ℝ≥0∞))
        (hρlim.const_add ((μH[((m + 1 : ℕ) : ℝ)] : Measure X) A))
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top))
      rwa [add_zero] at h
    calc ∫⁻ t, liminf (fun k => φ k t) atTop
        ≤ liminf (fun k => ∫⁻ t, φ k t) atTop := lintegral_liminf_le hφm
      _ ≤ liminf (fun k => 2 * (L : ℝ≥0∞) *
            ((μH[((m + 1 : ℕ) : ℝ)] : Measure X) A + ρ k)) atTop :=
          liminf_le_liminf (.of_forall fun k => (hφi k).trans (by gcongr; exact hSsum k))
      _ = 2 * (L : ℝ≥0∞) * (μH[((m + 1 : ℕ) : ℝ)] : Measure X) A := hlim.liminf_eq

 
theorem eilenberg : ∀ m : ℕ, ∃ C : ℝ≥0, ∀ (P : ℕ) (f : Eucl P → ℝ) (L : ℝ≥0) (A : Set (Eucl P)), LipschitzOnWith L f A → ∃ φ : ℝ → ℝ≥0∞, Measurable φ ∧ (∀ t : ℝ, (μHE[m] : Measure (Eucl P)) (A ∩ f ⁻¹' {t}) ≤ φ t) ∧ ∫⁻ t, φ t ≤ (C : ℝ≥0∞) * (L : ℝ≥0∞) * (μHE[m + 1] : Measure (Eucl P)) A := by
  intro m
  
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ℝ≥0, ∀ (X : Type) [EMetricSpace X] [MeasurableSpace X] [BorelSpace X],
      (μHE[m] : Measure X) = κ₀ • μH[(m : ℝ)] :=
    ⟨_, fun X _ _ _ => Measure.euclideanHausdorffMeasure_def m⟩
  obtain ⟨κ₁, hκ₁0, hκ₁⟩ : ∃ κ₁ : ℝ≥0, κ₁ ≠ 0 ∧
      ∀ (X : Type) [EMetricSpace X] [MeasurableSpace X] [BorelSpace X],
        (μHE[m + 1] : Measure X) = κ₁ • μH[((m + 1 : ℕ) : ℝ)] :=
    ⟨_, Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero (m + 1),
      fun X _ _ _ => Measure.euclideanHausdorffMeasure_def (m + 1)⟩
  refine ⟨2 * κ₀ / κ₁, fun P f L A hf => ?_⟩
  
  obtain ⟨ψ, hψm, hψt, hψi⟩ := eilenberg_unnormalized (Eucl P) m f L A hf
  refine ⟨fun t => (κ₀ : ℝ≥0∞) * ψ t, hψm.const_mul _, fun t => ?_, ?_⟩
  · rw [hκ₀, Measure.smul_apply, Measure.nnreal_smul_coe_apply]
    dsimp only
    gcongr
    exact hψt t
  · rw [lintegral_const_mul _ hψm, hκ₁, Measure.smul_apply, Measure.nnreal_smul_coe_apply]
    have hC : ((2 * κ₀ / κ₁ : ℝ≥0) : ℝ≥0∞) * κ₁ = 2 * κ₀ := by
      rw [← ENNReal.coe_mul, div_mul_cancel₀ _ hκ₁0, ENNReal.coe_mul, ENNReal.coe_ofNat]
    calc (κ₀ : ℝ≥0∞) * ∫⁻ t, ψ t
        ≤ κ₀ * (2 * L * (μH[((m + 1 : ℕ) : ℝ)] : Measure (Eucl P)) A) := by gcongr
      _ = ((2 * κ₀ / κ₁ : ℝ≥0) : ℝ≥0∞) * κ₁ * L * (μH[((m + 1 : ℕ) : ℝ)] : Measure (Eucl P)) A := by
        rw [hC]; ring
      _ = ((2 * κ₀ / κ₁ : ℝ≥0) : ℝ≥0∞) * L * (κ₁ * (μH[((m + 1 : ℕ) : ℝ)] : Measure (Eucl P)) A) := by
        ring

 
private theorem box_bulk : ∀ (P n : ℕ) (Φ : Eucl n → Eucl P) (Ω : Set (Eucl n)) (B : Set (Eucl n)) (χ : Eucl n → Eucl n) (S : Set (Eucl n)) (ψ : Eucl P → ℝ≥0∞), IsOpen Ω → (∃ K : ℝ≥0, LipschitzOnWith K Φ Ω) → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → IsOpen B → ContDiffOn ℝ 1 χ B → InjOn χ B → χ '' B ⊆ Ω → MeasurableSet S → S ⊆ χ '' B → Measurable ψ → ∫⁻ x in Φ '' S, ψ x ∂(μHE[n] : Measure (Eucl P)) = ∫⁻ y, (B ∩ χ ⁻¹' S).indicator (fun y => ENNReal.ofReal |(fderiv ℝ χ y).det| * (ψ (Φ (χ y)) * ENNReal.ofReal (Real.sqrt (Matrix.of fun i j => inner ℝ (fderiv ℝ Φ (χ y) (EuclideanSpace.single i 1)) (fderiv ℝ Φ (χ y) (EuclideanSpace.single j 1))).det))) y ∂(volume : Measure (Eucl n)) := by
  intro P n Φ Ω B χ S ψ hΩ ⟨K, hK⟩ ⟨c, hc, hΦ⟩ hB hχ hχinj hχΩ hS hSχ hψ
  
  have hinj : InjOn Φ Ω := by
    intro w hw w' hw' h
    have h1 := hΦ w hw w' hw'
    rw [h, sub_self, norm_zero] at h1
    have h2 : ‖w - w'‖ ≤ 0 := by
      by_contra h3
      exact absurd h1 (not_le.mpr (mul_pos hc (lt_of_not_ge h3)))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  have hcont : ContinuousOn Φ Ω := hK.continuousOn
  
  have hSΩ : S ⊆ Ω := hSχ.trans hχΩ
  have hΦS : MeasurableSet (Φ '' S) :=
    hS.image_of_continuousOn_injOn (hcont.mono hSΩ) (hinj.mono hSΩ)
  have hpre : Ω ∩ Φ ⁻¹' (Φ '' S) = S := by
    ext w
    constructor
    · rintro ⟨hw, w', hw'S, hΦw⟩
      rwa [← hinj (hSΩ hw'S) hw hΦw]
    · intro hw
      exact ⟨hSΩ hw, w, hw, rfl⟩
  
  obtain ⟨-, -, harea⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.chart_change_of_variables P n Φ Ω (Φ '' S) ψ hΩ
    ⟨K, hK⟩ ⟨c, hc, hΦ⟩ (image_mono hSΩ) hΦS.nullMeasurableSet hψ.aemeasurable
  rw [hpre] at harea
  
  classical
  have hS' : MeasurableSet (B ∩ χ ⁻¹' S) := by
    have hm : Measurable (B.piecewise χ (fun _ => (0 : Eucl n))) :=
      hχ.continuousOn.measurable_piecewise continuousOn_const hB.measurableSet
    have heq : B ∩ χ ⁻¹' S = B ∩ (B.piecewise χ (fun _ => (0 : Eucl n))) ⁻¹' S := by
      ext y
      simp only [mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨hy, hyS⟩
        exact ⟨hy, by rwa [Set.piecewise_eq_of_mem _ _ _ hy]⟩
      · rintro ⟨hy, hyS⟩
        exact ⟨hy, by rwa [Set.piecewise_eq_of_mem _ _ _ hy] at hyS⟩
    rw [heq]
    exact hB.measurableSet.inter (hm hS)
  
  have himg : χ '' (B ∩ χ ⁻¹' S) = S := by
    ext w
    constructor
    · rintro ⟨y, ⟨-, hy⟩, rfl⟩
      exact hy
    · intro hw
      obtain ⟨y, hyB, rfl⟩ := hSχ hw
      exact ⟨y, ⟨hyB, hw⟩, rfl⟩
  
  have hder : ∀ y ∈ B ∩ χ ⁻¹' S, HasFDerivWithinAt χ (fderiv ℝ χ y) (B ∩ χ ⁻¹' S) y := by
    intro y hy
    have hd : DifferentiableAt ℝ χ y :=
      (hχ.differentiableOn one_ne_zero y hy.1).differentiableAt (hB.mem_nhds hy.1)
    exact hd.hasFDerivAt.hasFDerivWithinAt
  
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (Eucl n)) hS'
    hder (hχinj.mono inter_subset_left) (fun w => ψ (Φ w) * ENNReal.ofReal (Real.sqrt
      (Matrix.of fun i j => inner ℝ (fderiv ℝ Φ w (EuclideanSpace.single i 1))
        (fderiv ℝ Φ w (EuclideanSpace.single j 1))).det))
  rw [himg] at hcov
  
  rw [harea, hcov, lintegral_indicator hS']

 
private theorem box_slice_area : ∀ (P m : ℕ) (Φ : Eucl (m + 1) → Eucl P) (Ω : Set (Eucl (m + 1))) (B : Set (Eucl (m + 1))) (χ : Eucl (m + 1) → Eucl (m + 1)) (S : Set (Eucl (m + 1))) (g : Eucl P → ℝ≥0∞), ContDiff ℝ 1 Φ → (∃ K : ℝ≥0, LipschitzOnWith K Φ Ω) → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → IsOpen B → ContDiffOn ℝ 1 χ B → χ '' B ⊆ Ω → (∃ Λ : ℝ≥0, LipschitzOnWith Λ χ B) → (∀ (t : ℝ) (v v' : Eucl m), (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v)) ∈ B → (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v')) ∈ B → ‖v - v'‖ ≤ ‖χ ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v))) - χ ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v')))‖) → MeasurableSet S → Measurable g → ∀ t : ℝ, ∫⁻ x in (fun v : Eucl m => Φ (χ ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v))))) '' {v : Eucl m | (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v)) ∈ B ∩ χ ⁻¹' S}, g x ∂(μHE[m] : Measure (Eucl P)) = ∫⁻ v : Eucl m, (B ∩ χ ⁻¹' S).indicator (fun y => g (Φ (χ y)) * ENNReal.ofReal (Real.sqrt (Matrix.of fun i j : Fin m => inner ℝ (fderiv ℝ Φ (χ y) (fderiv ℝ χ y (EuclideanSpace.single i.succ 1))) (fderiv ℝ Φ (χ y) (fderiv ℝ χ y (EuclideanSpace.single j.succ 1)))).det)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v))) ∂(volume : Measure (Eucl m)) := by
  intro P m Φ Ω B χ S g hΦ ⟨K, hK⟩ ⟨c, hc, hΦc⟩ hB hχ hχΩ ⟨Λ, hΛ⟩ hslice hS hg t
  classical
  
  let ιl : Eucl m →ₗ[ℝ] Eucl (m + 1) :=
    { toFun := fun z => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
        (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ z))
      map_add' := fun z w => by
        ext j
        refine Fin.cases ?_ (fun j => ?_) j <;> simp
      map_smul' := fun a z => by
        ext j
        refine Fin.cases ?_ (fun j => ?_) j <;> simp }
  let ι : Eucl m →L[ℝ] Eucl (m + 1) := LinearMap.toContinuousLinearMap ιl
  let e : Eucl m → Eucl (m + 1) := fun v =>
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v))
  have he_split : ∀ v, e v = e 0 + ι v := by
    intro v
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [e, ι, ιl]
  have hι_single : ∀ i : Fin m,
      ι (EuclideanSpace.single i 1) = EuclideanSpace.single i.succ 1 := by
    intro i
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [ι, ιl]
  have hι_norm : ∀ z, ‖ι z‖ = ‖z‖ := by
    intro z
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
    simp [ι, ιl]
  have he_iso : Isometry e := by
    refine Isometry.of_dist_eq fun v w => ?_
    rw [dist_eq_norm, dist_eq_norm, he_split v, he_split w, add_sub_add_left_eq_sub, ← map_sub,
      hι_norm]
  have he_cont : Continuous e := he_iso.continuous
  have he_d : ∀ v, HasFDerivAt e ι v := fun v =>
    (ι.hasFDerivAt.const_add (e 0)).congr_of_eventuallyEq (Eventually.of_forall he_split)
  
  
  let Bt : Set (Eucl m) := e ⁻¹' B
  let St : Set (Eucl m) := {v | e v ∈ B ∩ χ ⁻¹' S}
  have hBt : IsOpen Bt := hB.preimage he_cont
  have hSt_sub : St ⊆ Bt := fun v hv => hv.1
  have hS' : MeasurableSet (B ∩ χ ⁻¹' S) := by
    have hm : Measurable (B.piecewise χ (fun _ => (0 : Eucl (m + 1)))) :=
      hχ.continuousOn.measurable_piecewise continuousOn_const hB.measurableSet
    have heq : B ∩ χ ⁻¹' S = B ∩ (B.piecewise χ (fun _ => (0 : Eucl (m + 1)))) ⁻¹' S := by
      ext y
      simp only [mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨hy, hyS⟩
        exact ⟨hy, by rwa [Set.piecewise_eq_of_mem _ _ _ hy]⟩
      · rintro ⟨hy, hyS⟩
        exact ⟨hy, by rwa [Set.piecewise_eq_of_mem _ _ _ hy] at hyS⟩
    rw [heq]
    exact hB.measurableSet.inter (hm hS)
  have hSt : MeasurableSet St := he_cont.measurable hS'
  
  
  let σ : Eucl m → Eucl P := fun v => Φ (χ (e v))
  have hχe : LipschitzOnWith (Λ * 1) (χ ∘ e) Bt :=
    hΛ.comp he_iso.lipschitzWith.lipschitzOnWith (fun v hv => hv)
  have hσlip : LipschitzOnWith (K * (Λ * 1)) σ Bt :=
    hK.comp hχe (fun v hv => hχΩ ⟨e v, hv, rfl⟩)
  have hσanti : ∀ w ∈ Bt, ∀ w' ∈ Bt, c * ‖w - w'‖ ≤ ‖σ w - σ w'‖ := by
    intro w hw w' hw'
    calc c * ‖w - w'‖ ≤ c * ‖χ (e w) - χ (e w')‖ :=
          mul_le_mul_of_nonneg_left (hslice t w w' hw hw') hc.le
      _ ≤ ‖σ w - σ w'‖ := hΦc _ (hχΩ ⟨e w, hw, rfl⟩) _ (hχΩ ⟨e w', hw', rfl⟩)
  have hinj : InjOn σ Bt := by
    intro w hw w' hw' h
    have h1 := hσanti w hw w' hw'
    rw [h, sub_self, norm_zero] at h1
    have h2 : ‖w - w'‖ ≤ 0 := by
      by_contra h3
      exact absurd h1 (not_le.mpr (mul_pos hc (lt_of_not_ge h3)))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  
  have hAt : MeasurableSet (σ '' St) :=
    hSt.image_of_continuousOn_injOn (hσlip.continuousOn.mono hSt_sub) (hinj.mono hSt_sub)
  have hpre : Bt ∩ σ ⁻¹' (σ '' St) = St := by
    ext v
    constructor
    · rintro ⟨hv, w, hw, hwv⟩
      rwa [← hinj (hSt_sub hw) hv hwv]
    · intro hv
      exact ⟨hSt_sub hv, v, hv, rfl⟩
  
  obtain ⟨-, -, harea⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.chart_change_of_variables P m σ Bt (σ '' St) g hBt
    ⟨_, hσlip⟩ ⟨c, hc, hσanti⟩ (image_mono hSt_sub) hAt.nullMeasurableSet hg.aemeasurable
  rw [hpre] at harea
  
  
  have hderiv : ∀ v ∈ Bt, ∀ i : Fin m, fderiv ℝ σ v (EuclideanSpace.single i 1) =
      fderiv ℝ Φ (χ (e v)) (fderiv ℝ χ (e v) (EuclideanSpace.single i.succ 1)) := by
    intro v hv i
    have hev : e v ∈ B := hv
    have hχd : HasFDerivAt χ (fderiv ℝ χ (e v)) (e v) :=
      ((hχ.differentiableOn_one (e v) hev).differentiableAt (hB.mem_nhds hev)).hasFDerivAt
    have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (χ (e v))) (χ (e v)) :=
      (hΦ.differentiable_one (χ (e v))).hasFDerivAt
    have hσd : HasFDerivAt σ ((fderiv ℝ Φ (χ (e v))).comp ((fderiv ℝ χ (e v)).comp ι)) v :=
      hΦd.comp v (hχd.comp v (he_d v))
    rw [hσd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hι_single]
  
  change ∫⁻ x in σ '' St, g x ∂(μHE[m] : Measure (Eucl P)) =
    ∫⁻ v, (B ∩ χ ⁻¹' S).indicator _ (e v) ∂(volume : Measure (Eucl m))
  rw [harea, ← lintegral_indicator hSt]
  refine lintegral_congr fun v => ?_
  by_cases hv : v ∈ St
  · have hev : e v ∈ B ∩ χ ⁻¹' S := hv
    rw [indicator_of_mem hv, indicator_of_mem hev]
    change g (Φ (χ (e v))) * _ = _
    simp only [hderiv v hv.1]
  · have hev : e v ∉ B ∩ χ ⁻¹' S := hv
    rw [indicator_of_notMem hv, indicator_of_notMem hev]

 
private theorem chart_data :
    ∀ (P m : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) (m + 1))
      (f : Eucl P → ℝ) (L : ℝ≥0) (G : Eucl P → Eucl P), IsOpen U →
      IsRectifiableTriple U (m + 1) M θ ξ → LipschitzWith L f →
      (∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∀ Q : Submodule ℝ (Eucl P),
        HasWeightedApproximateTangentSpaceAt (m + 1) M θ x Q →
          G x ∈ Q ∧ ∀ u ∈ Q, HasDerivAt (fun s : ℝ => f (x + s • u)) (inner ℝ (G x) u) 0) →
      ∃ (Φ : ℕ → Eucl (m + 1) → Eucl P) (Ω A : ℕ → Set (Eucl (m + 1)))
        (h : ℕ → Eucl (m + 1) → ℝ), (∀ j, IsOpen (Ω j)) ∧ (∀ j, ContDiff ℝ 1 (Φ j)) ∧
        (∀ j, ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω j, ∀ w' ∈ Ω j, c * ‖w - w'‖ ≤ ‖Φ j w - Φ j w'‖) ∧
        (∀ j, A j ⊆ Ω j) ∧ (∀ j, ContDiff ℝ 1 (h j)) ∧ (∀ j, ∀ w ∈ A j, f (Φ j w) = h j w) ∧
        (μHE[m + 1] : Measure (Eucl P)) (M \ ⋃ j, Φ j '' A j) = 0 ∧
        ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∀ j, ∀ w ∈ A j, Φ j w = x →
          HasWeightedApproximateTangentSpaceAt (m + 1) M θ x
            (LinearMap.range (fderiv ℝ (Φ j) w).toLinearMap) ∧
          G x ∈ LinearMap.range (fderiv ℝ (Φ j) w).toLinearMap ∧
          ∀ u : Eucl (m + 1), inner ℝ (G x) (fderiv ℝ (Φ j) w u) = fderiv ℝ (h j) w u := by
  intro P m U M θ ξ f L G hU hT hf hTG
  
  
  obtain ⟨Φ', Ω', hΩ', hΦ', hΦ'L, hΦ'a, hcov⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.countably_rectifiable_c1_cover P (m + 1) M hT.countablyRectifiable
  choose K hK using hΦ'L
  
  
  choose h' A' hh' hA'Ω hA' hA'null using fun i : ℕ =>
    c1_pieces_of_lipschitzOn (m + 1) (Ω' i) (f ∘ Φ' i) (L * K i)
      (hΩ' i) (hf.comp_lipschitzOnWith (hK i))
  
  
  have htan : ∀ i, ∀ᵐ y ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∀ w ∈ Ω' i,
      Φ' i w = y → HasWeightedApproximateTangentSpaceAt (m + 1) M θ y
        (LinearMap.range (fderiv ℝ (Φ' i) w).toLinearMap) := by
    intro i
    
    have hS : MeasurableSet (Φ' i '' Ω' i) := by
      obtain ⟨c, hc, hcΦ⟩ := hΦ'a i
      refine (hΩ' i).measurableSet.image_of_continuousOn_injOn (hΦ' i).continuous.continuousOn
        fun w hw w' hw' hww' => ?_
      have h0 := hcΦ w hw w' hw'
      rw [hww', sub_self, norm_zero] at h0
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h0 hc))
    have h := DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.weighted_tangent_on_c1_chart P (m + 1) U M θ (Φ' i)
      (Ω' i) hU hT.subset hT.nullMeasurableSet hT.pos hT.integrableOn (hΩ' i) (hΦ' i) (hΦ'a i)
    rw [inter_comm M, ← Measure.restrict_restrict hS, ae_restrict_iff' hS] at h
    filter_upwards [h] with y hy w hw hwy
    exact hy ⟨w, hw, hwy⟩ w hw hwy
  
  
  
  have hline : ∀ i k, ∀ w ∈ A' i k, ∀ u : Eucl (m + 1),
      HasDerivAt (fun t : ℝ => f (Φ' i w + t • fderiv ℝ (Φ' i) w u)) (fderiv ℝ (h' i k) w u) 0 := by
    let ι : ℝ →L[ℝ] Eucl 1 := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
    let π : Eucl 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hπι : ∀ r, π (ι r) = r := fun r => by simp [π, ι]
    intro i k w hw u
    have hD : HasFDerivAt ((ι ∘ f) ∘ Φ' i) (ι.comp (fderiv ℝ (h' i k) w)) w :=
      ι.hasFDerivAt.comp w (hA' i k w hw).2
    have h := π.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_line_of_comp (m + 1) P 1 (ι ∘ f) (Φ' i) w
        ⟨‖ι‖₊ * L, univ, univ_mem, (ι.lipschitzWith.comp hf).lipschitzOnWith⟩
        ((hΦ' i).differentiable one_ne_zero w) hD.differentiableAt u)
    rw [hD.fderiv] at h
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, hπι] using h
  
  refine ⟨fun j => Φ' (Nat.unpair j).1, fun j => Ω' (Nat.unpair j).1,
    fun j => A' (Nat.unpair j).1 (Nat.unpair j).2, fun j => h' (Nat.unpair j).1 (Nat.unpair j).2,
    fun j => hΩ' _, fun j => hΦ' _, fun j => hΦ'a _, fun j => hA'Ω _ _, fun j => hh' _ _,
    fun j w hw => (hA' _ _ w hw).1, ?_, ?_⟩
  · have hsub : M \ ⋃ j, Φ' (Nat.unpair j).1 '' A' (Nat.unpair j).1 (Nat.unpair j).2 ⊆
    
        (M \ ⋃ i, Φ' i '' Ω' i) ∪ ⋃ i, Φ' i '' (Ω' i \ ⋃ k, A' i k) := by
      rintro x ⟨hxM, hx⟩
      by_cases hxi : x ∈ ⋃ i, Φ' i '' Ω' i
      · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hxi
        refine mem_union_right _ (mem_iUnion.2 ⟨i, w, ⟨hw, fun hwA => hx ?_⟩, rfl⟩)
        obtain ⟨k, hk⟩ := mem_iUnion.1 hwA
        exact mem_iUnion.2 ⟨Nat.pair i k, w, by simpa only [Nat.unpair_pair] using hk,
          by simp only [Nat.unpair_pair]⟩
      · exact mem_union_left _ ⟨hxM, hxi⟩
    refine measure_mono_null hsub (measure_union_null hcov (measure_iUnion_null fun i => ?_))
    have hle : (μHE[m + 1] : Measure (Eucl P)) (Φ' i '' (Ω' i \ ⋃ k, A' i k)) ≤
        (K i : ℝ≥0∞) ^ (m + 1) * (μHE[m + 1] : Measure (Eucl (m + 1))) (Ω' i \ ⋃ k, A' i k) :=
      LipschitzOnWith.euclideanHausdorffMeasure_image_le (m + 1)
        ((hK i).mono sdiff_subset)
    rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hA'null i, mul_zero,
      nonpos_iff_eq_zero] at hle
  · filter_upwards [ae_all_iff.2 htan, hTG] with x hx hxG j w hw hwx
    have hwT := hx (Nat.unpair j).1 w (hA'Ω _ _ hw) hwx
    obtain ⟨hGT, hGd⟩ := hxG _ hwT
    refine ⟨hwT, hGT, fun u => (hGd _ (LinearMap.mem_range.2 ⟨u, rfl⟩)).unique ?_⟩
    subst hwx
    exact hline (Nat.unpair j).1 (Nat.unpair j).2 w hw u

 
private theorem box_coarea : ∀ (P m : ℕ) (Φ : Eucl (m + 1) → Eucl P) (Ω : Set (Eucl (m + 1))) (h : Eucl (m + 1) → ℝ) (f : Eucl P → ℝ) (G : Eucl P → Eucl P) (B : Set (Eucl (m + 1))) (χ : Eucl (m + 1) → Eucl (m + 1)) (S : Set (Eucl (m + 1))), IsOpen Ω → ContDiff ℝ 1 Φ → (∃ K : ℝ≥0, LipschitzOnWith K Φ Ω) → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → ContDiff ℝ 1 h → Measurable G → IsOpen B → ContDiffOn ℝ 1 χ B → χ '' B ⊆ Ω → (∃ Λ : ℝ≥0, LipschitzOnWith Λ χ B) → (∀ y ∈ B, h (χ y) = y 0) → (∀ (t : ℝ) (v v' : Eucl m), (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v)) ∈ B → (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v')) ∈ B → ‖v - v'‖ ≤ ‖χ ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v))) - χ ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v')))‖) → MeasurableSet S → S ⊆ χ '' B → (∀ w ∈ S, f (Φ w) = h w ∧ G (Φ w) ∈ LinearMap.range (fderiv ℝ Φ w).toLinearMap ∧ ∀ u, inner ℝ (G (Φ w)) (fderiv ℝ Φ w u) = fderiv ℝ h w u) → ∀ g : Eucl P → ℝ≥0∞, Measurable g → AEMeasurable (fun t : ℝ => ∫⁻ x in Φ '' S ∩ f ⁻¹' {t}, g x ∂(μHE[m] : Measure (Eucl P))) (volume : Measure ℝ) ∧ ∫⁻ t, (∫⁻ x in Φ '' S ∩ f ⁻¹' {t}, g x ∂(μHE[m] : Measure (Eucl P))) ∂(volume : Measure ℝ) = ∫⁻ x in Φ '' S, ‖G x‖ₑ * g x ∂(μHE[m + 1] : Measure (Eucl P)) := by
  intro P m Φ Ω h f G B χ S hΩ hΦ hK hc hh hG hB hχ hχΩ hΛ hχh hslice hS hSB hpt g hg
  
  have hcons0 : ∀ (t : ℝ) (v : Eucl m),
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v)) 0
        = t := fun t v => by simp
  have hrecon : ∀ y : Eucl (m + 1), (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons (y 0)
      (EuclideanSpace.equiv (Fin m) ℝ ((EuclideanSpace.equiv (Fin m) ℝ).symm fun i => y i.succ)))
        = y := by
    intro y
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  
  
  have hinj : InjOn χ B := by
    intro y hy y' hy' hyy
    have h0 : y 0 = y' 0 := by rw [← hχh y hy, ← hχh y' hy', hyy]
    have hy1 := hrecon y
    have hy2 := hrecon y'
    rw [h0] at hy1
    have hle := hslice (y' 0) _ _ (hy1.symm ▸ hy) (hy2.symm ▸ hy')
    rw [hy1, hy2, hyy, sub_self, norm_zero] at hle
    rw [← hy1, sub_eq_zero.mp (norm_le_zero_iff.mp hle), hy2]
  
  have hderiv : ∀ y ∈ B, ∀ z : Eucl (m + 1), fderiv ℝ h (χ y) (fderiv ℝ χ y z) = z 0 := by
    intro y hy z
    have hχd : HasFDerivAt χ (fderiv ℝ χ y) y :=
      ((hχ.differentiableOn one_ne_zero y hy).differentiableAt (hB.mem_nhds hy)).hasFDerivAt
    have hhd : HasFDerivAt h (fderiv ℝ h (χ y)) (χ y) :=
      (hh.differentiable one_ne_zero (χ y)).hasFDerivAt
    have h2 : HasFDerivAt (h ∘ χ) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))) y := by
      refine (EuclideanSpace.proj (𝕜 := ℝ) _).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [hB.mem_nhds hy] with y' hy'
      simp [hχh y' hy']
    have h3 := congrArg (fun L : Eucl (m + 1) →L[ℝ] ℝ => L z) ((hhd.comp y hχd).unique h2)
    simpa using h3
  
  
  have hJ : ∀ y ∈ B ∩ χ ⁻¹' S, ENNReal.ofReal |(fderiv ℝ χ y).det| *
      (‖G (Φ (χ y))‖ₑ * g (Φ (χ y)) * ENNReal.ofReal (Real.sqrt (Matrix.of fun i j =>
        inner ℝ (fderiv ℝ Φ (χ y) (EuclideanSpace.single i 1))
          (fderiv ℝ Φ (χ y) (EuclideanSpace.single j 1))).det)) =
      g (Φ (χ y)) * ENNReal.ofReal (Real.sqrt (Matrix.of fun i j : Fin m =>
        inner ℝ (fderiv ℝ Φ (χ y) (fderiv ℝ χ y (EuclideanSpace.single i.succ 1)))
          (fderiv ℝ Φ (χ y) (fderiv ℝ χ y (EuclideanSpace.single j.succ 1)))).det) := by
    rintro y ⟨hy, hyS⟩
    obtain ⟨-, hγ, hdual⟩ := hpt (χ y) hyS
    rw [jacobian_identity P m (fderiv ℝ Φ (χ y)) (fderiv ℝ χ y)
      (G (Φ (χ y))) hγ fun z => (hdual _).trans (hderiv y hy z),
      ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    ring
  
  have hset : ∀ t : ℝ, Φ '' S ∩ f ⁻¹' {t} = (fun v : Eucl m => Φ (χ
      ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
        (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v)))))
        '' {v : Eucl m | (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons t (EuclideanSpace.equiv (Fin m) ℝ v)) ∈ B ∩ χ ⁻¹' S} := by
    intro t
    ext x
    constructor
    · rintro ⟨⟨w, hwS, rfl⟩, hft⟩
      obtain ⟨y, hyB, rfl⟩ := hSB hwS
      have ht : y 0 = t := by
        rw [← hχh y hyB, ← (hpt _ hwS).1]
        exact hft
      refine ⟨(EuclideanSpace.equiv (Fin m) ℝ).symm fun i => y i.succ, ?_, ?_⟩
      · rw [mem_ofPred_eq, ← ht, hrecon]
        exact ⟨hyB, hwS⟩
      · simp only
        rw [← ht, hrecon]
    · rintro ⟨v, ⟨hvB, hvS⟩, rfl⟩
      refine ⟨⟨_, hvS, rfl⟩, ?_⟩
      rw [mem_preimage, mem_singleton_iff, (hpt _ hvS).1, hχh _ hvB, hcons0]
  
  
  obtain ⟨hτ, hsplit⟩ := lintegral_cons m _
    (box_integrand_measurable P m Φ B χ S g hΦ hB hχ hS hg)
  
  have hslice_eq := fun t : ℝ => (hset t).symm ▸
    box_slice_area P m Φ Ω B χ S g hΦ hK hc hB hχ hχΩ hΛ hslice hS hg t
  
  have hbulk := box_bulk P (m + 1) Φ Ω B χ S (fun x => ‖G x‖ₑ * g x)
    hΩ hK hc hB hχ hinj hχΩ hS hSB (hG.enorm.mul hg)
  refine ⟨(funext hslice_eq ▸ hτ).aemeasurable, ?_⟩
  
  rw [lintegral_congr hslice_eq, ← hsplit, hbulk]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ B ∩ χ ⁻¹' S
  · rw [indicator_of_mem hy, indicator_of_mem hy, hJ y hy]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy]

 
private theorem lsc_tangent_range :
    ∀ (P m : ℕ) (ψ : Eucl m → Eucl (m + 1)) (Φ : Eucl (m + 1) → Eucl P) (h : Eucl (m + 1) → ℝ) (V : Set (Eucl m)) (c : ℝ) (v : Eucl m), IsOpen V → v ∈ V → 0 < c → DifferentiableAt ℝ ψ v → DifferentiableAt ℝ Φ (ψ v) → DifferentiableAt ℝ h (ψ v) → fderiv ℝ h (ψ v) ≠ 0 → (∀ v' ∈ V, ∀ v'' ∈ V, c * ‖v' - v''‖ ≤ ‖ψ v' - ψ v''‖) → (∀ v' ∈ V, h (ψ v') = h (ψ v)) → LinearMap.range (fderiv ℝ (Φ ∘ ψ) v).toLinearMap = Submodule.map (fderiv ℝ Φ (ψ v)).toLinearMap (LinearMap.ker (fderiv ℝ h (ψ v)).toLinearMap) := by
  intro P m ψ Φ h V c v hV hv hc hψd hΦd hhd hdh hanti hconst
  
  have hlow := DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.chart_fderiv_lower_bound (m + 1) m ψ V c v hV hv hψd hanti
  have hinj : Function.Injective (fderiv ℝ ψ v) := by
    intro a b hab
    have h1 := hlow (a - b)
    rw [map_sub, hab, sub_self, norm_zero] at h1
    have h2 : ‖a - b‖ ≤ 0 := by nlinarith [norm_nonneg (a - b)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  
  have hev : (h ∘ ψ) =ᶠ[𝓝 v] fun _ => h (ψ v) := by
    filter_upwards [hV.mem_nhds hv] with v' hv' using hconst v' hv'
  have hzero : fderiv ℝ (h ∘ ψ) v = 0 := by
    rw [hev.fderiv_eq]
    exact fderiv_const_apply _
  have hcomp : fderiv ℝ (h ∘ ψ) v = (fderiv ℝ h (ψ v)).comp (fderiv ℝ ψ v) :=
    fderiv_comp v hhd hψd
  have hle : LinearMap.range (fderiv ℝ ψ v).toLinearMap ≤
      LinearMap.ker (fderiv ℝ h (ψ v)).toLinearMap := by
    rintro _ ⟨u, rfl⟩
    have h3 := congrArg (fun L : Eucl m →L[ℝ] ℝ => L u) (hcomp.symm.trans hzero)
    simpa using h3
  
  have hrange : Module.finrank ℝ (LinearMap.range (fderiv ℝ ψ v).toLinearMap) = m := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have htop : LinearMap.range (fderiv ℝ h (ψ v)).toLinearMap = ⊤ := by
    obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ h (ψ v) u ≠ 0 := by
      by_contra hcon
      apply hdh
      ext u
      by_contra hu
      exact hcon ⟨u, by simpa using hu⟩
    rw [eq_top_iff]
    rintro y -
    refine ⟨(y / fderiv ℝ h (ψ v) u) • u, ?_⟩
    simp [hu]
  have hker : Module.finrank ℝ (LinearMap.ker (fderiv ℝ h (ψ v)).toLinearMap) = m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ h (ψ v)).toLinearMap
    rw [htop, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrn
    omega
  have heq : LinearMap.range (fderiv ℝ ψ v).toLinearMap =
      LinearMap.ker (fderiv ℝ h (ψ v)).toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq hle (hrange.trans hker.symm)
  
  rw [fderiv_comp v hΦd hψd]
  change LinearMap.range ((fderiv ℝ Φ (ψ v)).toLinearMap.comp (fderiv ℝ ψ v).toLinearMap) = _
  rw [LinearMap.range_comp, heq]

 
theorem level_set_charts :
    ∀ (P m : ℕ) (Φ : Eucl (m + 1) → Eucl P) (Ω : Set (Eucl (m + 1))) (h : Eucl (m + 1) → ℝ) (t : ℝ), IsOpen Ω → ContDiff ℝ 1 Φ → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → ContDiff ℝ 1 h → ∃ (Ψ : ℕ → Eucl m → Eucl P) (V : ℕ → Set (Eucl m)), (∀ i, IsOpen (V i)) ∧ (∀ i, ContDiff ℝ 1 (Ψ i)) ∧ (∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (Ψ i) (V i)) ∧ (∀ i, ∃ c : ℝ, 0 < c ∧ ∀ v ∈ V i, ∀ v' ∈ V i, c * ‖v - v'‖ ≤ ‖Ψ i v - Ψ i v'‖) ∧ (∀ w ∈ Ω, h w = t → fderiv ℝ h w ≠ 0 → ∃ i, ∃ v ∈ V i, Ψ i v = Φ w) ∧ ∀ i, ∀ v ∈ V i, ∃ w ∈ Ω, h w = t ∧ Ψ i v = Φ w ∧ LinearMap.range (fderiv ℝ (Ψ i) v).toLinearMap = Submodule.map (fderiv ℝ Φ w).toLinearMap (LinearMap.ker (fderiv ℝ h w).toLinearMap) := by
  have hLG := lsc_local_graph
  have hTR := lsc_tangent_range
  intro P m Φ Ω h t hΩ hΦ hΦanti hh
  obtain ⟨c, hc, hcΦ⟩ := hΦanti
  
  let R := {w : Eucl (m + 1) // w ∈ Ω ∧ h w = t ∧ fderiv ℝ h w ≠ 0}
  rcases isEmpty_or_nonempty R with hR | hR
  · refine ⟨fun _ _ => 0, fun _ => ∅, fun _ => isOpen_empty, fun _ => contDiff_const,
      fun _ => ⟨0, lipschitzOnWith_empty _ _⟩,
      fun _ => ⟨1, one_pos, fun v hv => absurd hv (notMem_empty v)⟩, ?_,
      fun _ v hv => absurd hv (notMem_empty v)⟩
    intro w hw hhw hdw
    exact hR.elim ⟨w, hw, hhw, hdw⟩
  
  have hloc : ∀ x : R, ∃ (ψ : Eucl m → Eucl (m + 1)) (r : ℝ) (W : Set (Eucl (m + 1))),
      ContDiff ℝ 1 ψ ∧ 0 < r ∧ IsOpen W ∧ x.1 ∈ W ∧ (∀ v v' : Eucl m, ‖v - v'‖ ≤ ‖ψ v - ψ v'‖) ∧
      (∀ v ∈ ball (0 : Eucl m) r, ψ v ∈ Ω ∧ h (ψ v) = h x.1 ∧ fderiv ℝ h (ψ v) ≠ 0) ∧
      ∀ w ∈ W, h w = h x.1 → ∃ v ∈ ball (0 : Eucl m) r, ψ v = w :=
    fun x => hLG m h Ω x.1 hh hΩ x.2.1 x.2.2.2
  choose ψ r W hψ hr hWo hxW hanti hgood hcover using hloc
  
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W hWo
  have hcovT : ∀ x : R, ∃ y ∈ T, x.1 ∈ W y := by
    intro x
    have hx : x.1 ∈ ⋃ y ∈ T, W y := by
      rw [hTU]
      exact mem_iUnion.2 ⟨x, hxW x⟩
    obtain ⟨y, hyT, hxy⟩ := mem_iUnion₂.1 hx
    exact ⟨y, hyT, hxy⟩
  have hTne : T.Nonempty := by
    obtain ⟨y, hyT, -⟩ := hcovT hR.some
    exact ⟨y, hyT⟩
  obtain ⟨xs, hxs⟩ := hTc.exists_eq_range hTne
  refine ⟨fun i => Φ ∘ ψ (xs i), fun i => ball (0 : Eucl m) (r (xs i)), fun _ => isOpen_ball,
    fun i => hΦ.comp (hψ (xs i)), ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨K, hK⟩ := ((hΦ.comp (hψ (xs i))).contDiffOn
      (s := closedBall (0 : Eucl m) (r (xs i)))).exists_lipschitzOnWith one_ne_zero
      (convex_closedBall _ _) (isCompact_closedBall _ _)
    exact ⟨K, hK.mono ball_subset_closedBall⟩
  · intro i
    refine ⟨c, hc, fun v hv v' hv' => ?_⟩
    calc c * ‖v - v'‖ ≤ c * ‖ψ (xs i) v - ψ (xs i) v'‖ :=
          mul_le_mul_of_nonneg_left (hanti (xs i) v v') hc.le
      _ ≤ ‖Φ (ψ (xs i) v) - Φ (ψ (xs i) v')‖ :=
          hcΦ _ (hgood (xs i) v hv).1 _ (hgood (xs i) v' hv').1
  · intro w hw hhw hdw
    obtain ⟨y, hyT, hwy⟩ := hcovT ⟨w, hw, hhw, hdw⟩
    rw [hxs] at hyT
    obtain ⟨i, rfl⟩ := hyT
    obtain ⟨v, hv, hψv⟩ := hcover (xs i) w hwy (hhw.trans (xs i).2.2.1.symm)
    exact ⟨i, v, hv, congrArg Φ hψv⟩
  · intro i v hv
    obtain ⟨hvΩ, hvh, hvd⟩ := hgood (xs i) v hv
    refine ⟨ψ (xs i) v, hvΩ, hvh.trans (xs i).2.2.1, rfl, ?_⟩
    exact hTR P m (ψ (xs i)) Φ h (ball (0 : Eucl m) (r (xs i))) 1 v isOpen_ball hv one_pos
      ((hψ (xs i)).differentiable one_ne_zero v) (hΦ.differentiable one_ne_zero _)
      (hh.differentiable one_ne_zero _) hvd
      (fun v' _ v'' _ => (one_mul ‖v' - v''‖).symm ▸ hanti (xs i) v' v'')
      (fun v' hv' => (hgood (xs i) v' hv').2.1.trans hvh.symm)

 
private theorem slice_geometry :
    ∀ (P m : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) (m + 1))
      (f : Eucl P → ℝ) (L : ℝ≥0) (G : Eucl P → Eucl P), IsOpen U →
      IsRectifiableTriple U (m + 1) M θ ξ → LipschitzWith L f → Measurable G →
      (∀ x, ‖G x‖ ≤ L) →
      (∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∀ Q : Submodule ℝ (Eucl P),
        HasWeightedApproximateTangentSpaceAt (m + 1) M θ x Q →
          G x ∈ Q ∧ ∀ u ∈ Q, HasDerivAt (fun s : ℝ => f (x + s • u)) (inner ℝ (G x) u) 0) →
      (∀ g : Eucl P → ℝ≥0∞, Measurable g →
        AEMeasurable (fun t : ℝ => ∫⁻ x in M ∩ f ⁻¹' {t}, g x ∂(μHE[m] : Measure (Eucl P)))
            (volume : Measure ℝ) ∧
          ∫⁻ t, (∫⁻ x in M ∩ f ⁻¹' {t}, g x ∂(μHE[m] : Measure (Eucl P)))
              ∂(volume : Measure ℝ) =
            ∫⁻ x in M, ‖G x‖ₑ * g x ∂(μHE[m + 1] : Measure (Eucl P))) →
      ∀ᵐ t ∂(volume : Measure ℝ), CountablyRectifiable m {x | x ∈ M ∧ f x = t ∧ G x ≠ 0} ∧
        ∀ᵐ x ∂((μHE[m] : Measure (Eucl P)).restrict {x | x ∈ M ∧ f x = t ∧ G x ≠ 0}),
          ∀ Q : Submodule ℝ (Eucl P), HasWeightedApproximateTangentSpaceAt (m + 1) M θ x Q →
            HasWeightedApproximateTangentSpaceAt m {x | x ∈ M ∧ f x = t ∧ G x ≠ 0} θ x
              (Q ⊓ (ℝ ∙ G x)ᗮ) := by
  intro P m U M θ ξ f L G hU hT hf hG hGL hTG hCA
  
  obtain ⟨Φ, Ω, A, h, hΩ, hΦ, hΦc, hAΩ, hh, hfh, hcover, hchart⟩ :=
    chart_data P m U M θ ξ f L G hU hT hf hTG
  
  
  set p : Eucl P → Prop := fun x => (x ∈ ⋃ j, Φ j '' A j) ∧
    ∀ j, ∀ w ∈ A j, Φ j w = x →
      HasWeightedApproximateTangentSpaceAt (m + 1) M θ x
          (LinearMap.range (fderiv ℝ (Φ j) w).toLinearMap) ∧
        G x ∈ LinearMap.range (fderiv ℝ (Φ j) w).toLinearMap ∧
        ∀ u : Eucl (m + 1), inner ℝ (G x) (fderiv ℝ (Φ j) w u) = fderiv ℝ (h j) w u
  have hcov : ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), x ∈ ⋃ j, Φ j '' A j := by
    rw [ae_restrict_iff'₀ hT.nullMeasurableSet, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hcover
    simp only [Classical.not_imp, Set.mem_ofPred_eq] at hx
    exact hx
  have hp : ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), p x := by
    filter_upwards [hcov, hchart] with x hx1 hx2 using ⟨hx1, hx2⟩
  filter_upwards [ae_transfer P m M f G hCA p hp,
    measure_fields P m U M θ ξ f L G hU hT hf.continuous.measurable hG
      hGL hCA] with t hpt hmf
  obtain ⟨hnm, hint, -⟩ := hmf
  set Mt : Set (Eucl P) := {x | x ∈ M ∧ f x = t ∧ G x ≠ 0}
  have hMt : Mt ⊆ M ∩ f ⁻¹' {t} := fun x hx => ⟨hx.1, hx.2.1⟩
  have hp_Mt : ∀ᵐ x ∂((μHE[m] : Measure (Eucl P)).restrict Mt), p x :=
    ae_restrict_of_ae_restrict_of_subset hMt hpt
  have hN : (μHE[m] : Measure (Eucl P)) {x | x ∈ Mt ∧ ¬ p x} = 0 := by
    have := (ae_restrict_iff'₀ hnm).1 hp_Mt
    rw [ae_iff] at this
    refine measure_mono_null (fun x hx => ?_) this
    simp only [Classical.not_imp, Set.mem_ofPred_eq]
    exact hx
  
  choose Ψ V hV hΨ hΨL hΨc hΨcover hΨrange using fun j =>
    level_set_charts P m (Φ j) (Ω j) (h j) t (hΩ j) (hΦ j) (hΦc j)
      (hh j)
  
  
  have key : ∀ x ∈ Mt, p x → ∃ j i, ∃ v ∈ V j i, Ψ j i v = x ∧
      ∀ Q : Submodule ℝ (Eucl P), HasWeightedApproximateTangentSpaceAt (m + 1) M θ x Q →
        LinearMap.range (fderiv ℝ (Ψ j i) v).toLinearMap = Q ⊓ (ℝ ∙ G x)ᗮ := by
    intro x hx hpx
    obtain ⟨hxU, hpch⟩ := hpx
    obtain ⟨j, w, hwA, hwx⟩ := Set.mem_iUnion.1 hxU
    obtain ⟨hTan, hGmem, hinner⟩ := hpch j w hwA hwx
    
    have hht : h j w = t := by rw [← hfh j w hwA, hwx, hx.2.1]
    
    have hDh : fderiv ℝ (h j) w ≠ 0 := by
      intro h0
      obtain ⟨u₀, hu₀⟩ := hGmem
      have := hinner u₀
      rw [h0] at this
      simp only [_root_.zero_apply] at this
      have hu₀' : fderiv ℝ (Φ j) w u₀ = G x := hu₀
      rw [hu₀', real_inner_self_eq_norm_sq] at this
      exact hx.2.2 (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this))
    
    obtain ⟨i, v, hv, hΨv⟩ := hΨcover j w (hAΩ j hwA) hht hDh
    
    obtain ⟨w', hw', -, hΨw', hrange⟩ := hΨrange j i v hv
    have hww' : w' = w := by
      obtain ⟨c, hc, hcl⟩ := hΦc j
      have h0 := hcl w' hw' w (hAΩ j hwA)
      rw [← hΨw', hΨv, sub_self, norm_zero] at h0
      have : ‖w' - w‖ = 0 := le_antisymm
        (by nlinarith [norm_nonneg (w' - w)]) (norm_nonneg _)
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    subst hww'
    refine ⟨j, i, v, hv, hΨv.trans hwx, fun Q hQ => ?_⟩
    
    have hQT : Q = LinearMap.range (fderiv ℝ (Φ j) w').toLinearMap :=
      hQ.unique (ne_of_gt (hT.pos x hx.1)) hTan
    
    rw [hrange, hQT]
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf, LinearMap.mem_range,
      Submodule.mem_orthogonal_singleton_iff_inner_right, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, rfl⟩, by rw [hinner u, hu]⟩
    · rintro ⟨⟨u, rfl⟩, hy⟩
      exact ⟨u, by rw [← hinner u, hy], rfl⟩
  refine ⟨?_, ?_⟩
  · have hext : ∀ j i, ∃ F : Eucl m → Eucl P, (∃ K : ℝ≥0, LipschitzWith K F) ∧
        Set.EqOn (Ψ j i) F (V j i) := by
      intro j i
      obtain ⟨K, hK⟩ := hΨL j i
      obtain ⟨F, hF, hEq⟩ := hK.extend_finite_dimension
      exact ⟨F, ⟨_, hF⟩, hEq⟩
    choose F hFL hFeq using hext
    refine ⟨{x | x ∈ Mt ∧ ¬ p x}, hN, fun k => F (Nat.unpair k).1 (Nat.unpair k).2,
      fun k => hFL _ _, fun x hx => ?_⟩
    by_cases hpx : p x
    · obtain ⟨j, i, v, hv, hΨv, -⟩ := key x hx hpx
      refine Or.inr (Set.mem_iUnion.2 ⟨Nat.pair j i, ?_⟩)
      simp only [Nat.unpair_pair]
      exact ⟨v, (hFeq j i hv).symm.trans hΨv⟩
    · exact Or.inl ⟨hx, hpx⟩
  · have htan : ∀ j i, ∀ᵐ y ∂((μHE[m] : Measure (Eucl P)).restrict Mt),
        ∀ v ∈ V j i, Ψ j i v = y →
          HasWeightedApproximateTangentSpaceAt m Mt θ y
            (LinearMap.range (fderiv ℝ (Ψ j i) v).toLinearMap) := by
      intro j i
      have hW := DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.weighted_tangent_on_c1_chart P m U Mt θ (Ψ j i) (V j i)
        hU (fun y hy => hT.subset hy.1) hnm (fun y hy => hT.pos y hy.1) hint (hV j i) (hΨ j i)
        (hΨc j i)
      have hinj : Set.InjOn (Ψ j i) (V j i) := by
        intro a ha b hb hab
        obtain ⟨c, hc, hcl⟩ := hΨc j i
        have h0 := hcl a ha b hb
        rw [hab, sub_self, norm_zero] at h0
        have : ‖a - b‖ = 0 := le_antisymm
          (by nlinarith [norm_nonneg (a - b)]) (norm_nonneg _)
        exact sub_eq_zero.1 (norm_eq_zero.1 this)
      
      have hS : MeasurableSet (Ψ j i '' V j i) :=
        (hV j i).measurableSet.image_of_continuousOn_injOn (hΨ j i).continuous.continuousOn hinj
      rw [Set.inter_comm, ← Measure.restrict_restrict hS, ae_restrict_iff' hS] at hW
      filter_upwards [hW] with y hy v hv hvy
      exact hy ⟨v, hv, hvy⟩ v hv hvy
    
    have hall : ∀ᵐ y ∂((μHE[m] : Measure (Eucl P)).restrict Mt), ∀ j i,
        ∀ v ∈ V j i, Ψ j i v = y →
          HasWeightedApproximateTangentSpaceAt m Mt θ y
            (LinearMap.range (fderiv ℝ (Ψ j i) v).toLinearMap) :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr (htan j)
    filter_upwards [ae_restrict_mem₀ hnm, hp_Mt, hall] with x hxMt hpx hx Q hQ
    obtain ⟨j, i, v, hv, hΨv, hrange⟩ := key x hxMt hpx
    rw [← hrange Q hQ]
    exact hx j i v hv hΨv

 
private theorem coarea_chart_critical :
    ∀ (P m : ℕ) (Φ : Eucl (m + 1) → Eucl P) (Ω : Set (Eucl (m + 1))) (h : Eucl (m + 1) → ℝ)
      (f : Eucl P → ℝ) (W : Set (Eucl P)), IsOpen Ω → ContDiff ℝ 1 Φ →
      (∃ K : ℝ≥0, LipschitzOnWith K Φ Ω) →
      (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) →
      ContDiff ℝ 1 h → MeasurableSet W → W ⊆ Φ '' Ω →
      (∀ w ∈ Ω, Φ w ∈ W → f (Φ w) = h w ∧ fderiv ℝ h w = 0) →
      ∀ᵐ t ∂(volume : Measure ℝ), (μHE[m] : Measure (Eucl P)) (W ∩ f ⁻¹' {t}) = 0 := by
  rintro P m Φ Ω h f W hΩ hΦ ⟨K, hK⟩ ⟨c, hc0, hc⟩ hh hW hWΦ hfh
  lift c to ℝ≥0 using hc0.le
  obtain ⟨C, hC⟩ := eilenberg m
  
  have hR : ∀ R : ℕ, ∀ᵐ t ∂(volume : Measure ℝ),
      (μHE[m] : Measure (Eucl P)) (Φ '' (Ω ∩ Φ ⁻¹' W ∩ ball 0 R) ∩ f ⁻¹' {t}) = 0 := by
    intro R
    refine null_of_small_majorants (Eucl P) μHE[m] f
      (Φ '' (Ω ∩ Φ ⁻¹' W ∩ ball 0 R))
      (((C * c⁻¹ * K ^ (m + 1) : ℝ≥0) : ℝ≥0∞) * volume (ball (0 : Eucl (m + 1)) R))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne) fun ε hε => ?_
    
    obtain ⟨D, hDm, hDdisj, hDU, hDlip⟩ :=
      exists_small_lipschitz_partition (m + 1) h (Ω ∩ Φ ⁻¹' W ∩ ball 0 R) ε hh
        ((hΩ.measurableSet.inter (hW.preimage hΦ.continuous.measurable)).inter measurableSet_ball)
        (fun w hw => (hfh w hw.1.1 hw.1.2).2) hε
    have hDE : ∀ k, D k ⊆ Ω ∩ Φ ⁻¹' W ∩ ball 0 R := fun k => hDU ▸ subset_iUnion D k
    
    have hflip : ∀ k, LipschitzOnWith (ε * c⁻¹) f (Φ '' D k) := by
      intro k
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
      obtain ⟨⟨hwΩ, hwW⟩, -⟩ := hDE k hw
      obtain ⟨⟨hw'Ω, hw'W⟩, -⟩ := hDE k hw'
      rw [(hfh w hwΩ hwW).1, (hfh w' hw'Ω hw'W).1]
      have hcw : (c : ℝ) * dist w w' ≤ dist (Φ w) (Φ w') := by
        simpa only [dist_eq_norm] using hc w hwΩ w' hw'Ω
      calc dist (h w) (h w') ≤ ε * dist w w' := (hDlip k).dist_le_mul w hw w' hw'
        _ ≤ ε * ((c : ℝ)⁻¹ * dist (Φ w) (Φ w')) := by
          gcongr
          rw [inv_mul_eq_div, le_div_iff₀ hc0, mul_comm]
          exact hcw
        _ = ((ε * c⁻¹ : ℝ≥0) : ℝ) * dist (Φ w) (Φ w') := by push_cast; ring
    
    choose φ hφm hφle hφint using fun k => hC P f (ε * c⁻¹) (Φ '' D k) (hflip k)
    refine ⟨fun k => Φ '' D k, φ, ?_, hφm, hφle, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [← hDU] at hw
      obtain ⟨k, hk⟩ := mem_iUnion.1 hw
      exact mem_iUnion.2 ⟨k, mem_image_of_mem Φ hk⟩
    · calc ∑' k, ∫⁻ t, φ k t
          ≤ ∑' k, (C : ℝ≥0∞) * ((ε * c⁻¹ : ℝ≥0) : ℝ≥0∞) *
              ((K : ℝ≥0∞) ^ (m + 1) * volume (D k)) := by
            refine ENNReal.tsum_le_tsum fun k => (hφint k).trans ?_
            rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
            gcongr
            exact LipschitzOnWith.euclideanHausdorffMeasure_image_le
              (m + 1) (hK.mono fun w hw => (hDE k hw).1.1)
        _ = (C : ℝ≥0∞) * ((ε * c⁻¹ : ℝ≥0) : ℝ≥0∞) * (K : ℝ≥0∞) ^ (m + 1) *
              volume (Ω ∩ Φ ⁻¹' W ∩ ball 0 R) := by
            simp_rw [← mul_assoc]
            rw [ENNReal.tsum_mul_left, ← measure_iUnion hDdisj hDm, hDU]
        _ ≤ (C : ℝ≥0∞) * ((ε * c⁻¹ : ℝ≥0) : ℝ≥0∞) * (K : ℝ≥0∞) ^ (m + 1) *
              volume (ball (0 : Eucl (m + 1)) R) := by
            gcongr
            exact inter_subset_right
        _ = (ε : ℝ≥0∞) *
              (((C * c⁻¹ * K ^ (m + 1) : ℝ≥0) : ℝ≥0∞) * volume (ball (0 : Eucl (m + 1)) R)) := by
            push_cast
            ring
  
  filter_upwards [ae_all_iff.2 hR] with t ht
  refine measure_mono_null ?_ (measure_iUnion_null ht)
  rintro _ ⟨hxW, hxt⟩
  obtain ⟨w, hwΩ, rfl⟩ := hWΦ hxW
  obtain ⟨R, hwR⟩ := exists_nat_gt ‖w‖
  exact mem_iUnion.2 ⟨R, ⟨w, ⟨⟨hwΩ, hxW⟩, mem_ball_zero_iff.2 hwR⟩, rfl⟩, hxt⟩

 
private theorem coarea_chart_regular : ∀ (P m : ℕ) (Φ : Eucl (m + 1) → Eucl P) (Ω : Set (Eucl (m + 1))) (h : Eucl (m + 1) → ℝ) (f : Eucl P → ℝ) (G : Eucl P → Eucl P) (W : Set (Eucl P)), IsOpen Ω → ContDiff ℝ 1 Φ → (∃ K : ℝ≥0, LipschitzOnWith K Φ Ω) → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → ContDiff ℝ 1 h → Measurable f → Measurable G → MeasurableSet W → W ⊆ Φ '' Ω → (∀ w ∈ Ω, Φ w ∈ W → f (Φ w) = h w ∧ G (Φ w) ≠ 0 ∧ G (Φ w) ∈ LinearMap.range (fderiv ℝ Φ w).toLinearMap ∧ ∀ u, inner ℝ (G (Φ w)) (fderiv ℝ Φ w u) = fderiv ℝ h w u) → ∀ g : Eucl P → ℝ≥0∞, Measurable g → AEMeasurable (fun t : ℝ => ∫⁻ x in W ∩ f ⁻¹' {t}, g x ∂(μHE[m] : Measure (Eucl P))) (volume : Measure ℝ) ∧ ∫⁻ t, (∫⁻ x in W ∩ f ⁻¹' {t}, g x ∂(μHE[m] : Measure (Eucl P))) ∂(volume : Measure ℝ) = ∫⁻ x in W, ‖G x‖ₑ * g x ∂(μHE[m + 1] : Measure (Eucl P)) := by
  intro P m Φ Ω h f G W hΩ hΦ hK hc hh hf hG hW hWΩ hpt g hg
  
  have hinj : InjOn Φ Ω := by
    obtain ⟨c, hc0, hcΦ⟩ := hc
    intro w hw w' hw' heq
    have h1 := hcΦ w hw w' hw'
    rw [heq, sub_self, norm_zero] at h1
    have h2 : ‖w - w'‖ ≤ 0 := by
      by_contra h3
      exact absurd h1 (not_le.mpr (mul_pos hc0 (lt_of_not_ge h3)))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  
  
  
  refine local_to_global P (m + 1) Φ Ω W f (fun x => ‖G x‖ₑ) g
    (μHE[m + 1] : Measure (Eucl P)) (μHE[m] : Measure (Eucl P)) hΩ hΦ.continuous hinj hf hW hWΩ
    fun w₀ hw₀ hw₀W => ?_
  
  
  obtain ⟨-, hG0, hrange, hinner⟩ := hpt w₀ hw₀ hw₀W
  obtain ⟨u₀, hu₀⟩ := LinearMap.mem_range.mp hrange
  rw [ContinuousLinearMap.coe_coe] at hu₀
  have hDh : fderiv ℝ h w₀ ≠ 0 := by
    intro h0
    have h1 := hinner u₀
    rw [hu₀, h0] at h1
    exact hG0 (inner_self_eq_zero.mp h1)
  
  
  obtain ⟨B, χ, hB, hχ, hχB, hw₀B, hχΩ, hΛ, hhχ, hslice⟩ :=
    straightening m h Ω w₀ hΩ hw₀ hh hDh
  
  
  refine ⟨χ '' B, hχB, hw₀B, fun S hS hSsub => ?_⟩
  refine box_coarea P m Φ Ω h f G B χ S hΩ hΦ hK hc hh hG hB hχ hχΩ
    hΛ hhχ hslice hS (fun w hw => (hSsub hw).1) (fun w hw => ?_) g hg
  obtain ⟨hfw, -, hGw, hinw⟩ := hpt w (hSsub hw).2.1 (hSsub hw).2.2
  exact ⟨hfw, hGw, hinw⟩

 
theorem coarea :
    ∀ (P m : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) (m + 1))
      (f : Eucl P → ℝ) (L : ℝ≥0) (G : Eucl P → Eucl P), IsOpen U →
      IsRectifiableTriple U (m + 1) M θ ξ → LipschitzWith L f → Measurable G →
      (∀ x, ‖G x‖ ≤ L) →
      (∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∀ Q : Submodule ℝ (Eucl P),
        HasWeightedApproximateTangentSpaceAt (m + 1) M θ x Q →
          G x ∈ Q ∧ ∀ u ∈ Q, HasDerivAt (fun s : ℝ => f (x + s • u)) (inner ℝ (G x) u) 0) →
      ∀ g : Eucl P → ℝ≥0∞, Measurable g →
        AEMeasurable (fun t : ℝ => ∫⁻ x in M ∩ f ⁻¹' {t}, g x ∂(μHE[m] : Measure (Eucl P)))
            (volume : Measure ℝ) ∧
          ∫⁻ t, (∫⁻ x in M ∩ f ⁻¹' {t}, g x ∂(μHE[m] : Measure (Eucl P)))
              ∂(volume : Measure ℝ) =
            ∫⁻ x in M, ‖G x‖ₑ * g x ∂(μHE[m + 1] : Measure (Eucl P)) := by
  intro P m U M θ ξ f L G hU hT hf hG _hGL hTG g hg
  have hfm : Measurable f := hf.continuous.measurable
  have hG0 : MeasurableSet {x : Eucl P | G x = 0} := hG (measurableSet_singleton 0)
  
  
  obtain ⟨Φ, Ω, h, W, hΩ, hΦ, hΦL, hΦc, hh, hWm, hWM, hWΦ, hWd, hZ, hW⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.coarea_pieces P m U M θ ξ f L G hU hT hf hTG
  
  refine coarea_glue (Eucl P) (μHE[m + 1] : Measure (Eucl P))
    (μHE[m] : Measure (Eucl P)) f (fun x => ‖G x‖ₑ) g M (fun i => W i ∩ {x | G x ≠ 0}) hfm
    (fun i => (hWm i).inter hG0.compl) (fun i => inter_subset_left.trans (hWM i))
    (fun i j hij => Disjoint.mono inter_subset_left inter_subset_left (hWd hij)) ?_ ?_ ?_
  · have hmeas : MeasurableSet {x : Eucl P | ¬ (‖G x‖ₑ * g x = 0)} :=
      ((hG.enorm.mul hg) (measurableSet_singleton 0)).compl
    rw [ae_iff, Measure.restrict_apply hmeas]
    refine measure_mono_null ?_ hZ
    rintro x ⟨hx0, hxM, hxW'⟩
    refine ⟨hxM, fun hxW => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxW
    exact hxW' (mem_iUnion.mpr ⟨i, hi, fun hGx => hx0 (by rw [hGx, enorm_zero, zero_mul])⟩)
  · obtain ⟨C, hC⟩ := eilenberg m
    obtain ⟨φ, hφm, hφ, hφi⟩ := hC P f L (M \ ⋃ i, W i) hf.lipschitzOnWith
    have hφ0 : φ =ᵐ[volume] 0 := by
      rw [← lintegral_eq_zero_iff hφm]
      exact nonpos_iff_eq_zero.mp (hφi.trans_eq (by rw [hZ, mul_zero]))
    
    have hcrit : ∀ᵐ t ∂(volume : Measure ℝ), ∀ i,
        (μHE[m] : Measure (Eucl P)) ((W i ∩ {x | G x = 0}) ∩ f ⁻¹' {t}) = 0 :=
      ae_all_iff.mpr fun i =>
        coarea_chart_critical P m (Φ i) (Ω i) (h i) f
          (W i ∩ {x | G x = 0}) (hΩ i) (hΦ i) (hΦL i) (hΦc i) (hh i) ((hWm i).inter hG0)
          (inter_subset_left.trans (hWΦ i)) fun w hw hwW =>
            ⟨(hW i w hw hwW.1).1, ContinuousLinearMap.ext fun u => by
              rw [_root_.zero_apply, ← (hW i w hw hwW.1).2.2 u,
                show G (Φ i w) = 0 from hwW.2, inner_zero_left]⟩
    filter_upwards [hφ0, hcrit] with t ht hct
    have hZt : (μHE[m] : Measure (Eucl P)) ((M \ ⋃ i, W i) ∩ f ⁻¹' {t}) = 0 :=
      nonpos_iff_eq_zero.mp ((hφ t).trans_eq ht)
    refine measure_mono_null ?_ (measure_union_null hZt (measure_iUnion_null hct))
    rintro x ⟨⟨hxM, hxW⟩, hxt⟩
    by_cases hx : x ∈ ⋃ i, W i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      refine Or.inr (mem_iUnion.mpr ⟨i, ⟨hi, ?_⟩, hxt⟩)
      by_contra hGx
      exact hxW (mem_iUnion.mpr ⟨i, hi, hGx⟩)
    · exact Or.inl ⟨⟨hxM, hx⟩, hxt⟩
  · exact fun i => coarea_chart_regular P m (Φ i) (Ω i) (h i) f G
      (W i ∩ {x | G x ≠ 0}) (hΩ i) (hΦ i) (hΦL i) (hΦc i) (hh i) hfm hG
      ((hWm i).inter hG0.compl) (inter_subset_left.trans (hWΦ i))
      (fun w hw hwW => ⟨(hW i w hw hwW.1).1, hwW.2, (hW i w hw hwW.1).2⟩) g hg

 
private theorem interior_product :
    ∀ (P m : ℕ) (τ : Fin (m + 1) → Eucl P) (g : Eucl P) (w : NVector (Eucl P) (m + 1)), Orthonormal ℝ τ → g ∈ Submodule.span ℝ (range τ) → g ≠ 0 → (w = simpleNVector τ ∨ w = -simpleNVector τ) → ∃ τ' : Fin m → Eucl P, Orthonormal ℝ τ' ∧ Submodule.span ℝ (range τ') = Submodule.span ℝ (range τ) ⊓ (ℝ ∙ g)ᗮ ∧ (w.comp ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).comp (ContinuousLinearMap.smulRightL ℝ (Eucl P) (Covector (Eucl P) m) (innerSL ℝ (‖g‖⁻¹ • g)))) = simpleNVector τ' ∨ w.comp ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).comp (ContinuousLinearMap.smulRightL ℝ (Eucl P) (Covector (Eucl P) m) (innerSL ℝ (‖g‖⁻¹ • g)))) = -simpleNVector τ') := by
  intro P m τ g w hτ hg hg0 hw
  set T : Submodule ℝ (Eucl P) := Submodule.span ℝ (range τ) with hTdef
  set S : Submodule ℝ (Eucl P) := T ⊓ (ℝ ∙ g)ᗮ with hSdef
  set ν : Eucl P := ‖g‖⁻¹ • g with hνdef
  
  have hT : Module.finrank ℝ T = m + 1 := by
    rw [hTdef, finrank_span_eq_card hτ.linearIndependent, Fintype.card_fin]
  have hgT : (ℝ ∙ g) ≤ T := (Submodule.span_singleton_le_iff_mem g T).2 hg
  have hS : Module.finrank ℝ S = m := by
    rw [hSdef, inf_comm]
    exact Submodule.finrank_add_inf_finrank_orthogonal' hgT
      (by rw [finrank_span_singleton hg0, hT, add_comm])
  
  let b : OrthonormalBasis (Fin m) ℝ S := (stdOrthonormalBasis ℝ S).reindex (finCongr hS)
  let τ' : Fin m → Eucl P := fun i => (b i : Eucl P)
  have hτ' : Orthonormal ℝ τ' := b.orthonormal.comp_linearIsometry S.subtypeₗᵢ
  have hτ'S : ∀ k, τ' k ∈ S := fun k => (b k).2
  have hspan' : Submodule.span ℝ (range τ') = S := by
    have hr : range τ' = S.subtype '' range b := by
      rw [← range_comp]
      rfl
    have htop : Submodule.span ℝ (range b) = ⊤ := by
      simpa using b.toBasis.span_eq
    rw [hr, Submodule.span_image, htop, Submodule.map_subtype_top]
  
  have hνT : ν ∈ T := T.smul_mem _ hg
  have hν1 : ‖ν‖ = 1 := by
    simpa [hνdef] using norm_smul_inv_norm (𝕜 := ℝ) hg0
  have hτ'ν : ∀ k, inner ℝ (τ' k) ν = 0 := by
    intro k
    have hk : inner ℝ g (τ' k) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hτ'S k).2
    rw [hνdef, inner_smul_right, real_inner_comm, hk, mul_zero]
  have hντ' : ∀ k, inner ℝ ν (τ' k) = 0 := fun k => by
    rw [real_inner_comm]
    exact hτ'ν k
  set σ : Fin (m + 1) → Eucl P := Fin.snoc (α := fun _ => Eucl P) τ' ν with hσdef
  have hσ : Orthonormal ℝ σ := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun c => ?_) j
    · simp [σ, hν1]
    · simp [σ, hντ', (Fin.castSucc_ne_last c).symm]
    · simp [σ, hτ'ν, Fin.castSucc_ne_last a]
    · simp only [σ, Fin.snoc_castSucc, Fin.castSucc_inj]
      exact orthonormal_iff_ite.1 hτ' a c
  have hσT : Submodule.span ℝ (range σ) = T := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ (fun a => ?_) i
      · simpa [σ] using hνT
      · simpa [σ] using (hτ'S a).1
    · rw [finrank_span_eq_card hσ.linearIndependent, Fintype.card_fin, hT]
  
  have hwσ : w = simpleNVector σ ∨ w = -simpleNVector σ := by
    rcases DifferentialGeometry.Analysis.GeometricMeasure.Currents.simpleNVector_orthonormal_basis_eq_abs P (m + 1) τ σ hτ hσ hσT.symm with hs | hs <;>
      rcases hw with rfl | rfl
    · exact Or.inl hs.symm
    · exact Or.inr (by rw [hs])
    · exact Or.inr (by rw [hs]; exact (neg_neg (simpleNVector τ)).symm)
    · exact Or.inl (by rw [hs])
  
  have hc : (simpleNVector σ).comp
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).comp
        (ContinuousLinearMap.smulRightL ℝ (Eucl P) (Covector (Eucl P) m) (innerSL ℝ ν))) =
      ((-1 : ℝ) ^ m) • simpleNVector τ' := by
    ext α
    simp only [ContinuousLinearMap.comp_apply, simpleNVector_apply, smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rw [Fin.sum_univ_castSucc]
    simp [σ, Fin.removeNth_last, Fin.init_snoc, hντ', hν1]
  
  refine ⟨τ', hτ', hspan', ?_⟩
  rcases neg_one_pow_eq_or ℝ m with hm | hm <;> rcases hwσ with rfl | rfl
  · left
    rw [hc, hm, one_smul]
  · right
    rw [ContinuousLinearMap.neg_comp, hc, hm, one_smul]
  · right
    rw [hc, hm, neg_one_smul ℝ (simpleNVector τ')]
  · left
    rw [ContinuousLinearMap.neg_comp, hc, hm, neg_one_smul ℝ (simpleNVector τ')]
    exact neg_neg (simpleNVector τ')

 
theorem slice_triple :
    ∀ (P m : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) (m + 1))
      (f : Eucl P → ℝ) (L : ℝ≥0) (G : Eucl P → Eucl P), IsOpen U →
      IsRectifiableTriple U (m + 1) M θ ξ → LipschitzWith L f → Measurable G →
      (∀ x, ‖G x‖ ≤ L) →
      (∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∀ Q : Submodule ℝ (Eucl P),
        HasWeightedApproximateTangentSpaceAt (m + 1) M θ x Q →
          G x ∈ Q ∧ ∀ u ∈ Q, HasDerivAt (fun s : ℝ => f (x + s • u)) (inner ℝ (G x) u) 0) →
      ∀ᵐ t ∂(volume : Measure ℝ), IsRectifiableTriple U m {x | x ∈ M ∧ f x = t ∧ G x ≠ 0} θ
        (fun x => (ξ x).comp ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).comp
          (ContinuousLinearMap.smulRightL ℝ (Eucl P) (Covector (Eucl P) m)
            (innerSL ℝ (‖G x‖⁻¹ • G x))))) := by
  intro P m U M θ ξ f L G hU hT hf hG hGL hTG
  
  have hCA := coarea P m U M θ ξ f L G hU hT hf hG hGL hTG
  
  
  have hMF := measure_fields P m U M θ ξ f L G hU hT
    hf.continuous.measurable hG hGL hCA
  
  
  have hSG := slice_geometry P m U M θ ξ f L G hU hT hf hG hGL hTG hCA
  
  
  have hNT := ae_transfer P m M f G hCA _ (hT.orients.and hTG)
  filter_upwards [hMF, hSG, hNT] with t ⟨hnm, hint, hasm⟩ ⟨hcr, htan⟩ hp
  have hsub : {x | x ∈ M ∧ f x = t ∧ G x ≠ 0} ⊆ M ∩ f ⁻¹' {t} := fun x hx => ⟨hx.1, hx.2.1⟩
  refine ⟨fun x hx => hT.subset hx.1, hnm, hcr, fun x hx => hT.pos x hx.1, hint, hasm, ?_⟩
  
  
  
  filter_upwards [ae_restrict_mem₀ hnm, htan, ae_restrict_of_ae_restrict_of_subset hsub hp]
    with x hx hxtan ⟨⟨τ, hτ, hτT, hξ⟩, hxTG⟩
  obtain ⟨τ', hτ', hspan, hξ'⟩ :=
    interior_product P m τ (G x) (ξ x) hτ (hxTG _ hτT).1 hx.2.2 hξ
  refine ⟨τ', hτ', ?_, hξ'⟩
  rw [hspan]
  exact hxtan _ hτT

end DifferentialGeometry.Analysis.GeometricMeasure.Slicing
