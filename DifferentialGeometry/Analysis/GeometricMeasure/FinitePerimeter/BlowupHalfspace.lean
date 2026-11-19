/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FinitePerimeter.LowerVolumeBound
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Function.Egorov
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

open Filter MeasureTheory Module Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.FinitePerimeter

open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
open DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation

private theorem blowUp_image_volume : ∀ (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (A : Set (EuclideanSpace ℝ (Fin N))), (NullMeasurableSet A volume → NullMeasurableSet (blowUp x r '' A) volume) ∧ (0 < r → volume (blowUp x r '' A) = ENNReal.ofReal ((r ^ N)⁻¹) * volume A ∧ ∀ R : ℝ, blowUp x r '' A ∩ Metric.ball 0 R = blowUp x r '' (A ∩ Metric.ball x (r * R)) ∧ Metric.ball 0 R \ blowUp x r '' A = blowUp x r '' (Metric.ball x (r * R) \ A)) := by
  intro N x r A
  have himage : blowUp x r '' A = (fun z ↦ r⁻¹ • z) '' ((fun z ↦ z + x) ⁻¹' A) := by
    have htrans : (fun y ↦ y - x) '' A = (fun z ↦ z + x) ⁻¹' A := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hz
        exact ⟨z + x, hz, by simp⟩
    rw [← htrans, Set.image_image]
    rfl
  refine ⟨fun hA ↦ ?_, fun hr ↦ ⟨?_, fun R ↦ ?_⟩⟩
  · rw [himage, Set.image_smul]
    exact Measure.NullMeasurableSet.const_smul
      (hA.preimage (measurePreserving_add_right volume x).quasiMeasurePreserving) _
  · rw [himage, Set.image_smul, Measure.addHaar_smul, measure_preimage_add_right,
      finrank_euclideanSpace_fin, inv_pow, abs_of_pos (by positivity)]
  · have hinj : Function.Injective (blowUp x r) := by
      intro y₁ y₂ h
      simp only [blowUp] at h
      exact sub_left_injective (smul_right_injective (EuclideanSpace ℝ (Fin N)) (inv_ne_zero hr.ne') h)
    have hball : blowUp x r '' Metric.ball x (r * R) = Metric.ball 0 R := by
      ext z
      simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm, sub_zero, blowUp]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr]
        exact hy
      · intro hz
        refine ⟨x + r • z, ?_, ?_⟩
        · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
          exact mul_lt_mul_of_pos_left hz hr
        · rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [← hball, Set.image_inter hinj, Set.image_sdiff hinj]
    exact ⟨rfl, rfl⟩
private theorem l1loc_limit_transfer : ∀ (N : ℕ) (F : ℕ → Set (EuclideanSpace ℝ (Fin N))) (G : Set (EuclideanSpace ℝ (Fin N))), (∀ k, NullMeasurableSet (F k) volume) → NullMeasurableSet G volume → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → Tendsto (fun k ↦ volume (K ∩ symmDiff (F k) G)) atTop (𝓝 0)) → (∀ f : EuclideanSpace ℝ (Fin N) → ℝ, Continuous f → HasCompactSupport f → Tendsto (fun k ↦ ∫ y in F k, f y) atTop (𝓝 (∫ y in G, f y))) ∧ ∀ B : Set (EuclideanSpace ℝ (Fin N)), Bornology.IsBounded B → Tendsto (fun k ↦ volume (F k ∩ B)) atTop (𝓝 (volume (G ∩ B))) ∧ Tendsto (fun k ↦ volume (B \ F k)) atTop (𝓝 (volume (B \ G))) := by
  intro N F G hF hG hK
  have squeeze : ∀ {u d : ℕ → ℝ≥0∞} {a : ℝ≥0∞}, a ≠ ∞ → Tendsto d atTop (𝓝 0) →
      (∀ k, u k ≤ a + d k) → (∀ k, a ≤ u k + d k) → Tendsto u atTop (𝓝 a) := by
    intro u d a ha hd h1 h2
    have hup : Tendsto (fun k ↦ a + d k) atTop (𝓝 a) := by
      have := (tendsto_const_nhds (x := a)).add hd
      rwa [add_zero] at this
    have hlow : Tendsto (fun k ↦ a - d k) atTop (𝓝 a) := by
      have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := a)) hd (Or.inl ha)
      rwa [tsub_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup
      (fun k ↦ tsub_le_iff_right.mpr (h2 k)) h1
  refine ⟨fun f hf hfc ↦ ?_, fun B hB ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfc
    have hfi : Integrable f volume := hf.integrable_of_hasCompactSupport hfc
    have hbound : ∀ k, ‖(∫ y in F k, f y) - ∫ y in G, f y‖ ≤
        (volume (tsupport f ∩ symmDiff (F k) G)).toReal * M := by
      intro k
      have hS : NullMeasurableSet (tsupport f ∩ symmDiff (F k) G) volume :=
        (isClosed_tsupport f).measurableSet.nullMeasurableSet.inter ((hF k).symmDiff hG)
      have hSfin : volume (tsupport f ∩ symmDiff (F k) G) ≠ ∞ :=
        ((measure_mono inter_subset_left).trans_lt hfc.isCompact.measure_lt_top).ne
      have hgi : Integrable ((tsupport f ∩ symmDiff (F k) G).indicator fun _ ↦ M) volume :=
        (integrableOn_const hSfin).integrable_indicator₀ hS
      have hpt : ∀ x, ‖(F k).indicator f x - G.indicator f x‖ ≤
          (tsupport f ∩ symmDiff (F k) G).indicator (fun _ ↦ M) x := by
        intro x
        by_cases hxK : x ∈ tsupport f
        · have hMx : |f x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
          by_cases hxF : x ∈ F k <;> by_cases hxG : x ∈ G <;>
            simp [Set.mem_symmDiff, hxF, hxG, hxK, hMx]
        · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hxK
          have h1 : (F k).indicator f x = 0 := Set.indicator_apply_eq_zero.mpr fun _ ↦ hfx
          have h2 : G.indicator f x = 0 := Set.indicator_apply_eq_zero.mpr fun _ ↦ hfx
          have h3 : (tsupport f ∩ symmDiff (F k) G).indicator (fun _ ↦ M) x = 0 :=
            Set.indicator_of_notMem (fun h ↦ hxK h.1) _
          simp [h1, h2, h3]
      rw [← integral_indicator₀ (hF k), ← integral_indicator₀ hG,
        ← integral_sub (hfi.indicator₀ (hF k)) (hfi.indicator₀ hG)]
      calc ‖∫ y, ((F k).indicator f y - G.indicator f y)‖
          ≤ ∫ y, (tsupport f ∩ symmDiff (F k) G).indicator (fun _ ↦ M) y :=
            norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)
        _ = (volume (tsupport f ∩ symmDiff (F k) G)).toReal * M := by
            rw [integral_indicator₀ hS, setIntegral_const, smul_eq_mul, measureReal_def]
    have hd : Tendsto (fun k ↦ (volume (tsupport f ∩ symmDiff (F k) G)).toReal * M) atTop
        (𝓝 0) := by
      have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hK (tsupport f) hfc.isCompact)
      rw [ENNReal.toReal_zero] at h0
      have := h0.mul_const M
      rwa [zero_mul] at this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k ↦ norm_nonneg _) hbound hd
  · have hKc : IsCompact (closure B) := hB.isCompact_closure
    have hd := hK (closure B) hKc
    have hfin : ∀ S ⊆ closure B, volume S ≠ ∞ := fun S hS ↦
      ((measure_mono hS).trans_lt hKc.measure_lt_top).ne
    refine ⟨squeeze (hfin _ (inter_subset_right.trans subset_closure)) hd (fun k ↦ ?_)
      (fun k ↦ ?_), squeeze (hfin _ (Set.sdiff_subset.trans subset_closure)) hd (fun k ↦ ?_)
      (fun k ↦ ?_)⟩
    · have hsub : F k ∩ B ⊆ (G ∩ B) ∪ (closure B ∩ symmDiff (F k) G) := by
        intro x hx
        by_cases hxG : x ∈ G
        · exact Or.inl ⟨hxG, hx.2⟩
        · exact Or.inr ⟨subset_closure hx.2, Set.mem_symmDiff.mpr (Or.inl ⟨hx.1, hxG⟩)⟩
      exact (measure_mono hsub).trans (measure_union_le _ _)
    · have hsub : G ∩ B ⊆ (F k ∩ B) ∪ (closure B ∩ symmDiff (F k) G) := by
        intro x hx
        by_cases hxF : x ∈ F k
        · exact Or.inl ⟨hxF, hx.2⟩
        · exact Or.inr ⟨subset_closure hx.2, Set.mem_symmDiff.mpr (Or.inr ⟨hx.1, hxF⟩)⟩
      exact (measure_mono hsub).trans (measure_union_le _ _)
    · have hsub : B \ F k ⊆ (B \ G) ∪ (closure B ∩ symmDiff (F k) G) := by
        intro x hx
        by_cases hxG : x ∈ G
        · exact Or.inr ⟨subset_closure hx.1, Set.mem_symmDiff.mpr (Or.inr ⟨hxG, hx.2⟩)⟩
        · exact Or.inl ⟨hx.1, hxG⟩
      exact (measure_mono hsub).trans (measure_union_le _ _)
    · have hsub : B \ G ⊆ (B \ F k) ∪ (closure B ∩ symmDiff (F k) G) := by
        intro x hx
        by_cases hxF : x ∈ F k
        · exact Or.inr ⟨subset_closure hx.1, Set.mem_symmDiff.mpr (Or.inl ⟨hxF, hx.2⟩)⟩
        · exact Or.inl ⟨hx.1, hxF⟩
      exact (measure_mono hsub).trans (measure_union_le _ _)
private theorem blowUp_divergence_bound : ∀ (N n : ℕ) (E : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (ρ₁ C : ℝ), (∀ᵐ y ∂μ, ‖ν y‖ = 1) → (∀ ρ ∈ Ioo 0 ρ₁, μ (Metric.ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ n)) → (∀ r R : ℝ, 0 < r → 0 < R → r * R < ρ₁ → ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ Metric.ball 0 R → ∫ z in blowUp x r '' E, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g z = -((r ^ n)⁻¹ * ∫ y, inner ℝ (g (blowUp x r y)) (ν y) ∂μ)) → ∀ r R : ℝ, 0 < r → 0 < R → r * R < ρ₁ → ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ Metric.ball 0 R → (∀ y, ‖g y‖ ≤ 1) → ∫ z in blowUp x r '' E, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g z ≤ max C 0 * R ^ n := by
  intro N n E μ ν x ρ₁ C hν hM hI r R hr hR hrR g hg hgc hgs hg1
  rw [hI r R hr hR hrR g hg hgc hgs]
  have hρ : 0 < r * R := mul_pos hr hR
  have hμB : μ (Metric.ball x (r * R)) ≤ ENNReal.ofReal (C * (r * R) ^ n) := hM (r * R) ⟨hρ, hrR⟩
  have hμB_ne_top : μ (Metric.ball x (r * R)) ≠ ∞ := (hμB.trans_lt ENNReal.ofReal_lt_top).ne
  have hzero : ∀ y ∉ Metric.ball x (r * R), g (blowUp x r y) = 0 := by
    intro y hy
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hy ?_
    have h1 := hgs hmem
    rw [mem_ball_zero_iff] at h1
    simp only [blowUp, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr] at h1
    rw [Metric.mem_ball, dist_eq_norm]
    exact (inv_mul_lt_iff₀ hr).1 h1
  have hbound : ∀ᵐ y ∂μ, ‖inner ℝ (g (blowUp x r y)) (ν y)‖ ≤
      (Metric.ball x (r * R)).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) y := by
    filter_upwards [hν] with y hy
    by_cases hyB : y ∈ Metric.ball x (r * R)
    · rw [Set.indicator_of_mem hyB, Pi.one_apply]
      calc ‖inner ℝ (g (blowUp x r y)) (ν y)‖ ≤ ‖g (blowUp x r y)‖ * ‖ν y‖ :=
            norm_inner_le_norm _ _
        _ ≤ 1 := by rw [hy, mul_one]; exact hg1 _
    · rw [Set.indicator_of_notMem hyB, hzero y hyB, inner_zero_left, norm_zero]
  have hint : Integrable ((Metric.ball x (r * R)).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ)) μ :=
    (integrableOn_const hμB_ne_top).integrable_indicator measurableSet_ball
  have hpair : ‖∫ y, inner ℝ (g (blowUp x r y)) (ν y) ∂μ‖ ≤ μ.real (Metric.ball x (r * R)) :=
    (norm_integral_le_of_norm_le hint hbound).trans_eq (integral_indicator_one measurableSet_ball)
  have hρn : 0 < (r * R) ^ n := pow_pos hρ n
  have hmass : μ.real (Metric.ball x (r * R)) ≤ max C 0 * (r * R) ^ n := by
    rw [measureReal_def]
    calc (μ (Metric.ball x (r * R))).toReal ≤ (ENNReal.ofReal (C * (r * R) ^ n)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hμB
      _ = max (C * (r * R) ^ n) 0 := ENNReal.toReal_ofReal'
      _ ≤ max C 0 * (r * R) ^ n :=
          max_le (mul_le_mul_of_nonneg_right (le_max_left C 0) hρn.le)
            (mul_nonneg (le_max_right C 0) hρn.le)
  have hrn : 0 < r ^ n := pow_pos hr n
  calc -((r ^ n)⁻¹ * ∫ y, inner ℝ (g (blowUp x r y)) (ν y) ∂μ)
      = (r ^ n)⁻¹ * -∫ y, inner ℝ (g (blowUp x r y)) (ν y) ∂μ := (mul_neg _ _).symm
    _ ≤ (r ^ n)⁻¹ * (max C 0 * (r * R) ^ n) :=
        mul_le_mul_of_nonneg_left
          ((neg_le_abs _).trans ((Real.norm_eq_abs _).symm.le.trans (hpair.trans hmass)))
          (inv_nonneg.2 hrn.le)
    _ = max C 0 * ((r ^ n)⁻¹ * r ^ n) * R ^ n := by rw [mul_pow]; ring
    _ = max C 0 * R ^ n := by rw [inv_mul_cancel₀ hrn.ne', mul_one]
private theorem blowUp_directional_limits : ∀ (N n : ℕ) (E : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (x e : EuclideanSpace ℝ (Fin N)) (ρ₁ : ℝ), AEStronglyMeasurable ν μ → (∀ᵐ y ∂μ, ‖ν y‖ = 1) → ‖e‖ = 1 → 0 < ρ₁ → (∀ ρ ∈ Ioo 0 ρ₁, μ (Metric.ball x ρ) < ∞) → Tendsto (fun ρ : ℝ ↦ (ρ ^ n)⁻¹ * ∫ y in Metric.ball x ρ, ‖ν y - e‖ ∂μ) (𝓝[>] 0) (𝓝 0) → (∀ r R : ℝ, 0 < r → 0 < R → r * R < ρ₁ → ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ Metric.ball 0 R → ∫ z in blowUp x r '' E, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g z = -((r ^ n)⁻¹ * ∫ y, inner ℝ (g (blowUp x r y)) (ν y) ∂μ)) → (∀ (ζ : EuclideanSpace ℝ (Fin N) → ℝ) (v : EuclideanSpace ℝ (Fin N)), ContDiff ℝ 1 ζ → HasCompactSupport ζ → inner ℝ v e = 0 → Tendsto (fun r : ℝ ↦ ∫ z in blowUp x r '' E, fderiv ℝ ζ z v) (𝓝[>] 0) (𝓝 0)) ∧ ∀ ζ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ → (∀ y, 0 ≤ ζ y) → ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫ z in blowUp x r '' E, fderiv ℝ ζ z e ≤ δ := by
  intro N n E μ ν x e ρ₁ hν hν1 he hρ₁ hF hX hI
  have hdiv : ∀ ζ : EuclideanSpace ℝ (Fin N) → ℝ, Differentiable ℝ ζ → ∀ w z : EuclideanSpace ℝ (Fin N),
      DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (fun z ↦ ζ z • w) z = fderiv ℝ ζ z w := by
    intro ζ hζ w z
    rw [DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence_eq_sum_inner
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))), fderiv_smul_const (hζ z)]
    simp only [ContinuousLinearMap.smulRight_apply, real_inner_smul_right]
    conv_rhs => rw [← (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))).sum_repr' w]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hscale : ∀ R : ℝ, 0 < R → Tendsto (fun r : ℝ ↦ r * R) (𝓝[>] 0) (𝓝[>] 0) := by
    intro R hR
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun r : ℝ ↦ r * R) (𝓝 0) (𝓝 (0 * R)) := tendsto_id.mul_const R
      rw [zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hr hR
  have hout : ∀ (y : EuclideanSpace ℝ (Fin N)) (r R : ℝ), 0 < r → y ∉ Metric.ball x (r * R) →
      blowUp x r y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R := by
    intro y r R hr hy h
    apply hy
    rw [Metric.mem_ball, dist_zero_right] at h
    rw [Metric.mem_ball, dist_eq_norm]
    unfold blowUp at h
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr] at h
    exact h
  have key : ∀ ζ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      ∃ R > 0, ∃ M : ℝ, (∀ z, ‖ζ z‖ ≤ M) ∧ ∀ r ∈ Ioo 0 (ρ₁ / R), ∀ w : EuclideanSpace ℝ (Fin N),
        IntegrableOn (fun y ↦ ‖ν y - e‖) (Metric.ball x (r * R)) μ ∧
        IntegrableOn (fun y ↦ ζ (blowUp x r y) * inner ℝ w (ν y)) (Metric.ball x (r * R)) μ ∧
        ∫ z in blowUp x r '' E, fderiv ℝ ζ z w =
          -((r ^ n)⁻¹ * ∫ y in Metric.ball x (r * R), ζ (blowUp x r y) * inner ℝ w (ν y) ∂μ) := by
    intro ζ hζ hζc
    obtain ⟨R, hR, hRsub⟩ := hζc.isCompact.isBounded.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin N))
    obtain ⟨M, hM⟩ := hζ.continuous.bounded_above_of_compact_support hζc
    refine ⟨R, hR, M, hM, fun r hr w ↦ ?_⟩
    have hr0 : 0 < r := hr.1
    have hrR : r * R < ρ₁ := (lt_div_iff₀ hR).1 hr.2
    have hB : μ (Metric.ball x (r * R)) ≠ ∞ := (hF _ ⟨mul_pos hr0 hR, hrR⟩).ne
    have hη : Continuous (blowUp x r) := by
      unfold blowUp
      fun_prop
    refine ⟨?_, ?_, ?_⟩
    · refine Measure.integrableOn_of_bounded (M := 2) hB (hν.sub aestronglyMeasurable_const).norm ?_
      filter_upwards [ae_restrict_of_ae hν1] with y hy
      rw [norm_norm]
      calc ‖ν y - e‖ ≤ ‖ν y‖ + ‖e‖ := norm_sub_le _ _
        _ = 2 := by rw [hy, he]; norm_num
    · refine Measure.integrableOn_of_bounded (M := M * ‖w‖) hB
        ((hζ.continuous.comp hη).aestronglyMeasurable.mul
          ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).comp_aestronglyMeasurable
            hν)) ?_
      filter_upwards [ae_restrict_of_ae hν1] with y hy
      rw [norm_mul]
      calc ‖ζ (blowUp x r y)‖ * ‖inner ℝ w (ν y)‖ ≤ M * (‖w‖ * ‖ν y‖) :=
            mul_le_mul (hM _) (norm_inner_le_norm _ _) (norm_nonneg _) ((norm_nonneg _).trans (hM 0))
        _ = M * ‖w‖ := by rw [hy, mul_one]
    · have hI' := hI r R hr0 hR hrR (fun z ↦ ζ z • w) (hζ.smul contDiff_const)
        (hζc.smul_right (f' := fun _ : EuclideanSpace ℝ (Fin N) ↦ w))
        ((tsupport_smul_subset_left ζ (fun _ ↦ w)).trans hRsub)
      have hdiff : Differentiable ℝ ζ := hζ.differentiable one_ne_zero
      simp only [hdiv ζ hdiff, real_inner_smul_left] at hI'
      rw [hI', setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro y hy
      have h0 : ζ (blowUp x r y) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h ↦ hout y r R hr0 hy (hRsub h))
      simp [h0]
  refine ⟨?_, ?_⟩
  · intro ζ v hζ hζc hve
    obtain ⟨R, hR, M, hM, hkey⟩ := key ζ hζ hζc
    have hlim : Tendsto (fun r : ℝ ↦ M * ‖v‖ * R ^ n *
        (((r * R) ^ n)⁻¹ * ∫ y in Metric.ball x (r * R), ‖ν y - e‖ ∂μ)) (𝓝[>] 0) (𝓝 0) := by
      have h := (hX.comp (hscale R hR)).const_mul (M * ‖v‖ * R ^ n)
      rw [mul_zero] at h
      exact h
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT (div_pos hρ₁ hR)] with r hr
    obtain ⟨hi1, -, heq⟩ := hkey r hr v
    have hr0 : 0 < r := hr.1
    have hle : ‖∫ y in Metric.ball x (r * R), ζ (blowUp x r y) * inner ℝ v (ν y) ∂μ‖ ≤
        M * ‖v‖ * ∫ y in Metric.ball x (r * R), ‖ν y - e‖ ∂μ := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (Integrable.const_mul hi1 _) ?_
      filter_upwards with y
      have h1 : inner ℝ v (ν y) = inner ℝ v (ν y - e) := by rw [inner_sub_right, hve, sub_zero]
      rw [norm_mul, h1, mul_assoc]
      exact mul_le_mul (hM _) (norm_inner_le_norm _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (hM 0))
    rw [heq, norm_neg, norm_mul, norm_inv, norm_pow, Real.norm_of_nonneg hr0.le]
    calc (r ^ n)⁻¹ * ‖∫ y in Metric.ball x (r * R), ζ (blowUp x r y) * inner ℝ v (ν y) ∂μ‖
        ≤ (r ^ n)⁻¹ * (M * ‖v‖ * ∫ y in Metric.ball x (r * R), ‖ν y - e‖ ∂μ) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (pow_nonneg hr0.le n))
      _ = M * ‖v‖ * R ^ n * (((r * R) ^ n)⁻¹ * ∫ y in Metric.ball x (r * R), ‖ν y - e‖ ∂μ) := by
        have hRn : R ^ n ≠ 0 := pow_ne_zero _ hR.ne'
        have hrn : r ^ n ≠ 0 := pow_ne_zero _ hr0.ne'
        rw [mul_pow]
        field_simp
  · intro ζ hζ hζc hζ0 δ hδ
    obtain ⟨R, hR, M, hM, hkey⟩ := key ζ hζ hζc
    have hlim : Tendsto (fun r : ℝ ↦ M * R ^ n *
        (((r * R) ^ n)⁻¹ * ∫ y in Metric.ball x (r * R), ‖ν y - e‖ ∂μ)) (𝓝[>] 0) (𝓝 0) := by
      have h := (hX.comp (hscale R hR)).const_mul (M * R ^ n)
      rw [mul_zero] at h
      exact h
    filter_upwards [Ioo_mem_nhdsGT (div_pos hρ₁ hR), (tendsto_order.1 hlim).2 δ hδ] with r hr hlt
    refine le_trans ?_ hlt.le
    obtain ⟨hi1, hi2, heq⟩ := hkey r hr e
    have hr0 : 0 < r := hr.1
    have hle : -∫ y in Metric.ball x (r * R), ζ (blowUp x r y) * inner ℝ e (ν y) ∂μ ≤
        M * ∫ y in Metric.ball x (r * R), ‖ν y - e‖ ∂μ := by
      rw [← integral_neg, ← integral_const_mul]
      refine integral_mono_ae hi2.neg (Integrable.const_mul hi1 M) ?_
      filter_upwards with y
      have h1 : inner ℝ e (ν y) = 1 + inner ℝ e (ν y - e) := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, he]; ring
      have h2 : -inner ℝ e (ν y - e) ≤ ‖ν y - e‖ := by
        have h := abs_real_inner_le_norm e (ν y - e)
        rw [he, one_mul] at h
        exact (neg_le_abs _).trans h
      have h3 : ζ (blowUp x r y) ≤ M := (Real.le_norm_self _).trans (hM _)
      have h4 := hζ0 (blowUp x r y)
      rw [h1]
      nlinarith [mul_nonneg h4 (by linarith : 0 ≤ ‖ν y - e‖ + inner ℝ e (ν y - e)),
        mul_nonneg (sub_nonneg.2 h3) (norm_nonneg (ν y - e))]
    rw [heq]
    calc -((r ^ n)⁻¹ * ∫ y in Metric.ball x (r * R), ζ (blowUp x r y) * inner ℝ e (ν y) ∂μ)
        = (r ^ n)⁻¹ * -∫ y in Metric.ball x (r * R), ζ (blowUp x r y) * inner ℝ e (ν y) ∂μ := by
          ring
      _ ≤ (r ^ n)⁻¹ * (M * ∫ y in Metric.ball x (r * R), ‖ν y - e‖ ∂μ) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (pow_nonneg hr0.le n))
      _ = M * R ^ n * (((r * R) ^ n)⁻¹ * ∫ y in Metric.ball x (r * R), ‖ν y - e‖ ∂μ) := by
        have hRn : R ^ n ≠ 0 := pow_ne_zero _ hR.ne'
        have hrn : r ^ n ≠ 0 := pow_ne_zero _ hr0.ne'
        rw [mul_pow]
        field_simp
private theorem blowUp_gaussGreen_identity : ∀ (n : ℕ) (U E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), IsOpen U → NullMeasurableSet E volume → IsGaussGreenPair U E μ ν → 0 < r → ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)), ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ blowUp x r '' U → ∫ z in blowUp x r '' E, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g z = -((r ^ n)⁻¹ * ∫ y, inner ℝ (g (blowUp x r y)) (ν y) ∂μ) := by
  intro n U E μ ν x r hU _ hGG hr g hg hgc hgU
  obtain ⟨-, -, -, -, hGG⟩ := hGG
  set φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    (Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  set e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    (MeasurableEquiv.subRight x).trans (MeasurableEquiv.smul₀ r⁻¹ (inv_ne_zero hr.ne'))
  have he : ⇑e = blowUp x r := rfl
  have hcd : ContDiff ℝ 1 (g ∘ blowUp x r) :=
    hg.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
  have hcs : HasCompactSupport (g ∘ blowUp x r) := hgc.comp_homeomorph φ
  have hts : tsupport (g ∘ blowUp x r) ⊆ U := by
    refine (tsupport_comp_subset_preimage g φ.continuous).trans fun y hy ↦ ?_
    obtain ⟨u, hu, huy⟩ := hgU (show φ y ∈ tsupport g from hy)
    exact φ.injective huy ▸ hu
  have hη : ∀ y, HasFDerivAt (blowUp x r) (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) y :=
    fun y ↦ ((hasFDerivAt_id y).sub_const x).const_smul r⁻¹
  have hdiv : ∀ y, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (g ∘ blowUp x r) y =
      r⁻¹ * DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g (blowUp x r y) := by
    intro y
    have hd := ((hg.differentiable one_ne_zero) (blowUp x r y)).hasFDerivAt.comp y (hη y)
    rw [DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence, hd.fderiv, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
    rfl
  have hGG' : ∫ y in E ∩ U, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (g ∘ blowUp x r) y =
      -∫ y, inner ℝ (g (blowUp x r y)) (ν y) ∂μ := hGG _ hcd hcs hts
  have hEU : ∫ y in E ∩ U, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (g ∘ blowUp x r) y =
      ∫ y in E, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (g ∘ blowUp x r) y := by
    rw [← setIntegral_indicator hU.measurableSet, Set.indicator_eq_self.2
      ((DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.support_euclideanDivergence_subset _).trans hts)]
  have hmap : (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).map e = ENNReal.ofReal (r ^ (n + 1)) • volume := by
    ext T -
    have hT : ⇑e ⁻¹' T = (fun y ↦ y + -x) ⁻¹' ((fun z ↦ r⁻¹ • z) ⁻¹' T) := by
      ext y
      simp [he, blowUp, sub_eq_add_neg]
    rw [e.map_apply, Measure.smul_apply, hT, measure_preimage_add_right,
      Set.preimage_smul_inv₀ hr.ne', Measure.addHaar_smul, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hr _), smul_eq_mul]
  have hres : ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict E).map e =
      ENNReal.ofReal (r ^ (n + 1)) • (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (e '' E) := by
    rw [← Measure.restrict_smul, ← hmap, e.restrict_map, e.preimage_image]
  have hcov : ∫ y in E, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g (blowUp x r y) =
      r ^ (n + 1) *
        ∫ z in blowUp x r '' E, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g z := by
    rw [← he, ← integral_map_equiv, hres, integral_smul_measure,
      ENNReal.toReal_ofReal (pow_pos hr _).le, smul_eq_mul]
  have hmain : r ^ n * ∫ z in blowUp x r '' E,
      DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g z =
        -∫ y, inner ℝ (g (blowUp x r y)) (ν y) ∂μ := by
    rw [← hGG', hEU]
    simp only [hdiv]
    rw [integral_const_mul, hcov, ← mul_assoc, pow_succ', ← mul_assoc, inv_mul_cancel₀ hr.ne',
      one_mul]
  rw [neg_mul_eq_mul_neg, ← hmain, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hr.ne'), one_mul]
private noncomputable def normalAverageTotal {N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N))
    (ρ : ℝ) : EuclideanSpace ℝ (Fin N) :=
  if h : μ (Metric.ball x ρ) ≠ 0 ∧ μ (Metric.ball x ρ) ≠ ∞ then normalAverage μ ν x ρ h else 0

private theorem tendsto_comap_subtype_iff {α β : Type*} [TopologicalSpace β] {l : Filter α}
    {P : α → Prop} (g : α → β) {v : β} (hP : ∀ᶠ x in l, P x) :
    Tendsto (fun x : {x // P x} => g x.1) (comap Subtype.val l) (𝓝 v) ↔ Tendsto g l (𝓝 v) :=
  have hrange : Set.range Subtype.val = {x | P x} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  Filter.tendsto_comap'_iff (m := g) (i := Subtype.val) (f := l) (g := 𝓝 v)
    (by simpa [hrange, Filter.Eventually] using hP)

private theorem normalAverageTotal_eq_of_guard {N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    {ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {x : EuclideanSpace ℝ (Fin N)}
    {ρ : ℝ} (hρ : μ (Metric.ball x ρ) ≠ 0 ∧ μ (Metric.ball x ρ) ≠ ∞) :
    normalAverageTotal μ ν x ρ = normalAverage μ ν x ρ hρ := by
  rw [normalAverageTotal, dite_eq_left hρ]

private theorem reducedBoundary_basic : ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), ∀ (x : EuclideanSpace ℝ (Fin N)) (hx : x ∈ reducedBoundary U μ ν), x ∈ U ∧ ‖reducedNormal U μ ν x hx‖ = 1 ∧ Tendsto (normalAverageTotal μ ν x) (𝓝[>] 0) (𝓝 (reducedNormal U μ ν x hx)) ∧ ∀ ρ : ℝ, 0 < ρ → 0 < μ (Metric.ball x ρ) := by
  intro N U μ ν x hx
  have hxU : x ∈ U := hx.1
  have hguard : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), μ (Metric.ball x ρ) ≠ 0 ∧ μ (Metric.ball x ρ) ≠ ∞ := hx.2.1
  have hv1' : ‖reducedNormal U μ ν x hx‖ = 1 := (reducedNormal_spec U μ ν x hx).2
  have hv' : Tendsto (normalAverageTotal μ ν x) (𝓝[>] (0 : ℝ)) (𝓝 (reducedNormal U μ ν x hx)) := by
    rw [← tendsto_comap_subtype_iff (l := 𝓝[>] (0 : ℝ))
      (P := fun ρ : ℝ => μ (Metric.ball x ρ) ≠ 0 ∧ μ (Metric.ball x ρ) ≠ ∞)
      (g := normalAverageTotal μ ν x) (v := reducedNormal U μ ν x hx) hguard]
    refine (reducedNormal_spec U μ ν x hx).1.congr' ?_
    filter_upwards with ρ
    exact (normalAverageTotal_eq_of_guard ρ.2).symm
  refine ⟨hxU, hv1', hv', fun ρ hρ ↦ pos_iff_ne_zero.2 fun h0 ↦ ?_⟩
  have hA : normalAverageTotal μ ν x =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    have hr0 : μ (Metric.ball x r) = 0 := measure_mono_null (Metric.ball_subset_ball hr.2.le) h0
    simp [normalAverageTotal, hr0]
  have hv0 : reducedNormal U μ ν x hx = 0 :=
    tendsto_nhds_unique_of_eventuallyEq hv' tendsto_const_nhds hA
  simp [hv0] at hv1'
private theorem normal_excess_le_sqrt : ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (e : EuclideanSpace ℝ (Fin N)) (S : Set (EuclideanSpace ℝ (Fin N))), μ S < ∞ → AEStronglyMeasurable ν μ → (∀ᵐ y ∂μ, ‖ν y‖ = 1) → ‖e‖ = 1 → ∫ y in S, ‖ν y - e‖ ∂μ ≤ (μ S).toReal * Real.sqrt (2 * (1 - (μ S).toReal⁻¹ * ∫ y in S, inner ℝ (ν y) e ∂μ)) := by
  intro N μ ν e S hS hν hν1 he
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS.ne
  have hνS : ∀ᵐ y ∂(μ.restrict S), ‖ν y‖ = 1 := ae_restrict_of_ae hν1
  have hνm : AEStronglyMeasurable ν (μ.restrict S) := hν.restrict
  have hf_meas : AEStronglyMeasurable (fun y ↦ ‖ν y - e‖) (μ.restrict S) :=
    (hνm.sub aestronglyMeasurable_const).norm
  have hf_bd : ∀ᵐ y ∂(μ.restrict S), ‖ν y - e‖ ≤ 2 := by
    filter_upwards [hνS] with y hy
    calc ‖ν y - e‖ ≤ ‖ν y‖ + ‖e‖ := norm_sub_le _ _
      _ = 2 := by rw [hy, he]; norm_num
  have hf_int : Integrable (fun y ↦ ‖ν y - e‖) (μ.restrict S) := by
    refine Integrable.of_bound hf_meas 2 ?_
    filter_upwards [hf_bd] with y hy
    rwa [Real.norm_of_nonneg (norm_nonneg _)]
  have hf2_int : Integrable (fun y ↦ ‖ν y - e‖ ^ 2) (μ.restrict S) := by
    refine Integrable.of_bound (hf_meas.pow 2) 4 ?_
    filter_upwards [hf_bd] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (ν y - e)]
  have hg_int : Integrable (fun y ↦ inner ℝ (ν y) e) (μ.restrict S) := by
    refine Integrable.of_bound ((continuous_id.inner continuous_const).comp_aestronglyMeasurable
      (g := fun v : EuclideanSpace ℝ (Fin N) ↦ inner ℝ v e) hνm) 1 ?_
    filter_upwards [hνS] with y hy
    calc ‖inner ℝ (ν y) e‖ ≤ ‖ν y‖ * ‖e‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hy, he]; norm_num
  set m := (μ S).toReal
  set I := ∫ y in S, inner ℝ (ν y) e ∂μ
  set J := ∫ y in S, ‖ν y - e‖ ∂μ
  have hreal : (μ.restrict S).real univ = m := by
    simp [measureReal_def, m]
  have hK : ∫ y in S, ‖ν y - e‖ ^ 2 ∂μ = 2 * (m - I) := by
    have hae : (fun y ↦ ‖ν y - e‖ ^ 2) =ᵐ[μ.restrict S] fun y ↦ 2 - 2 * inner ℝ (ν y) e := by
      filter_upwards [hνS] with y hy
      rw [norm_sub_sq_real, hy, he]; ring
    rw [integral_congr_ae hae, integral_sub (integrable_const _) (hg_int.const_mul 2),
      integral_const_mul, integral_const, hreal, smul_eq_mul]
    ring
  have hJnn : 0 ≤ J := integral_nonneg fun y ↦ norm_nonneg _
  by_cases hm0 : m = 0
  · have hS0 : μ S = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).mp hm0 with h | h
      · exact h
      · exact absurd h hS.ne
    have hres : μ.restrict S = 0 := Measure.restrict_eq_zero.mpr hS0
    have hJ0 : J = 0 := by simp [J, hres]
    rw [hJ0, hm0, zero_mul]
  · have hmpos : 0 < m := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hm0)
    have hCS : J ^ 2 ≤ m * (2 * (m - I)) := by
      have h0 : 0 ≤ ∫ y in S, (‖ν y - e‖ - J / m) ^ 2 ∂μ := integral_nonneg fun y ↦ sq_nonneg _
      have hexp : ∫ y in S, (‖ν y - e‖ - J / m) ^ 2 ∂μ =
          2 * (m - I) - 2 * (J / m) * J + (J / m) ^ 2 * m := by
        have hfun : (fun y ↦ (‖ν y - e‖ - J / m) ^ 2) =
            fun y ↦ (‖ν y - e‖ ^ 2 - 2 * (J / m) * ‖ν y - e‖) + (J / m) ^ 2 := by
          ext y; ring
        have h1 : Integrable (fun y ↦ ‖ν y - e‖ ^ 2 - 2 * (J / m) * ‖ν y - e‖) (μ.restrict S) :=
          hf2_int.sub (hf_int.const_mul _)
        rw [hfun, integral_add h1 (integrable_const _),
          integral_sub hf2_int (hf_int.const_mul _), integral_const_mul, integral_const, hreal,
          hK, smul_eq_mul]
        ring
      rw [hexp] at h0
      have hJm : (J / m) ^ 2 * m = J ^ 2 / m := by field_simp
      have h2 : 2 * (J / m) * J = 2 * (J ^ 2 / m) := by field_simp
      rw [hJm, h2] at h0
      have h3 : J ^ 2 / m ≤ 2 * (m - I) := by linarith
      rwa [div_le_iff₀ hmpos, mul_comm] at h3
    calc J = Real.sqrt (J ^ 2) := (Real.sqrt_sq hJnn).symm
      _ ≤ Real.sqrt (m * (2 * (m - I))) := Real.sqrt_le_sqrt hCS
      _ = m * Real.sqrt (2 * (1 - m⁻¹ * I)) := by
        rw [show m * (2 * (m - I)) = m ^ 2 * (2 * (1 - m⁻¹ * I)) by field_simp,
          Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hmpos.le]
private theorem tendsto_inner_normalAverage : ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K < ∞) → AEStronglyMeasurable ν μ → (∀ᵐ y ∂μ, ‖ν y‖ = 1) → ∀ (x : EuclideanSpace ℝ (Fin N)) (hx : x ∈ reducedBoundary U μ ν), Tendsto (fun ρ : ℝ ↦ (μ (Metric.ball x ρ)).toReal⁻¹ * ∫ y in Metric.ball x ρ, inner ℝ (ν y) (reducedNormal U μ ν x hx) ∂μ) (𝓝[>] 0) (𝓝 1) := by
  intro N U μ ν hU hfin hν hν1 x hx
  obtain ⟨hxU, he, hA, hpos⟩ := reducedBoundary_basic N U μ ν x hx
  set e := reducedNormal U μ ν x hx
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hxU
  have hrU : Metric.closedBall x (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεU
  have hfinr : μ (Metric.closedBall x (ε / 2)) < ∞ := hfin _ (isCompact_closedBall x _) hrU
  have hlim : Tendsto (fun ρ ↦ inner ℝ (normalAverageTotal μ ν x ρ) e) (𝓝[>] 0)
      (𝓝 (inner ℝ e e)) := hA.inner tendsto_const_nhds
  rw [real_inner_self_eq_norm_sq, he, one_pow] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with ρ hρ
  have hfinρ : μ (Metric.ball x ρ) < ∞ := (measure_mono (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall hρ.2.le))).trans_lt hfinr
  have hint : IntegrableOn ν (Metric.ball x ρ) μ :=
    IntegrableOn.of_bound hfinρ hν.restrict 1 ((ae_restrict_of_ae hν1).mono fun y hy ↦ hy.le)
  have hcomm : ∫ y in Metric.ball x ρ, inner ℝ (ν y) e ∂μ =
      inner ℝ (∫ y in Metric.ball x ρ, ν y ∂μ) e := by
    simpa only [innerSL_apply_apply, real_inner_comm e] using
      (innerSL ℝ e).integral_comp_comm hint
  rw [normalAverageTotal_eq_of_guard ⟨(hpos ρ hρ.1).ne', hfinρ.ne⟩, normalAverage,
    real_inner_smul_left, hcomm]
private theorem normalAverage_bounds : ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K < ∞) → AEStronglyMeasurable ν μ → (∀ᵐ y ∂μ, ‖ν y‖ = 1) → ∀ (x : EuclideanSpace ℝ (Fin N)) (hx : x ∈ reducedBoundary U μ ν), ‖reducedNormal U μ ν x hx‖ = 1 ∧ (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ Metric.ball x ρ₀ ⊆ U ∧ ∀ ρ ∈ Ioo 0 ρ₀, 0 < μ (Metric.ball x ρ) ∧ (μ (Metric.ball x ρ)).toReal ≤ 2 * ∫ y in Metric.ball x ρ, inner ℝ (ν y) (reducedNormal U μ ν x hx) ∂μ) ∧ ∀ (n : ℕ) (C ρ₂ : ℝ), 0 < ρ₂ → (∀ ρ ∈ Ioo 0 ρ₂, μ (Metric.ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ n)) → Tendsto (fun ρ : ℝ ↦ (ρ ^ n)⁻¹ * ∫ y in Metric.ball x ρ, ‖ν y - reducedNormal U μ ν x hx‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  intro N U μ ν hU hfin hν hν1 x hx
  obtain ⟨hxU, he, -, hpos⟩ := reducedBoundary_basic N U μ ν x hx
  have ha := tendsto_inner_normalAverage N U μ ν hU hfin hν hν1 x hx
  set e := reducedNormal U μ ν x hx
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hxU
  have hr : 0 < ε / 2 := half_pos hε
  have hrU : Metric.closedBall x (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεU
  have hfinρ : ∀ ρ ≤ ε / 2, μ (Metric.ball x ρ) < ∞ := fun ρ hρ ↦
    (measure_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall hρ))).trans_lt (hfin _ (isCompact_closedBall x _) hrU)
  refine ⟨he, ?_, ?_⟩
  · obtain ⟨δ, hδ, hδa⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (ha.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1))
    refine ⟨min δ (ε / 2), lt_min hδ hr, (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (min_le_right _ _))).trans hrU,
      fun ρ hρ ↦ ⟨hpos ρ hρ.1, ?_⟩⟩
    have h12 : 1 / 2 <
        (μ (Metric.ball x ρ)).toReal⁻¹ * ∫ y in Metric.ball x ρ, inner ℝ (ν y) e ∂μ :=
      hδa ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
    have hm : 0 < (μ (Metric.ball x ρ)).toReal :=
      ENNReal.toReal_pos (hpos ρ hρ.1).ne' (hfinρ ρ (hρ.2.le.trans (min_le_right _ _))).ne
    rw [lt_inv_mul_iff₀ hm] at h12
    linarith
  · intro n C ρ₂ hρ₂ hmass
    have hup : Tendsto (fun ρ : ℝ ↦ max C 0 * Real.sqrt (2 * (1 - (μ (Metric.ball x ρ)).toReal⁻¹ *
        ∫ y in Metric.ball x ρ, inner ℝ (ν y) e ∂μ))) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun t : ℝ ↦ max C 0 * Real.sqrt (2 * (1 - t)) := by fun_prop
      exact (hc.tendsto' 1 0 (by simp)).comp ha
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hρ.le n)) (integral_nonneg fun y ↦ norm_nonneg _)
    · filter_upwards [Ioo_mem_nhdsGT (lt_min hρ₂ hr)] with ρ hρ
      have hρn : 0 < ρ ^ n := pow_pos hρ.1 n
      have hm : (μ (Metric.ball x ρ)).toReal ≤ max C 0 * ρ ^ n :=
        calc (μ (Metric.ball x ρ)).toReal ≤ (ENNReal.ofReal (C * ρ ^ n)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top
                (hmass ρ ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩)
          _ = max C 0 * ρ ^ n := by
              rw [ENNReal.toReal_ofReal', max_mul_of_nonneg _ _ hρn.le, zero_mul]
      have hB := normal_excess_le_sqrt N μ ν e (Metric.ball x ρ)
        (hfinρ ρ (hρ.2.le.trans (min_le_right _ _))) hν hν1 he
      calc (ρ ^ n)⁻¹ * ∫ y in Metric.ball x ρ, ‖ν y - e‖ ∂μ
          ≤ (ρ ^ n)⁻¹ * (max C 0 * ρ ^ n * Real.sqrt (2 * (1 - (μ (Metric.ball x ρ)).toReal⁻¹ *
              ∫ y in Metric.ball x ρ, inner ℝ (ν y) e ∂μ))) :=
            mul_le_mul_of_nonneg_left
              (hB.trans (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _)))
              (inv_nonneg.mpr hρn.le)
        _ = max C 0 * Real.sqrt (2 * (1 - (μ (Metric.ball x ρ)).toReal⁻¹ *
              ∫ y in Metric.ball x ρ, inner ℝ (ν y) e ∂μ)) := by
            rw [mul_comm (max C 0), mul_assoc, inv_mul_cancel_left₀ hρn.ne']
private theorem ball_mass_le : ∀ (n : ℕ) (U E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))), IsOpen U → NullMeasurableSet E volume → IsGaussGreenPair U E μ ν → ∀ (x w : EuclideanSpace ℝ (Fin (n + 1))) (ρ₁ : ℝ), ‖w‖ ≤ 1 → Metric.ball x ρ₁ ⊆ U → (∀ ρ ∈ Ioo 0 ρ₁, (μ (Metric.ball x ρ)).toReal ≤ 2 * ∫ y in Metric.ball x ρ, inner ℝ (ν y) w ∂μ) → ∀ ρ ∈ Ioo 0 ρ₁, μ (Metric.ball x ρ) ≤ ENNReal.ofReal (2 * (n + 1) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal * ρ ^ n) := by
  intro n U E μ ν hU hE hpair x w ρ₁ hw hxU hhalf ρ hρ
  set ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal with hω
  have hω0 : 0 ≤ ω := ENNReal.toReal_nonneg
  have hBfin : ∀ r : ℝ, volume (Metric.ball x r) ≠ ∞ := fun r => measure_ball_lt_top.ne
  have hVfin : ∀ r : ℝ, volume (E ∩ Metric.ball x r) ≠ ∞ := fun r =>
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hVmono : Monotone fun r : ℝ ↦ (volume (E ∩ Metric.ball x r)).toReal := fun r s hrs =>
    ENNReal.toReal_mono (hVfin s)
      (measure_mono (inter_subset_inter_right E (Metric.ball_subset_ball hrs)))
  have hμfin : ∀ r < ρ₁, μ (Metric.ball x r) ≠ ∞ := fun r hr =>
    ((measure_mono Metric.ball_subset_closedBall).trans_lt (hpair.2.1 _ (isCompact_closedBall x r)
      ((Metric.closedBall_subset_ball hr).trans hxU))).ne
  have hball : ∀ r : ℝ, 0 ≤ r → (volume (Metric.ball x r)).toReal = ω * r ^ (n + 1) := by
    intro r hr
    rw [hω, Measure.addHaar_ball volume x hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr _)]
    exact mul_comm _ _
  have hgrowth : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      (volume (E ∩ Metric.ball x t)).toReal + ω * s ^ (n + 1) ≤
        (volume (E ∩ Metric.ball x s)).toReal + ω * t ^ (n + 1) := by
    intro s t hs hst
    have hsub : Metric.ball x s ⊆ Metric.ball x t := Metric.ball_subset_ball hst
    have hcover : E ∩ Metric.ball x t ⊆
        (E ∩ Metric.ball x s) ∪ (Metric.ball x t \ Metric.ball x s) := by
      intro y hy
      by_cases hys : y ∈ Metric.ball x s
      · exact Or.inl ⟨hy.1, hys⟩
      · exact Or.inr ⟨hy.2, hys⟩
    have hsplit : volume (Metric.ball x t \ Metric.ball x s) + volume (Metric.ball x s) =
        volume (Metric.ball x t) := by
      have h := measure_sdiff_add_inter (μ := volume) (Metric.ball x t)
        (measurableSet_ball : MeasurableSet (Metric.ball x s))
      rwa [inter_eq_right.2 hsub] at h
    have hle : volume (E ∩ Metric.ball x t) + volume (Metric.ball x s) ≤
        volume (E ∩ Metric.ball x s) + volume (Metric.ball x t) := by
      calc volume (E ∩ Metric.ball x t) + volume (Metric.ball x s)
          ≤ volume (E ∩ Metric.ball x s) + volume (Metric.ball x t \ Metric.ball x s) +
              volume (Metric.ball x s) := by
            gcongr
            exact (measure_mono hcover).trans (measure_union_le _ _)
        _ = volume (E ∩ Metric.ball x s) + volume (Metric.ball x t) := by rw [add_assoc, hsplit]
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hVfin s, hBfin t⟩) hle
    rwa [ENNReal.toReal_add (hVfin t) (hBfin s), ENNReal.toReal_add (hVfin s) (hBfin t),
      hball s hs, hball t (hs.trans hst)] at h
  have hgood : ∀ᵐ r : ℝ, r ∈ Ioo 0 ρ₁ →
      (μ (Metric.ball x r)).toReal ≤ 2 * (n + 1) * ω * r ^ n := by
    filter_upwards [hVmono.ae_differentiableAt] with r hdiff hr
    have hd := hdiff.hasDerivAt
    have h1 := integral_normal_inner_le_hasDerivAt (n + 1) U E μ ν hU hE hpair x w r _
      hr.1 ((Metric.closedBall_subset_ball hr.2).trans hxU) hw hd
    have hg : HasDerivAt (fun t : ℝ ↦ ω * t ^ (n + 1) - (volume (E ∩ Metric.ball x t)).toReal)
        ((n + 1) * ω * r ^ n - deriv (fun t : ℝ ↦ (volume (E ∩ Metric.ball x t)).toReal) r) r :=
      (((hasDerivAt_pow (n + 1) r).const_mul ω).sub hd).congr_deriv (by
        rw [Nat.add_sub_cancel]; push_cast; ring)
    have h2 : 0 ≤ (n + 1) * ω * r ^ n -
        deriv (fun t : ℝ ↦ (volume (E ∩ Metric.ball x t)).toReal) r := by
      refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsGT_le_nhdsNE r)) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hrt : r < t := ht
      have hmono : ω * r ^ (n + 1) - (volume (E ∩ Metric.ball x r)).toReal ≤
          ω * t ^ (n + 1) - (volume (E ∩ Metric.ball x t)).toReal := by
        linarith [hgrowth r t hr.1.le hrt.le]
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.2 hmono) (sub_nonneg.2 hrt.le)
    linarith [hhalf r hr]
  obtain ⟨hρ0, hρ1⟩ := hρ
  have hcoef : 0 ≤ 2 * ((n : ℝ) + 1) * ω := mul_nonneg (by positivity) hω0
  have hbound : ∀ t ∈ Ioo ρ ρ₁, (μ (Metric.ball x ρ)).toReal ≤ 2 * (n + 1) * ω * t ^ n := by
    intro t ht
    have hpos : volume (Ioo ρ t) ≠ 0 := by
      rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos]
      exact ht.1
    obtain ⟨r, hr, hrgood⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae hgood)
    have hr' : r ∈ Ioo 0 ρ₁ := ⟨hρ0.trans hr.1, hr.2.trans ht.2⟩
    calc (μ (Metric.ball x ρ)).toReal ≤ (μ (Metric.ball x r)).toReal :=
          ENNReal.toReal_mono (hμfin r hr'.2) (measure_mono (Metric.ball_subset_ball hr.1.le))
      _ ≤ 2 * (n + 1) * ω * r ^ n := hrgood hr'
      _ ≤ 2 * (n + 1) * ω * t ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr'.1.le hr.2.le n) hcoef
  have hlim : Tendsto (fun t : ℝ ↦ 2 * (n + 1) * ω * t ^ n) (𝓝[>] ρ)
      (𝓝 (2 * (n + 1) * ω * ρ ^ n)) :=
    ((continuous_const.mul (continuous_pow n)).tendsto ρ).mono_left nhdsWithin_le_nhds
  rw [ENNReal.le_ofReal_iff_toReal_le (hμfin ρ hρ1) (mul_nonneg hcoef (pow_nonneg hρ0.le n))]
  exact ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hρ1) hbound)
theorem IsGaussGreenPair.compl : ∀ (N : ℕ) (U E : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → NullMeasurableSet E volume → IsGaussGreenPair U E μ ν → IsGaussGreenPair U (U \ E) μ (-ν) := by
  intro N U E μ ν hU hE hpair
  obtain ⟨hμU, hμK, hνm, hν1, hGG⟩ := hpair
  refine ⟨hμU, hμK, hνm.neg, ?_, ?_⟩
  · filter_upwards [hν1] with x hx
    simpa using hx
  intro g hg hgc hgU
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))
  have hdiv : ∀ x, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x =
      ∑ i, inner ℝ (b i) (fderiv ℝ g x (b i)) :=
    DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence_eq_sum_inner b g
  have hDcont : ∀ v : EuclideanSpace ℝ (Fin N), Continuous (fun x ↦ fderiv ℝ g x v) := fun v ↦
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDg : ∀ v : EuclideanSpace ℝ (Fin N), Integrable (fun x ↦ fderiv ℝ g x v) volume := fun v ↦
    (hDcont v).integrable_of_hasCompactSupport (hgc.fderiv_apply (𝕜 := ℝ) v)
  have hterm : ∀ i, Integrable (fun x ↦ inner ℝ (b i) (fderiv ℝ g x (b i))) volume := fun i ↦
    (continuous_const.inner (hDcont (b i))).integrable_of_hasCompactSupport
      ((hgc.fderiv_apply (𝕜 := ℝ) (b i)).comp_left (inner_zero_right (b i)))
  have hint : Integrable (DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g) volume := by
    rw [funext hdiv]
    exact integrable_finsetSum _ fun i _ ↦ hterm i
  have hDzero : ∀ v : EuclideanSpace ℝ (Fin N), ∫ x, fderiv ℝ g x v = 0 := by
    intro v
    obtain ⟨C, hC⟩ := (hg.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (hgc.fderiv ℝ)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    set K' := Metric.cthickening ‖v‖ (tsupport g)
    have hK' : IsCompact K' := hgc.isCompact.cthickening
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) (F := fun (t : ℝ) (x : EuclideanSpace ℝ (Fin N)) ↦ g (x + t • v))
      (F' := fun (t : ℝ) (x : EuclideanSpace ℝ (Fin N)) ↦ fderiv ℝ g (x + t • v) v) (x₀ := 0)
      (bound := K'.indicator (fun _ ↦ C * ‖v‖)) (s := Metric.ball 0 1)
      (Metric.ball_mem_nhds 0 one_pos)
      (Eventually.of_forall fun t ↦
        (hg.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
      (by simpa using hg.continuous.integrable_of_hasCompactSupport hgc)
      ((((hg.continuous_fderiv one_ne_zero).comp
        (continuous_id.add continuous_const)).clm_apply continuous_const).aestronglyMeasurable)
      (ae_of_all _ fun x t ht ↦ ?_)
      ((integrableOn_const hK'.measure_lt_top.ne).integrable_indicator hK'.measurableSet)
      (ae_of_all _ fun x t _ ↦ ?_)
    · have hconst : (fun t : ℝ ↦ ∫ x, g (x + t • v)) = fun _ ↦ ∫ x, g x :=
        funext fun t ↦ integral_add_right_eq_self g (t • v)
      have h2 := hderiv.2
      rw [hconst] at h2
      simpa using (hasDerivAt_const (0 : ℝ) (∫ x, g x)).unique h2 |>.symm
    · by_cases hx : x + t • v ∈ tsupport g
      · have hxK : x ∈ K' := by
          refine Metric.mem_cthickening_of_dist_le x (x + t • v) ‖v‖ (tsupport g) hx ?_
          rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul]
          have : ‖t‖ ≤ 1 := by
            have := Metric.mem_ball.1 ht
            rw [dist_zero_right] at this
            exact this.le
          calc ‖t‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right this (norm_nonneg v)
            _ = ‖v‖ := one_mul _
        rw [indicator_of_mem hxK]
        exact ((fderiv ℝ g (x + t • v)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg v))
      · rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ mul_nonneg hC0 (norm_nonneg v)) x
    · have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      exact ((hg.differentiable one_ne_zero (x + t • v)).hasFDerivAt).comp_hasDerivAt t h1
  have hzero : ∫ x, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x = 0 := by
    simp_rw [hdiv]
    rw [integral_finsetSum _ fun i _ ↦ hterm i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h := (innerSL ℝ (b i)).integral_comp_comm (hDg (b i))
    simp only [innerSL_apply_apply] at h
    rw [h, hDzero, inner_zero_right]
  have hU0 : ∫ x in U, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hzero]
    intro x hx
    by_contra h
    exact hx (hgU (DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.support_euclideanDivergence_subset g h))
  have hsplit := integral_inter_add_sdiff₀ (s := U) hE hint.integrableOn
  rw [inter_comm, hGG g hg hgc hgU, hU0] at hsplit
  have hneg : ∫ x, inner ℝ (g x) ((-ν) x) ∂μ = -∫ x, inner ℝ (g x) (ν x) ∂μ := by
    simp only [Pi.neg_apply, inner_neg_right, integral_neg]
  rw [inter_eq_left.2 sdiff_subset, hneg]
  linarith
private theorem density_estimates : ∀ (n : ℕ) (U E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))), IsOpen U → NullMeasurableSet E volume → IsGaussGreenPair U E μ ν → ∀ (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ reducedBoundary U μ ν), ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ Metric.ball x ρ₁ ⊆ U ∧ ∃ C c : ℝ, 0 < c ∧ (∀ ρ ∈ Ioo 0 ρ₁, μ (Metric.ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ n) ∧ ENNReal.ofReal (c * ρ ^ (n + 1)) ≤ volume (E ∩ Metric.ball x ρ) ∧ ENNReal.ofReal (c * ρ ^ (n + 1)) ≤ volume (Metric.ball x ρ \ E)) ∧ Tendsto (fun ρ : ℝ ↦ (ρ ^ n)⁻¹ * ∫ y in Metric.ball x ρ, ‖ν y - reducedNormal U μ ν x hx‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  intro n U E μ ν hU hE hpair x hx
  obtain ⟨he, ⟨ρ₀, hρ₀, hball, hhalf⟩, hexcess⟩ :=
    normalAverage_bounds (n + 1) U μ ν hU hpair.2.1 hpair.2.2.1
      hpair.2.2.2.1 x hx
  have hmass := ball_mass_le n U E μ ν hU hE hpair x
    (reducedNormal U μ ν x hx) ρ₀ he.le hball fun ρ hρ ↦ (hhalf ρ hρ).2
  obtain ⟨c, hc, hvol⟩ := IsGaussGreenPair.ball_volume_ge_of_half_average n
  have hlowE := hvol U E μ ν hU hE hpair x (reducedNormal U μ ν x hx) ρ₀ he.le hball hhalf
  have hlowC := hvol U (U \ E) μ (-ν) hU (hU.measurableSet.nullMeasurableSet.diff hE)
    (IsGaussGreenPair.compl (n + 1) U E μ ν hU hE hpair) x
    (-reducedNormal U μ ν x hx) ρ₀ (by rw [norm_neg]; exact he.le) hball fun ρ hρ ↦ by
      simpa only [Pi.neg_apply, inner_neg_neg] using hhalf ρ hρ
  refine ⟨ρ₀, hρ₀, hball, 2 * (n + 1) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal, c, hc,
    fun ρ hρ ↦ ⟨hmass ρ hρ, hlowE ρ hρ, ?_⟩, hexcess n _ ρ₀ hρ₀ hmass⟩
  have hsub : Metric.ball x ρ ⊆ U := (Metric.ball_subset_ball hρ.2.le).trans hball
  rw [← inter_eq_right.2 hsub, ← sdiff_inter_right_comm]
  exact hlowC ρ hρ
private theorem abs_indicator_one_sub_indicator_one {E : Type*} [MeasurableSpace E]
    (A F : Set E) (y : E) :
    |A.indicator (1 : E → ℝ) y - F.indicator (1 : E → ℝ) y| =
      (symmDiff A F).indicator (fun _ ↦ (1 : ℝ)) y := by
  by_cases hA : y ∈ A <;> by_cases hF : y ∈ F <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_symmDiff, hA, hF]
private theorem volume_symmDiff_eq_integral : ∀ (N : ℕ) (A F : Set (EuclideanSpace ℝ (Fin N))) (R : ℝ), NullMeasurableSet A volume → NullMeasurableSet F volume → volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ symmDiff A F) = ENNReal.ofReal (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, |A.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) y - F.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) y|) := by
  intro N A F R hA hF
  have h1 : ∀ y, |A.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) y - F.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) y| =
      (symmDiff A F).indicator (fun _ ↦ (1 : ℝ)) y := by
    intro y
    exact abs_indicator_one_sub_indicator_one A F y
  simp_rw [h1]
  have hS : NullMeasurableSet (symmDiff A F) (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) :=
    (hA.symmDiff hF).mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hfin : volume (symmDiff A F ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) ≠ ∞ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  rw [integral_indicator₀ hS, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply' measurableSet_ball, ENNReal.ofReal_toReal hfin, Set.inter_comm]
private theorem integral_indicator_shift_mul : ∀ (N : ℕ) (F : Set (EuclideanSpace ℝ (Fin N))) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) (h : EuclideanSpace ℝ (Fin N)), NullMeasurableSet F volume → Integrable ψ volume → ∫ y, (F.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) (y + h) - F.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) y) * ψ y = ∫ z in F, (ψ (z - h) - ψ z) := by
  intro N F ψ h hF hψ
  have hψh : Integrable (fun z ↦ ψ (z - h)) volume := hψ.comp_sub_right h
  have hG : Integrable (fun y ↦ F.indicator (fun z ↦ ψ (z - h)) (y + h)) volume :=
    (hψh.indicator₀ hF).comp_add_right h
  have hH : Integrable (F.indicator ψ) volume := hψ.indicator₀ hF
  have hpt : ∀ y, (F.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) (y + h) - F.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) y) * ψ y =
      F.indicator (fun z ↦ ψ (z - h)) (y + h) - F.indicator ψ y := by
    intro y
    by_cases hy₁ : y + h ∈ F <;> by_cases hy₂ : y ∈ F <;> simp [hy₁, hy₂]
  calc ∫ y, (F.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) (y + h) - F.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) y) * ψ y
      = ∫ y, (F.indicator (fun z ↦ ψ (z - h)) (y + h) - F.indicator ψ y) :=
        integral_congr_ae (Eventually.of_forall hpt)
    _ = (∫ y, F.indicator (fun z ↦ ψ (z - h)) (y + h)) - ∫ y, F.indicator ψ y :=
        integral_sub hG hH
    _ = (∫ z in F, ψ (z - h)) - ∫ z in F, ψ z := by
        rw [integral_add_right_eq_self (F.indicator fun z ↦ ψ (z - h)) h,
          integral_indicator₀ hF, integral_indicator₀ hF]
    _ = ∫ z in F, (ψ (z - h) - ψ z) :=
        (integral_sub hψh.integrableOn hψ.integrableOn).symm
private theorem setIntegral_shift_sub_ftc : ∀ (N : ℕ) (F : Set (EuclideanSpace ℝ (Fin N))) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) (h : EuclideanSpace ℝ (Fin N)), ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∫ z in F, (ψ (z - h) - ψ z) = -∫ t in (0 : ℝ)..1, ∫ z in F, fderiv ℝ ψ (z - t • h) h := by
  intro N F ψ h hψ hψs
  have hdiff : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have hcont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  set f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun z t ↦ fderiv ℝ ψ (z - t • h) h
  have hfc : Continuous (Function.uncurry f) :=
    (hcont.comp (continuous_fst.sub (continuous_snd.smul continuous_const))).clm_apply
      continuous_const
  have hftc : ∀ z, ψ (z - h) - ψ z = -∫ t in (0 : ℝ)..1, f z t := by
    intro z
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ ψ (z - t • h)) (-(f z t)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ ↦ z - t • h) (-h) t := by
        simpa using ((hasDerivAt_id t).smul_const h).const_sub z
      have h2 : HasDerivAt (fun t : ℝ ↦ ψ (z - t • h)) (fderiv ℝ ψ (z - t • h) (-h)) t :=
        (hdiff (z - t • h)).hasFDerivAt.comp_hasDerivAt t h1
      simpa [f, map_neg] using h2
    have hint : IntervalIntegrable (fun t ↦ -(f z t)) volume 0 1 :=
      ((hfc.comp (continuous_const.prodMk continuous_id)).neg).intervalIntegrable 0 1
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [one_smul, zero_smul, sub_zero, intervalIntegral.integral_neg] at this
    linarith
  rw [integral_congr_ae (Eventually.of_forall hftc), integral_neg]
  congr 1
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_integral_swap
  set K : Set (EuclideanSpace ℝ (Fin N)) := (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ p.1 + p.2 • h) '' (tsupport ψ ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := (hψs.isCompact.prod isCompact_Icc).image (by fun_prop)
  rw [Measure.prod_restrict]
  have h1 : IntegrableOn (Function.uncurry f) (K ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) :=
    hfc.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)
  have h2 : IntegrableOn (Function.uncurry f) (univ ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) := by
    refine h1.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc) ?_
    rintro ⟨z, t⟩ ⟨⟨-, ht⟩, hnot⟩
    simp only [Function.uncurry_apply_pair, f]
    by_contra hne
    apply hnot
    refine ⟨?_, ht⟩
    have hmem : z - t • h ∈ tsupport ψ := by
      by_contra hns
      apply hne
      rw [fderiv_of_notMem_tsupport ℝ hns]
      simp
    exact ⟨(z - t • h, t), ⟨hmem, ht⟩, by simp⟩
  exact h2.mono_set (prod_mono (subset_univ _) Ioc_subset_Icc_self)
private theorem abs_setIntegral_fderiv_le : ∀ (N : ℕ) (F : Set (EuclideanSpace ℝ (Fin N)))
    (R C : ℝ), (∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 g → HasCompactSupport g →
      tsupport g ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R + 1) → (∀ y, ‖g y‖ ≤ 1) →
      ∫ y in F, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g y ≤ C) →
    ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R → (∀ y, |ψ y| ≤ 1) →
      ∀ a h : EuclideanSpace ℝ (Fin N), ‖a‖ ≤ 1 → |∫ z in F, fderiv ℝ ψ (z - a) h| ≤ C * ‖h‖ := by
  intro N F R C hdiv ψ hψ hψs hψsub hψ1 a h ha
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hdiff : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  set I := ∫ z in F, fderiv ℝ ψ (z - a) h with hI
  have hTs : HasCompactSupport (fun y ↦ ψ (y - a)) := by
    simpa [Function.comp_def] using hψs.comp_homeomorph (Homeomorph.subRight a)
  have hTsub : tsupport (fun y ↦ ψ (y - a)) ⊆ Metric.ball 0 (R + 1) := by
    intro y hy
    have hy' : y - a ∈ tsupport ψ := by
      have := tsupport_comp_eq_preimage ψ (Homeomorph.subRight a)
      have hy2 : y ∈ tsupport (ψ ∘ (Homeomorph.subRight a)) := by
        simpa [Function.comp_def] using hy
      rw [this] at hy2
      simpa using hy2
    have h1 := hψsub hy'
    rw [mem_ball_zero_iff] at h1 ⊢
    calc ‖y‖ = ‖(y - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - a‖ + ‖a‖ := norm_add_le _ _
      _ < R + 1 := by linarith
  have key : ∀ c : ℝ, |c| = ‖h‖⁻¹ → c * I ≤ C := by
    intro c hc
    set G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun y ↦ (c * ψ (y - a)) • h with hG
    have hGc : ContDiff ℝ 1 G :=
      (contDiff_const.mul (hψ.comp (contDiff_id.sub contDiff_const))).smul contDiff_const
    have hGsupp : tsupport G ⊆ tsupport (fun y ↦ ψ (y - a)) := by
      refine (tsupport_smul_subset_left _ _).trans ?_
      exact tsupport_mul_subset_right
    have hGcs : HasCompactSupport G :=
      hTs.of_isClosed_subset (isClosed_tsupport _) hGsupp
    have hGb : ∀ y, ‖G y‖ ≤ 1 := by
      intro y
      simp only [hG, norm_smul, Real.norm_eq_abs, abs_mul, hc]
      calc ‖h‖⁻¹ * |ψ (y - a)| * ‖h‖ = |ψ (y - a)| := by field_simp
        _ ≤ 1 := hψ1 _
    have hdivG : ∀ z, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence G z
        = c * fderiv ℝ ψ (z - a) h := by
      intro z
      have hd : DifferentiableAt ℝ (fun y ↦ c * ψ (y - a)) z :=
        (differentiableAt_const _).mul ((hdiff _).comp z (differentiableAt_id.sub_const a))
      simp only [DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence, hG]
      rw [fderiv_smul_const hd]
      have : ((fderiv ℝ (fun y ↦ c * ψ (y - a)) z).smulRight h : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).toLinearMap
          = (fderiv ℝ (fun y ↦ c * ψ (y - a)) z).toLinearMap.smulRight h := by
        ext v; simp
      rw [this, LinearMap.trace_smulRight]
      have hd' : DifferentiableAt ℝ (fun y ↦ ψ (y - a)) z :=
        (hdiff (z - a)).comp z (differentiableAt_id.sub_const a)
      rw [ContinuousLinearMap.coe_coe, fderiv_const_mul hd' c, fderiv_comp_sub]
      simp
    have := hdiv G hGc hGcs (hGsupp.trans hTsub) hGb
    simpa [hdivG, integral_const_mul] using this
  have k1 := key ‖h‖⁻¹ (abs_of_pos (inv_pos.mpr hpos))
  have k2 := key (-‖h‖⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.mpr hpos)])
  have e1 : I ≤ C * ‖h‖ := by
    have := mul_le_mul_of_nonneg_left k1 hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
    linarith
  have e2 : -I ≤ C * ‖h‖ := by
    have := mul_le_mul_of_nonneg_left k2 hpos.le
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hpos.ne', neg_one_mul] at this
    linarith
  exact abs_le.mpr ⟨by linarith, e1⟩
private theorem exists_admissible_ae_tendsto : ∀ (N : ℕ) (R : ℝ)
    (s : EuclideanSpace ℝ (Fin N) → ℝ), 0 < R → AEStronglyMeasurable s volume → (∀ y, |s y| ≤ 1) →
    (∀ y, y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R → s y = 0) →
    ∃ ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ, (∀ j, ContDiff ℝ 1 (ψ j)) ∧ (∀ j, HasCompactSupport (ψ j)) ∧
      (∀ j, tsupport (ψ j) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) ∧ (∀ j y, |ψ j y| ≤ 1) ∧
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), Tendsto (fun j ↦ ψ j y) atTop (𝓝 (s y)) := by
  intro N R s hR hs_meas hs_le hs_zero
  have hs_int : Integrable s volume := by
    refine Integrable.mono' (g := (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R).indicator fun _ ↦ (1 : ℝ))
      ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne))
      hs_meas (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
    · simpa [indicator_of_mem hy, Real.norm_eq_abs] using hs_le y
    · simp [indicator_of_notMem hy, hs_zero y hy]
  obtain ⟨δ, hδ_pos, hδ_lim⟩ : ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Tendsto δ atTop (𝓝 0) :=
    ⟨fun j ↦ R / 4 * (1 / ((j : ℝ) + 1)), fun j ↦ by positivity,
      by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R / 4)⟩
  obtain ⟨ρ, hρ_cd, hρ_cs, hρ_nn, hρ_int, hρ_supp, hρ_le⟩ : ∃ ρ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ j, ContDiff ℝ 1 (ρ j)) ∧ (∀ j, HasCompactSupport (ρ j)) ∧ (∀ j y, 0 ≤ ρ j y) ∧
      (∀ j, ∫ y, ρ j y = 1) ∧ (∀ j, Function.support (ρ j) ⊆ Metric.ball 0 (δ j)) ∧
      ∀ j y, ρ j y ≤ 2 ^ finrank ℝ (EuclideanSpace ℝ (Fin N)) / volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (δ j)) := by
    let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := fun j ↦
      ⟨δ j / 2, δ j, half_pos (hδ_pos j), half_lt_self (hδ_pos j)⟩
    have hφ_int : ∀ j, Integrable (φ j) volume := fun j ↦
      (φ j).continuous.integrable_of_hasCompactSupport (φ j).hasCompactSupport
    have hφ_ge : ∀ j, volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (δ j / 2)) ≤ ∫ y, φ j y := by
      intro j
      calc volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (δ j / 2))
          = ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (δ j / 2), (1 : ℝ) := by simp
        _ = ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (δ j / 2), φ j y :=
          setIntegral_congr_fun measurableSet_closedBall
            fun y hy ↦ ((φ j).one_of_mem_closedBall hy).symm
        _ ≤ ∫ y, φ j y :=
          setIntegral_le_integral (hφ_int j) (Eventually.of_forall fun y ↦ (φ j).nonneg)
    have hball : ∀ j, 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (δ j / 2)) := fun j ↦
      ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ (half_pos (hδ_pos j))).ne'
        measure_closedBall_lt_top.ne
    have hI : ∀ j, 0 < ∫ y, φ j y := fun j ↦ (hball j).trans_le (hφ_ge j)
    have hscale : ∀ j, volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (δ j)) =
        2 ^ finrank ℝ (EuclideanSpace ℝ (Fin N)) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (δ j / 2)) := by
      intro j
      have h := Measure.addHaar_closedBall_mul (volume : Measure (EuclideanSpace ℝ (Fin N))) 0 zero_le_two
        (half_pos (hδ_pos j)).le
      rw [show (2 : ℝ) * (δ j / 2) = δ j by ring] at h
      rw [measureReal_def, measureReal_def, h, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
    refine ⟨fun j y ↦ (∫ y, φ j y)⁻¹ * φ j y, fun j ↦ contDiff_const.mul (φ j).contDiff,
      fun j ↦ (φ j).hasCompactSupport.mul_left,
      fun j y ↦ mul_nonneg (inv_nonneg.2 (hI j).le) (φ j).nonneg, fun j ↦ ?_, fun j y hy ↦ ?_,
      fun j y ↦ ?_⟩
    · change ∫ y, (∫ y, φ j y)⁻¹ * φ j y = 1
      rw [integral_const_mul, inv_mul_cancel₀ (hI j).ne']
    · have hy' : φ j y ≠ 0 := right_ne_zero_of_mul hy
      rw [← Function.mem_support, (φ j).support_eq] at hy'
      exact hy'
    · change (∫ y, φ j y)⁻¹ * φ j y ≤ _
      calc (∫ y, φ j y)⁻¹ * φ j y ≤ (∫ y, φ j y)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (φ j).le_one (inv_nonneg.2 (hI j).le)
        _ ≤ (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (δ j / 2)))⁻¹ := by
            rw [mul_one]; exact inv_anti₀ (hball j) (hφ_ge j)
        _ = 2 ^ finrank ℝ (EuclideanSpace ℝ (Fin N)) / volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (δ j)) := by
            rw [hscale j]; field_simp
  obtain ⟨sj, hsj_int, hsj_le, hsj_supp, hsj_eq⟩ : ∃ sj : ℕ → EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ j, Integrable (sj j) volume) ∧ (∀ j y, |sj j y| ≤ 1) ∧
      (∀ j, Function.support (sj j) ⊆ Metric.ball 0 (R - 2 * δ j)) ∧
      ∀ j y, y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R - 2 * δ j) → sj j y = s y := by
    refine ⟨fun j ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R - 2 * δ j)).indicator s,
      fun j ↦ hs_int.indicator measurableSet_ball, fun j y ↦ ?_,
      fun j ↦ support_indicator_subset, fun j y hy ↦ indicator_of_mem hy s⟩
    change |(Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R - 2 * δ j)).indicator s y| ≤ 1
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R - 2 * δ j)
    · rw [indicator_of_mem hy]; exact hs_le y
    · rw [indicator_of_notMem hy, abs_zero]; exact zero_le_one
  have hψ_supp : ∀ j, Function.support (convolution (ρ j) (sj j)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume) ⊆ Metric.closedBall 0 (R - δ j) := by
    intro j x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 (support_convolution_subset _ hx)
    have ha' := mem_ball_zero_iff.1 (hρ_supp j ha)
    have hb' := mem_ball_zero_iff.1 (hsj_supp j hb)
    rw [mem_closedBall_zero_iff]
    linarith [norm_add_le a b]
  have hψ_tsupp : ∀ j, tsupport (convolution (ρ j) (sj j)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume) ⊆ Metric.closedBall 0 (R - δ j) :=
    fun j ↦ closure_minimal (hψ_supp j) Metric.isClosed_closedBall
  have hball_sub : ∀ j, Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R - δ j) ⊆ Metric.ball 0 R :=
    fun j ↦ Metric.closedBall_subset_ball (by linarith [hδ_pos j])
  have hconv : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      Tendsto (fun j ↦ convolution (ρ j) s (ContinuousLinearMap.lsmul ℝ ℝ) volume x) atTop
        (𝓝 (s x)) := by
    have hδ' : Tendsto δ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hδ_lim, Eventually.of_forall hδ_pos⟩
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume
      hs_int.locallyIntegrable 1] with x hx
    have hav := hx (fun _ ↦ x) δ hδ' (Eventually.of_forall fun j ↦
      Metric.mem_closedBall_self (by linarith [hδ_pos j]))
    simp only [convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
    refine tendsto_integral_smul_of_tendsto_average_norm_sub
      (a := fun j ↦ Metric.closedBall x (δ j)) (g := fun j y ↦ ρ j (x - y))
      (2 ^ finrank ℝ (EuclideanSpace ℝ (Fin N))) hav (Eventually.of_forall fun j ↦ hs_int.integrableOn)
      (tendsto_const_nhds.congr fun j ↦ ?_) (Eventually.of_forall fun j y hy ↦ ?_)
      (Eventually.of_forall fun j y ↦ ?_)
    · rw [integral_sub_left_eq_self (ρ j) volume x, hρ_int j]
    · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact (mem_ball_zero_iff.1 (hρ_supp j hy)).le
    · show |ρ j (x - y)| ≤ 2 ^ finrank ℝ (EuclideanSpace ℝ (Fin N)) / volume.real (Metric.closedBall x (δ j))
      rw [abs_of_nonneg (hρ_nn j _), Measure.addHaar_real_closedBall_center]
      exact hρ_le j (x - y)
  refine ⟨fun j ↦ convolution (ρ j) (sj j) (ContinuousLinearMap.lsmul ℝ ℝ) volume,
    fun j ↦ (hρ_cs j).contDiff_convolution_left _ (hρ_cd j) (hsj_int j).locallyIntegrable,
    fun j ↦ HasCompactSupport.intro (isCompact_closedBall 0 (R - δ j))
      fun x hx ↦ Function.notMem_support.1 fun h ↦ hx (hψ_supp j h),
    fun j ↦ (hψ_tsupp j).trans (hball_sub j), fun j y ↦ ?_, ?_⟩
  · have h := dist_convolution_le (μ := volume) (x₀ := y) (z₀ := (0 : ℝ)) zero_le_one
      (hρ_supp j) (hρ_nn j) (hρ_int j) (hsj_int j).aestronglyMeasurable
      fun x _ ↦ by rw [Real.dist_0_eq_abs]; exact hsj_le j x
    rwa [Real.dist_0_eq_abs] at h
  · filter_upwards [hconv] with x hx
    by_cases hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
    · have hx' := mem_ball_zero_iff.1 hxB
      have hη : 0 < (R - ‖x‖) / 3 := by linarith
      refine hx.congr' ?_
      filter_upwards [hδ_lim.eventually (gt_mem_nhds hη)] with j hj
      show convolution (ρ j) s _ volume x = convolution (ρ j) (sj j) _ volume x
      rw [convolution_def, convolution_def]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      change ContinuousLinearMap.lsmul ℝ ℝ (ρ j t) (s (x - t)) =
        ContinuousLinearMap.lsmul ℝ ℝ (ρ j t) (sj j (x - t))
      by_cases ht : ρ j t = 0
      · simp [ht]
      · have ht' := mem_ball_zero_iff.1 (hρ_supp j ht)
        rw [hsj_eq j (x - t) (mem_ball_zero_iff.2 (by linarith [norm_sub_le x t]))]
    · rw [hs_zero x hxB]
      refine tendsto_const_nhds.congr fun j ↦ ?_
      show 0 = convolution (ρ j) (sj j) _ volume x
      by_contra h
      exact hxB ((hψ_supp j).trans (hball_sub j) (Ne.symm h))
private theorem tendsto_integral_mul : ∀ (N : ℕ) (w s : EuclideanSpace ℝ (Fin N) → ℝ) (R : ℝ)
    (ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ), IntegrableOn w (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) volume →
    (∀ j, AEStronglyMeasurable (ψ j) volume) → (∀ j y, |ψ j y| ≤ 1) →
    (∀ j y, y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R → ψ j y = 0) →
    (∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), Tendsto (fun j ↦ ψ j y) atTop (𝓝 (s y))) →
    Tendsto (fun j ↦ ∫ y, w y * ψ j y) atTop (𝓝 (∫ y, w y * s y)) := by
  intro N w s R ψ hw hψm hψ1 hψ0 hlim
  have hB : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) := Metric.isOpen_ball.measurableSet
  have hind : ∀ j, (fun y ↦ w y * ψ j y) = (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R).indicator
      fun y ↦ w y * ψ j y := fun j ↦ funext fun y ↦ by
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, hψ0 j y hy, mul_zero]
  refine tendsto_integral_of_dominated_convergence ((Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R).indicator
      fun y ↦ ‖w y‖) (fun j ↦ ?_) ((integrable_indicator_iff hB).2 hw.norm)
      (fun j ↦ ae_of_all _ fun y ↦ ?_) ?_
  · rw [hind j, aestronglyMeasurable_indicator_iff hB]
    exact hw.aestronglyMeasurable.mul (hψm j).restrict
  · by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
    · rw [indicator_of_mem hy, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((Real.norm_eq_abs _).trans_le (hψ1 j y))
    · rw [indicator_of_notMem hy, hψ0 j y hy, mul_zero, norm_zero]
  · filter_upwards [hlim] with y hy
    exact hy.const_mul (w y)
private theorem ball_integral_abs_le_of_test_bound : ∀ (N : ℕ) (w : EuclideanSpace ℝ (Fin N) → ℝ)
    (R M : ℝ), IntegrableOn w (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) volume →
    (∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R → (∀ y, |ψ y| ≤ 1) → ∫ y, w y * ψ y ≤ M) →
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, |w y| ≤ M := by
  intro N w R M hw hM
  rcases le_or_gt R 0 with hR | hR
  · rw [Metric.ball_eq_empty.2 hR, setIntegral_empty]
    simpa using hM 0 contDiff_const HasCompactSupport.zero (by simp) (by simp)
  obtain ⟨s, hs⟩ : ∃ s : EuclideanSpace ℝ (Fin N) → ℝ,
      s = (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R).indicator fun y ↦ if 0 ≤ w y then 1 else -1 := ⟨_, rfl⟩
  have hs_meas : AEStronglyMeasurable s volume := by
    rw [hs, aestronglyMeasurable_indicator_iff measurableSet_ball]
    exact ((Measurable.ite measurableSet_Ici measurable_const measurable_const).comp_aemeasurable
      hw.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hs_le : ∀ y, |s y| ≤ 1 := by
    intro y
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
    · rw [hs, indicator_of_mem hy]
      split_ifs <;> simp
    · simp [hs, indicator_of_notMem hy]
  have hs_zero : ∀ y, y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R → s y = 0 := fun y hy ↦ by
    rw [hs, indicator_of_notMem hy]
  have hws : ∫ y, w y * s y = ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, |w y| := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    funext y
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
    · rw [hs, indicator_of_mem hy, indicator_of_mem hy]
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.1 h)]
    · rw [hs, indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  obtain ⟨ψ, hψ, hψc, hψt, hψb, hψs⟩ :=
    exists_admissible_ae_tendsto N R s hR hs_meas hs_le hs_zero
  have hlim := tendsto_integral_mul N w s R ψ hw
    (fun j ↦ (hψ j).continuous.aestronglyMeasurable) hψb
    (fun j y hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hy (hψt j h)) hψs
  rw [hws] at hlim
  exact le_of_tendsto' hlim fun j ↦ hM (ψ j) (hψ j) (hψc j) (hψt j) (hψb j)
private theorem translation_estimate : ∀ (N : ℕ) (F : Set (EuclideanSpace ℝ (Fin N))) (R C : ℝ), NullMeasurableSet F volume → (∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R + 1) → (∀ y, ‖g y‖ ≤ 1) → ∫ y in F, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g y ≤ C) → ∀ h : EuclideanSpace ℝ (Fin N), ‖h‖ ≤ 1 → volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ symmDiff ((fun y ↦ y + h) ⁻¹' F) F) ≤ ENNReal.ofReal (C * ‖h‖) := by
  intro N F R C hF hdiv h hh
  have hA : NullMeasurableSet ((fun y ↦ y + h) ⁻¹' F) volume :=
    hF.preimage (measurePreserving_add_right volume h).quasiMeasurePreserving
  rw [volume_symmDiff_eq_integral N _ F R hA hF]
  apply ENNReal.ofReal_le_ofReal
  have hw : ∀ y, ((fun y ↦ y + h) ⁻¹' F).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) y
      = F.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) (y + h) := fun y ↦ rfl
  simp only [hw]
  apply ball_integral_abs_le_of_test_bound N
    (fun y ↦ F.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) (y + h) - F.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) y) R (C * ‖h‖)
  · refine Measure.integrableOn_of_bounded (M := 1) measure_ball_lt_top.ne ?_ ?_
    · have h1 : AEStronglyMeasurable (fun y ↦ F.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) (y + h)) volume :=
        (aestronglyMeasurable_const (b := (1 : ℝ))).indicator₀ hA
      have h2 : AEStronglyMeasurable (fun y ↦ F.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) y) volume :=
        (aestronglyMeasurable_const (b := (1 : ℝ))).indicator₀ hF
      exact h1.sub h2
    · refine Eventually.of_forall fun y ↦ ?_
      by_cases h1 : y + h ∈ F <;> by_cases h2 : y ∈ F <;> simp [h1, h2]
  · intro ψ hψ hψs hψsub hψ1
    rw [integral_indicator_shift_mul N F ψ h hF
        (hψ.continuous.integrable_of_hasCompactSupport hψs),
      setIntegral_shift_sub_ftc N F ψ h hψ hψs]
    have hb : ‖∫ t in (0 : ℝ)..1, ∫ z in F, fderiv ℝ ψ (z - t • h) h‖ ≤ C * ‖h‖ * |1 - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Real.norm_eq_abs]
      apply abs_setIntegral_fderiv_le N F R C hdiv ψ hψ hψs hψsub
        hψ1 (t • h) h
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      nlinarith [ht.2, norm_nonneg h]
    rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hb
    linarith [neg_le_abs (∫ t in (0 : ℝ)..1, ∫ z in F, fderiv ℝ ψ (z - t • h) h)]
private theorem mollifier_l1_error : ∀ (N : ℕ) (F : Set (EuclideanSpace ℝ (Fin N))) (ρ : EuclideanSpace ℝ (Fin N) → ℝ) (σ R C : ℝ), NullMeasurableSet F volume → Continuous ρ → HasCompactSupport ρ → (∀ y, 0 ≤ ρ y) → ∫ y, ρ y = 1 → Function.support ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) σ → 0 ≤ C → (∀ h : EuclideanSpace ℝ (Fin N), ‖h‖ ≤ σ → volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ symmDiff ((fun y ↦ y + h) ⁻¹' F) F) ≤ ENNReal.ofReal (C * ‖h‖)) → ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, ENNReal.ofReal |(∫ z in F, ρ (y - z)) - F.indicator (fun _ ↦ (1 : ℝ)) y| ≤ ENNReal.ofReal (σ * C) := by
  intro N F ρ σ R C hF hρc hρs hρ0 hρ1 hsupp hC htr
  have hρi : Integrable ρ := hρc.integrable_of_hasCompactSupport hρs
  have hρm : Measurable ρ := hρc.measurable
  set F' := toMeasurable volume F
  have hF'm : MeasurableSet F' := measurableSet_toMeasurable _ _
  have hae : F' =ᵐ[volume] F := hF.toMeasurable_ae_eq
  have hind : F'.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume] F.indicator (fun _ ↦ (1 : ℝ)) :=
    indicator_ae_eq_of_ae_eq_set hae
  have htr' : ∀ h : EuclideanSpace ℝ (Fin N), ‖h‖ ≤ σ → volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩
      symmDiff ((fun y ↦ y + h) ⁻¹' F') F') ≤ ENNReal.ofReal (C * ‖h‖) := by
    intro h hh
    have hpre : (fun y ↦ y + h) ⁻¹' F' =ᵐ[volume] (fun y ↦ y + h) ⁻¹' F :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.preimage_ae_eq hae
    rw [measure_congr (ae_eq_set_inter (EventuallyEq.refl _ _) (ae_eq_set_symmDiff hpre hae))]
    exact htr h hh
  have hcongr : ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
      ENNReal.ofReal |(∫ z in F, ρ (y - z)) - F.indicator (fun _ ↦ (1 : ℝ)) y| =
      ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        ENNReal.ofReal |(∫ z in F', ρ (y - z)) - F'.indicator (fun _ ↦ (1 : ℝ)) y| := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hind] with y hy
    rw [setIntegral_congr_set hae, hy]
  rw [hcongr]
  clear_value F'
  clear hcongr htr hind hae hF
  set χ : EuclideanSpace ℝ (Fin N) → ℝ := F'.indicator (fun _ ↦ (1 : ℝ)) with hχ
  set B := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R with hB
  have hχm : Measurable χ := measurable_const.indicator hF'm
  have hχb : ∀ x, |χ x| ≤ 1 := by
    intro x; by_cases hx : x ∈ F' <;> simp [hχ, hx]
  have hχd : ∀ x x', |χ x - χ x'| ≤ 1 := by
    intro x x'; by_cases hx : x ∈ F' <;> by_cases hx' : x' ∈ F' <;> simp [hχ, hx, hx']
  have hpt : ∀ y, ENNReal.ofReal |(∫ z in F', ρ (y - z)) - χ y| ≤
      ∫⁻ h, ENNReal.ofReal (ρ h) * ENNReal.ofReal |χ (y - h) - χ y| := by
    intro y
    have h1 : (∫ z in F', ρ (y - z)) = ∫ h, ρ h * χ (y - h) := by
      rw [← integral_indicator hF'm]
      have : (fun z ↦ F'.indicator (fun z ↦ ρ (y - z)) z) =
          fun z ↦ (fun h ↦ ρ h * χ (y - h)) (y - z) := by
        ext z
        by_cases hz : z ∈ F' <;> simp [hχ, hz]
      rw [this, integral_sub_left_eq_self (fun h ↦ ρ h * χ (y - h)) volume y]
    have hint1 : Integrable (fun h ↦ ρ h * χ (y - h)) := by
      refine hρi.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun h ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 h)]
      exact mul_le_of_le_one_right (hρ0 h) (hχb _)
    have h3 : (∫ z in F', ρ (y - z)) - χ y = ∫ h, ρ h * (χ (y - h) - χ y) := by
      have e : (fun h ↦ ρ h * (χ (y - h) - χ y)) = fun h ↦ ρ h * χ (y - h) - ρ h * χ y := by
        ext h; ring
      rw [e, integral_sub hint1 (hρi.mul_const _), integral_mul_const, hρ1, one_mul, h1]
    have hint3 : Integrable (fun h ↦ ρ h * |χ (y - h) - χ y|) := by
      refine hρi.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun h ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 h), abs_abs]
      exact mul_le_of_le_one_right (hρ0 h) (hχd _ _)
    rw [h3]
    calc ENNReal.ofReal |∫ h, ρ h * (χ (y - h) - χ y)|
        ≤ ENNReal.ofReal (∫ h, |ρ h * (χ (y - h) - χ y)|) :=
          ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
      _ = ENNReal.ofReal (∫ h, ρ h * |χ (y - h) - χ y|) := by
          congr 2; ext h; rw [abs_mul, abs_of_nonneg (hρ0 h)]
      _ = ∫⁻ h, ENNReal.ofReal (ρ h * |χ (y - h) - χ y|) :=
          ofReal_integral_eq_lintegral_ofReal hint3
            (ae_of_all _ fun h ↦ mul_nonneg (hρ0 h) (abs_nonneg _))
      _ = ∫⁻ h, ENNReal.ofReal (ρ h) * ENNReal.ofReal |χ (y - h) - χ y| := by
          congr 1; ext h; rw [ENNReal.ofReal_mul (hρ0 h)]
  calc ∫⁻ y in B, ENNReal.ofReal |(∫ z in F', ρ (y - z)) - χ y|
      ≤ ∫⁻ y in B, ∫⁻ h, ENNReal.ofReal (ρ h) * ENNReal.ofReal |χ (y - h) - χ y| :=
        lintegral_mono hpt
    _ = ∫⁻ h, ∫⁻ y in B, ENNReal.ofReal (ρ h) * ENNReal.ofReal |χ (y - h) - χ y| := by
        apply lintegral_lintegral_swap
        apply Measurable.aemeasurable
        fun_prop
    _ ≤ ∫⁻ h, ENNReal.ofReal (ρ h) * ENNReal.ofReal (σ * C) := by
        refine lintegral_mono fun h ↦ ?_
        dsimp only
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        by_cases hρh : ρ h = 0
        · simp [hρh]
        · gcongr
          have hnorm : ‖h‖ ≤ σ := by
            have := hsupp hρh
            simpa [Metric.mem_closedBall, dist_zero_right] using this
          have hmeas : MeasurableSet (symmDiff ((fun y ↦ y + -h) ⁻¹' F') F') :=
            (measurable_add_const (-h) hF'm).symmDiff hF'm
          have hset : ∀ y, ENNReal.ofReal |χ (y - h) - χ y| =
              (symmDiff ((fun y ↦ y + -h) ⁻¹' F') F').indicator 1 y := by
            intro y
            by_cases h1 : y - h ∈ F' <;> by_cases h2 : y ∈ F' <;>
              simp [hχ, h1, h2, Set.mem_symmDiff, ← sub_eq_add_neg]
          simp_rw [hset]
          rw [lintegral_indicator_one hmeas, Measure.restrict_apply hmeas, Set.inter_comm]
          calc volume (B ∩ symmDiff ((fun y ↦ y + -h) ⁻¹' F') F')
              ≤ ENNReal.ofReal (C * ‖-h‖) := htr' (-h) (by rwa [norm_neg])
            _ ≤ ENNReal.ofReal (σ * C) := by
              apply ENNReal.ofReal_le_ofReal
              rw [norm_neg, mul_comm]
              exact mul_le_mul_of_nonneg_right hnorm hC
    _ = (∫⁻ h, ENNReal.ofReal (ρ h)) * ENNReal.ofReal (σ * C) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (σ * C) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hρi (ae_of_all _ hρ0), hρ1, ENNReal.ofReal_one,
          one_mul]
private theorem mollifier_setIntegral_continuous : ∀ (N : ℕ) (F : Set (EuclideanSpace ℝ (Fin N))) (ρ : EuclideanSpace ℝ (Fin N) → ℝ), Continuous ρ → HasCompactSupport ρ → Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ ∫ z in F, ρ (y - z)) := by
  intro N F ρ hρ hρc
  have hconv : (fun y : EuclideanSpace ℝ (Fin N) ↦ ∫ z in F, ρ (y - z)) =
      convolution (fun _ ↦ (1 : ℝ)) ρ (ContinuousLinearMap.lsmul ℝ ℝ) (volume.restrict F) := by
    ext y
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, one_smul]
  rw [hconv]
  exact hρc.continuous_convolution_right _ (locallyIntegrable_const 1) hρ
private theorem local_cauchy_of_mollified_cauchy : ∀ (N : ℕ) (F : ℕ → Set (EuclideanSpace ℝ (Fin N))) (ρ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ), (∀ k, NullMeasurableSet (F k) volume) → (∀ m, Continuous (ρ m)) → (∀ m, HasCompactSupport (ρ m)) → (∀ m y, 0 ≤ ρ m y) → (∀ m, ∫ y, ρ m y = 1) → (∀ m, Function.support (ρ m) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / ((m : ℝ) + 1))) → (∀ R : ℕ, ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ h : EuclideanSpace ℝ (Fin N), ‖h‖ ≤ 1 → volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ symmDiff ((fun y ↦ y + h) ⁻¹' F k) (F k)) ≤ ENNReal.ofReal (C * ‖h‖)) → (∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ l ≥ k₀, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) m, |(∫ z in F k, ρ m (y - z)) - ∫ z in F l, ρ m (y - z)| ≤ ε) → ∀ (R : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ l ≥ k₀, volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ symmDiff (F k) (F l)) ≤ ε := by
  intro N F ρ hF hρc hρs hρ0 hρ1 hρsupp htrans hcauchy R ε hε
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact ⟨0, fun _ _ _ _ ↦ le_top⟩
  set e := ε.toReal
  have he : 0 < e := ENNReal.toReal_pos hε.ne' hε_top
  have hεe : ε = ENNReal.ofReal e := (ENNReal.ofReal_toReal hε_top).symm
  obtain ⟨C, k₁, hC⟩ := htrans R
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (4 * C' / e)
  set m := max m₀ R
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hσ_le : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hm_pos]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hσC : 1 / ((m : ℝ) + 1) * C' ≤ e / 4 := by
    have hm₀m : (m₀ : ℝ) ≤ m := by exact_mod_cast le_max_left m₀ R
    have h4 : 4 * C' / e < (m : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ he] at h4
    rw [one_div_mul_eq_div, div_le_iff₀ hm_pos]
    linarith
  have hRm : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) m :=
    Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by exact_mod_cast le_max_right m₀ R))
  set V := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)).toReal with hV_def
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set η := e / (2 * (V + 1)) with hη_def
  have hη : 0 < η := by positivity
  have hηV : η * V ≤ e / 2 := by
    rw [hη_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨k₂, hk₂⟩ := hcauchy m η hη
  refine ⟨max k₁ k₂, fun k hk l hl ↦ ?_⟩
  have herr : ∀ j ≥ k₁, ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
      ENNReal.ofReal |(∫ z in F j, ρ m (y - z)) - (F j).indicator (fun _ ↦ (1 : ℝ)) y| ≤
        ENNReal.ofReal (e / 4) := by
    intro j hj
    refine (mollifier_l1_error N (F j) (ρ m) (1 / ((m : ℝ) + 1)) R C'
      (hF j) (hρc m) (hρs m) (hρ0 m) (hρ1 m) (hρsupp m) hC' fun h hh ↦ ?_).trans
        (ENNReal.ofReal_le_ofReal hσC)
    exact (hC j hj h (hh.trans hσ_le)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h)))
  have hmeas : ∀ j, AEMeasurable (fun y ↦
      ENNReal.ofReal |(∫ z in F j, ρ m (y - z)) - (F j).indicator (fun _ ↦ (1 : ℝ)) y|)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) := by
    intro j
    have hv : AEMeasurable (fun y : EuclideanSpace ℝ (Fin N) ↦ ∫ z in F j, ρ m (y - z)) volume :=
      (mollifier_setIntegral_continuous N (F j) (ρ m) (hρc m)
        (hρs m)).measurable.aemeasurable
    have hχ : AEMeasurable ((F j).indicator (fun _ ↦ (1 : ℝ))) volume :=
      aemeasurable_const.indicator₀ (hF j)
    exact (continuous_abs.measurable.comp_aemeasurable (hv.sub hχ)).ennreal_ofReal.restrict
  have hpt : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, (symmDiff (F k) (F l)).indicator 1 y ≤
      ENNReal.ofReal |(∫ z in F k, ρ m (y - z)) - (F k).indicator (fun _ ↦ (1 : ℝ)) y| +
        ENNReal.ofReal η +
          ENNReal.ofReal |(∫ z in F l, ρ m (y - z)) - (F l).indicator (fun _ ↦ (1 : ℝ)) y| := by
    intro y hy
    have hvkl := hk₂ k (le_of_max_le_right hk) l (le_of_max_le_right hl) y (hRm hy)
    refine Set.indicator_apply_le' (fun hyD ↦ ?_) (fun _ ↦ zero_le)
    have h1 : |(F k).indicator (fun _ ↦ (1 : ℝ)) y - (F l).indicator (fun _ ↦ (1 : ℝ)) y| = 1 := by
      rcases Set.mem_symmDiff.mp hyD with ⟨hk', hl'⟩ | ⟨hl', hk'⟩ <;> simp [hk', hl']
    have h2 : |(F k).indicator (fun _ ↦ (1 : ℝ)) y - (F l).indicator (fun _ ↦ (1 : ℝ)) y| ≤
        |(∫ z in F k, ρ m (y - z)) - (F k).indicator (fun _ ↦ (1 : ℝ)) y| + η +
          |(∫ z in F l, ρ m (y - z)) - (F l).indicator (fun _ ↦ (1 : ℝ)) y| := by
      rw [abs_le] at hvkl ⊢
      constructor <;>
        linarith [le_abs_self ((∫ z in F k, ρ m (y - z)) - (F k).indicator (fun _ ↦ (1 : ℝ)) y),
          neg_abs_le ((∫ z in F k, ρ m (y - z)) - (F k).indicator (fun _ ↦ (1 : ℝ)) y),
          le_abs_self ((∫ z in F l, ρ m (y - z)) - (F l).indicator (fun _ ↦ (1 : ℝ)) y),
          neg_abs_le ((∫ z in F l, ρ m (y - z)) - (F l).indicator (fun _ ↦ (1 : ℝ)) y)]
    rw [h1] at h2
    calc (1 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) y = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (|(∫ z in F k, ρ m (y - z)) - (F k).indicator (fun _ ↦ (1 : ℝ)) y| + η +
            |(∫ z in F l, ρ m (y - z)) - (F l).indicator (fun _ ↦ (1 : ℝ)) y|) :=
          ENNReal.ofReal_le_ofReal h2
      _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)
  have hconst : ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, ENNReal.ofReal η ≤ ENNReal.ofReal (e / 2) := by
    rw [setLIntegral_const, ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume)).ne,
      ← hV_def, ← ENNReal.ofReal_mul hη.le]
    exact ENNReal.ofReal_le_ofReal hηV
  calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ symmDiff (F k) (F l))
      = ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, (symmDiff (F k) (F l)).indicator 1 y := by
        rw [lintegral_indicator_one₀
            (((hF k).symmDiff (hF l)).mono_ac Measure.absolutelyContinuous_restrict),
          Measure.restrict_apply' measurableSet_ball, Set.inter_comm]
    _ ≤ ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
          (ENNReal.ofReal |(∫ z in F k, ρ m (y - z)) - (F k).indicator (fun _ ↦ (1 : ℝ)) y| +
            ENNReal.ofReal η +
              ENNReal.ofReal |(∫ z in F l, ρ m (y - z)) - (F l).indicator (fun _ ↦ (1 : ℝ)) y|) :=
        setLIntegral_mono' measurableSet_ball hpt
    _ = (∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
          ENNReal.ofReal |(∫ z in F k, ρ m (y - z)) - (F k).indicator (fun _ ↦ (1 : ℝ)) y|) +
        (∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, ENNReal.ofReal η) +
          ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
            ENNReal.ofReal |(∫ z in F l, ρ m (y - z)) - (F l).indicator (fun _ ↦ (1 : ℝ)) y| := by
        rw [lintegral_add_right' _ (hmeas l), lintegral_add_right' _ aemeasurable_const]
    _ ≤ ENNReal.ofReal (e / 4) + ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 4) :=
        add_le_add (add_le_add (herr k (le_of_max_le_left hk)) hconst)
          (herr l (le_of_max_le_left hl))
    _ = ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), hεe]
        congr 1
        ring
private theorem diagonal_mollified_uniform_cauchy : ∀ (N : ℕ) (ρ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (F : ℕ → Set (EuclideanSpace ℝ (Fin N))), (∀ m, Continuous (ρ m)) → (∀ m, HasCompactSupport (ρ m)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ l ≥ k₀,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) m,
        |(∫ z in F (φ k), ρ m (y - z)) - ∫ z in F (φ l), ρ m (y - z)| ≤ ε := by
  intro N ρ F hc hs
  have key : ∀ (S : Set (EuclideanSpace ℝ (Fin N))) (c : EuclideanSpace ℝ (Fin N)) (r C : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ), (∀ z, ‖f z‖ ≤ C) →
      (∀ z, f z ≠ 0 → z ∈ Metric.closedBall c r) →
      |∫ z in S, f z| ≤ C * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) r)).toReal := by
    intro S c r C f hfC hfs
    have hC : 0 ≤ C := (norm_nonneg _).trans (hfC 0)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (f := f) (s := Metric.closedBall c r)
      (μ := volume.restrict S) (fun z hz => not_not.1 (mt (hfs z) hz)), ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const
      ((Measure.restrict_apply_le _ _).trans_lt measure_closedBall_lt_top)
      (fun z _ => hfC z)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [Measure.real, ← Measure.addHaar_closedBall_center volume c r]
    exact ENNReal.toReal_mono measure_closedBall_lt_top.ne (Measure.restrict_apply_le _ _)
  have hR : ∀ m, ∃ R : ℝ, ∀ x, ρ m x ≠ 0 → ‖x‖ ≤ R := by
    intro m
    obtain ⟨R, hR⟩ := (hs m).isCompact.isBounded.subset_closedBall 0
    exact ⟨R, fun x hx => by simpa using hR (subset_tsupport _ hx)⟩
  choose R hR using hR
  choose M hM using fun m => (hc m).bounded_above_of_compact_support (hs m)
  have hbd : ∀ (m : ℕ) (S : Set (EuclideanSpace ℝ (Fin N))) (y : EuclideanSpace ℝ (Fin N)),
      |∫ z in S, ρ m (y - z)| ≤ M m * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R m))).toReal := by
    intro m S y
    refine key S y (R m) (M m) (fun z => ρ m (y - z)) (fun z => hM m _) (fun z hz => ?_)
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    exact hR m _ hz
  have hint : ∀ (m : ℕ) (y : EuclideanSpace ℝ (Fin N)) (S : Set (EuclideanSpace ℝ (Fin N))),
      Integrable (fun z => ρ m (y - z)) (volume.restrict S) := fun m y S =>
    (((hc m).integrable_of_hasCompactSupport (hs m)).comp_sub_left y).restrict
  have heq : ∀ (m : ℕ) (η : ℝ), 0 < η → ∃ δ > 0, ∀ (S : Set (EuclideanSpace ℝ (Fin N))) (y y' : EuclideanSpace ℝ (Fin N)), dist y y' < δ →
      |(∫ z in S, ρ m (y - z)) - ∫ z in S, ρ m (y' - z)| ≤ η := by
    intro m η hη
    obtain ⟨V, hV0, hV⟩ : ∃ V, 0 ≤ V ∧
        (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R m + 1))).toReal = V :=
      ⟨_, ENNReal.toReal_nonneg, rfl⟩
    have hV1 : 0 < V + 1 := by linarith
    obtain ⟨δ, hδ, hδρ⟩ := Metric.uniformContinuous_iff.1
      ((hs m).uniformContinuous_of_continuous (hc m)) (η / (V + 1)) (div_pos hη hV1)
    refine ⟨min δ 1, lt_min hδ one_pos, fun S y y' hyy' => ?_⟩
    rw [← integral_sub (hint m y S) (hint m y' S)]
    refine (key S y (R m + 1) (η / (V + 1)) (fun z => ρ m (y - z) - ρ m (y' - z)) (fun z => ?_)
      (fun z hz => ?_)).trans ?_
    · show ‖ρ m (y - z) - ρ m (y' - z)‖ ≤ _
      rw [← dist_eq_norm]
      have hd : dist (y - z) (y' - z) < δ := by
        rw [dist_sub_right]; exact hyy'.trans_le (min_le_left _ _)
      exact (hδρ hd).le
    · have hz' : ρ m (y - z) - ρ m (y' - z) ≠ 0 := hz
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      by_cases h : ρ m (y - z) = 0
      · have h' : ρ m (y' - z) ≠ 0 := fun h' => hz' (by rw [h, h', sub_self])
        have h'' := hR m _ h'
        have hyy1 : ‖y - y'‖ < 1 := by
          rw [← dist_eq_norm]; exact hyy'.trans_le (min_le_right _ _)
        calc ‖y - z‖ = ‖(y - y') + (y' - z)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖y - y'‖ + ‖y' - z‖ := norm_add_le _ _
          _ ≤ R m + 1 := by linarith
      · linarith [hR m _ h]
    · rw [hV]
      calc η / (V + 1) * V ≤ η / (V + 1) * (V + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_pos hη hV1).le
        _ = η := div_mul_cancel₀ _ hV1.ne'
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin N))
  have : Countable D := hDc.to_subtype
  have hK : IsCompact (Set.pi univ fun p : ℕ × D =>
      Icc (-(M p.1 * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R p.1))).toReal))
        (M p.1 * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R p.1))).toReal)) :=
    isCompact_univ_pi fun p => isCompact_Icc
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq
    (x := fun k (p : ℕ × D) => ∫ z in F k, ρ p.1 ((p.2 : EuclideanSpace ℝ (Fin N)) - z))
    fun k => Set.mem_univ_pi.2 fun p => abs_le.1 (hbd p.1 (F k) p.2)
  refine ⟨φ, hφ, fun m ε hε => ?_⟩
  obtain ⟨δ, hδ, hδV⟩ := heq m (ε / 3) (by positivity)
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (m : ℝ)).elim_finite_subcover
    (fun d : D => Metric.ball (d : EuclideanSpace ℝ (Fin N)) δ) (fun _ => Metric.isOpen_ball) fun y _ => by
      obtain ⟨d, hd, hyd⟩ := hDd.exists_dist_lt y hδ
      exact mem_iUnion.2 ⟨⟨d, hd⟩, hyd⟩
  have hev : ∀ᶠ k in atTop, ∀ d ∈ t,
      dist (∫ z in F (φ k), ρ m ((d : EuclideanSpace ℝ (Fin N)) - z)) (a (m, d)) < ε / 6 :=
    (eventually_all_finset t).2 fun d _ =>
      Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 hlim (m, d)) (ε / 6) (by positivity)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  refine ⟨k₀, fun k hk l hl y hy => ?_⟩
  obtain ⟨d, hdt, hyd⟩ := mem_iUnion₂.1 (ht hy)
  have h1 := hδV (F (φ k)) y d hyd
  have h2 := hδV (F (φ l)) y d hyd
  have h3 := hk₀ k hk d hdt
  have h4 := hk₀ l hl d hdt
  rw [Real.dist_eq] at h3 h4
  rw [abs_le] at h1 h2 ⊢
  rw [abs_lt] at h3 h4
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
private theorem limit_of_local_cauchy : ∀ (N : ℕ) (F : ℕ → Set (EuclideanSpace ℝ (Fin N))),
    (∀ k, NullMeasurableSet (F k) volume) →
    (∀ (R : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ l ≥ k₀,
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ symmDiff (F k) (F l)) ≤ ε) →
    ∃ G : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet G ∧ ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
      Tendsto (fun k ↦ volume (K ∩ symmDiff (F k) G)) atTop (𝓝 0) := by
  intro N F hF hC
  choose k₀ hk₀ using fun j : ℕ ↦ hC j ((2 : ℝ≥0∞)⁻¹ ^ j) (ENNReal.pow_pos (by simp) j)
  obtain ⟨n, hn_ge, hn_mono⟩ : ∃ n : ℕ → ℕ, (∀ j, k₀ j ≤ n j) ∧ Monotone n :=
    ⟨fun j ↦ (Finset.range (j + 1)).sup k₀, fun j ↦ Finset.le_sup (Finset.self_mem_range_succ j),
      fun i j hij ↦ Finset.sup_mono (Finset.range_subset_range.2 (Nat.succ_le_succ hij))⟩
  have hstep : ∀ j : ℕ, volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) j ∩ symmDiff (F (n j)) (F (n (j + 1)))) ≤
      (2 : ℝ≥0∞)⁻¹ ^ j := fun j ↦
    hk₀ j _ (hn_ge j) _ ((hn_ge j).trans (hn_mono (Nat.le_succ j)))
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : Set (EuclideanSpace ℝ (Fin N)), G₀ = ⋃ i, ⋂ j ≥ i, F (n j) := ⟨_, rfl⟩
  have hmem : ∀ y, y ∈ G₀ ↔ ∃ i, ∀ j ≥ i, y ∈ F (n j) := fun y ↦ by
    simp only [hG₀, mem_iUnion, mem_iInter]
  have htail : ∀ i, symmDiff (F (n i)) G₀ ⊆
      ⋃ m : ℕ, symmDiff (F (n (i + m))) (F (n (i + m + 1))) := by
    intro i y hy
    by_contra hcon
    simp only [mem_iUnion, not_exists] at hcon
    have hiff : ∀ m, (y ∈ F (n (i + m)) ↔ y ∈ F (n i)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h := hcon m
        rw [mem_symmDiff] at h
        rw [← ih, ← add_assoc]
        tauto
    rw [mem_symmDiff, hmem] at hy
    rcases hy with ⟨hyA, hyG⟩ | ⟨⟨i', hi'⟩, hyA⟩
    · refine hyG ⟨i, fun j hj ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact (hiff m).2 hyA
    · exact hyA ((hiff i').1 (hi' (i + i') (Nat.le_add_left i' i)))
  have hsub : ∀ R i : ℕ, R ≤ i →
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ symmDiff (F (n i)) G₀) ≤ (2 : ℝ≥0∞)⁻¹ ^ i * 2 := by
    intro R i hRi
    calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ symmDiff (F (n i)) G₀)
        ≤ volume (⋃ m : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ↑(i + m) ∩
            symmDiff (F (n (i + m))) (F (n (i + m + 1)))) := by
          refine measure_mono fun y hy ↦ ?_
          obtain ⟨m, hm⟩ := mem_iUnion.1 (htail i hy.2)
          refine mem_iUnion.2 ⟨m, Metric.ball_subset_ball ?_ hy.1, hm⟩
          exact_mod_cast hRi.trans (Nat.le_add_right i m)
      _ ≤ ∑' m : ℕ, volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ↑(i + m) ∩
            symmDiff (F (n (i + m))) (F (n (i + m + 1)))) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (i + m) := ENNReal.tsum_le_tsum fun m ↦ hstep (i + m)
      _ = (2 : ℝ≥0∞)⁻¹ ^ i * 2 := by
          simp_rw [pow_add]
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have hwhole : ∀ R i k : ℕ, R ≤ i → n i ≤ k →
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ symmDiff (F k) G₀) ≤
        (2 : ℝ≥0∞)⁻¹ ^ i + (2 : ℝ≥0∞)⁻¹ ^ i * 2 := by
    intro R i k hRi hk
    calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ symmDiff (F k) G₀)
        ≤ volume ((Metric.ball (0 : EuclideanSpace ℝ (Fin N)) i ∩ symmDiff (F k) (F (n i))) ∪
            (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ symmDiff (F (n i)) G₀)) := by
          refine measure_mono fun y hy ↦ ?_
          rcases symmDiff_triangle (F k) (F (n i)) G₀ hy.2 with h | h
          · exact Or.inl ⟨Metric.ball_subset_ball (by exact_mod_cast hRi) hy.1, h⟩
          · exact Or.inr ⟨hy.1, h⟩
      _ ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) i ∩ symmDiff (F k) (F (n i))) +
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ symmDiff (F (n i)) G₀) := measure_union_le _ _
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ i + (2 : ℝ≥0∞)⁻¹ ^ i * 2 :=
          add_le_add (hk₀ i k ((hn_ge i).trans hk) (n i) (hn_ge i)) (hsub R i hRi)
  have hgeom : Tendsto (fun i : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ i + (2 : ℝ≥0∞)⁻¹ ^ i * 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ i) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
    have h2 := h1.add (ENNReal.Tendsto.mul_const h1 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞)))
    rwa [zero_mul, add_zero] at h2
  have hball : ∀ R : ℕ,
      Tendsto (fun k ↦ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ symmDiff (F k) G₀)) atTop (𝓝 0) := by
    intro R
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    obtain ⟨i, hiR, hiε⟩ :=
      ((eventually_ge_atTop R).and (ENNReal.tendsto_nhds_zero.1 hgeom ε hε)).exists
    exact (eventually_ge_atTop (n i)).mono fun k hk ↦ (hwhole R i k hiR hk).trans hiε
  have hG₀m : NullMeasurableSet G₀ volume := by
    rw [hG₀]
    exact .iUnion fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ hF (n j)
  refine ⟨toMeasurable volume G₀, measurableSet_toMeasurable _ _, fun K hK ↦ ?_⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin N))
  obtain ⟨R, hR⟩ := exists_nat_gt r
  have hKR : K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R := hr.trans (Metric.ball_subset_ball hR.le)
  have heq : ∀ k, volume (K ∩ symmDiff (F k) (toMeasurable volume G₀)) =
      volume (K ∩ symmDiff (F k) G₀) := fun k ↦
    measure_congr (EventuallyEqSet.rfl.inter (EventuallyEqSet.rfl.symmDiff hG₀m.toMeasurable_ae_eq))
  refine (tendsto_congr heq).2 ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hball R)
    (fun k ↦ zero_le) (fun k ↦ measure_mono (inter_subset_inter_left _ hKR))
private theorem indicator_compactness : ∀ (N : ℕ) (F : ℕ → Set (EuclideanSpace ℝ (Fin N))),
    (∀ k, NullMeasurableSet (F k) volume) →
    (∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ᶠ k in atTop, ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 g →
      HasCompactSupport g → tsupport g ⊆ Metric.ball 0 R → (∀ y, ‖g y‖ ≤ 1) →
        ∫ y in F k, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g y ≤ C) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet G ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
        Tendsto (fun k ↦ volume (K ∩ symmDiff (F (φ k)) G)) atTop (𝓝 0) := by
  intro N F hF hbd
  obtain ⟨b, hbr⟩ : ∃ b : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)), ∀ m, (b m).rOut = 1 / ((m : ℝ) + 1) :=
    ⟨fun m => ⟨1 / ((m : ℝ) + 1) / 2, 1 / ((m : ℝ) + 1), by positivity,
      half_lt_self (by positivity)⟩, fun _ => rfl⟩
  have hb : ∀ m, 0 < ∫ y, b m y := fun m =>
    (b m).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (b m).hasCompactSupport
      (fun _ => (b m).nonneg) ((b m).pos_of_mem_ball (Metric.mem_ball_self (b m).rOut_pos)).ne'
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ, ∀ m y, ρ m y = b m y / ∫ z, b m z :=
    ⟨_, fun _ _ => rfl⟩
  have hρb : ∀ m, Function.support (ρ m) ⊆ Function.support (b m) := fun m y hy =>
    Function.mem_support.2 fun h0 => Function.mem_support.1 hy (by rw [hρ, h0, zero_div])
  have hρc : ∀ m, Continuous (ρ m) := fun m => by
    rw [show ρ m = fun y => b m y / ∫ z, b m z from funext (hρ m)]
    exact (b m).continuous.div_const _
  have hρs : ∀ m, HasCompactSupport (ρ m) := fun m => (b m).hasCompactSupport.mono (hρb m)
  obtain ⟨φ, hφ, hcau⟩ := diagonal_mollified_uniform_cauchy N ρ F hρc hρs
  have htr : ∀ R : ℕ, ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ h : EuclideanSpace ℝ (Fin N), ‖h‖ ≤ 1 →
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ symmDiff ((fun y ↦ y + h) ⁻¹' F (φ k)) (F (φ k))) ≤
        ENNReal.ofReal (C * ‖h‖) := by
    intro R
    obtain ⟨C, hC⟩ := hbd ((R : ℝ) + 1) (by positivity)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hC
    exact ⟨C, k₀, fun k hk => translation_estimate N (F (φ k)) R C (hF _)
      (hk₀ _ (le_trans hk hφ.le_apply))⟩
  obtain ⟨G, hG, hlim⟩ := limit_of_local_cauchy N (fun k => F (φ k))
    (fun _ => hF _) (local_cauchy_of_mollified_cauchy N (fun k => F (φ k))
      ρ (fun _ => hF _) hρc hρs (fun m y => by rw [hρ]; exact div_nonneg (b m).nonneg (hb m).le)
      (fun m => by simp_rw [hρ]; rw [integral_div, div_self (hb m).ne'])
      (fun m => (hρb m).trans (by
        rw [(b m).support_eq, hbr m]; exact Metric.ball_subset_closedBall))
      htr hcau)
  exact ⟨φ, hφ, G, hG, hlim⟩
private theorem halfSpace_rigidity : ∀ (N : ℕ) (G : Set (EuclideanSpace ℝ (Fin N))) (e : EuclideanSpace ℝ (Fin N)),
    NullMeasurableSet G volume → ‖e‖ = 1 →
    (∀ (ζ : EuclideanSpace ℝ (Fin N) → ℝ) (v : EuclideanSpace ℝ (Fin N)), ContDiff ℝ 1 ζ → HasCompactSupport ζ → inner ℝ v e = 0 →
      ∫ y in G, fderiv ℝ ζ y v = 0) →
    (∀ ζ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ → (∀ y, 0 ≤ ζ y) →
      ∫ y in G, fderiv ℝ ζ y e ≤ 0) →
    (∀ R : ℝ, 0 < R → 0 < volume (G ∩ Metric.ball 0 R) ∧ 0 < volume (Metric.ball 0 R \ G)) →
    volume (symmDiff G {y | 0 < inner ℝ y e}) = 0 := by
  intro N G e hG he hH hM hP
  obtain ⟨S, hSm, hSG⟩ : ∃ S : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet S ∧ S =ᵐ[volume] G :=
    ⟨toMeasurable volume G, measurableSet_toMeasurable _ _, hG.toMeasurable_ae_eq⟩
  have hH' : ∀ (ζ : EuclideanSpace ℝ (Fin N) → ℝ) (v : EuclideanSpace ℝ (Fin N)), ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      inner ℝ v e = 0 → ∫ y in S, fderiv ℝ ζ y v = 0 := by
    intro ζ v h1 h2 h3
    rw [Measure.restrict_congr_set hSG]
    exact hH ζ v h1 h2 h3
  have hM' : ∀ ζ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ → (∀ y, 0 ≤ ζ y) →
      ∫ y in S, fderiv ℝ ζ y e ≤ 0 := by
    intro ζ h1 h2 h3
    rw [Measure.restrict_congr_set hSG]
    exact hM ζ h1 h2 h3
  have hP' : ∀ R : ℝ, 0 < R →
      0 < volume (S ∩ Metric.ball 0 R) ∧ 0 < volume (Metric.ball 0 R \ S) := by
    intro R hR
    rw [measure_congr (hSG.inter (EventuallyEqSet.refl _ _)),
      measure_congr ((EventuallyEqSet.refl _ _).diff hSG)]
    exact hP R hR
  rw [measure_symmDiff_eq_zero_iff]
  refine hSG.symm.trans ?_
  have hK : ∀ ζ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ → (∀ y, 0 ≤ ζ y) →
      ∀ v : EuclideanSpace ℝ (Fin N), 0 ≤ inner ℝ v e → ∫ y in S, fderiv ℝ ζ y v ≤ 0 := by
    intro ζ h1 h2 h3 v hv
    have hw : inner ℝ (v - inner ℝ v e • e) e = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
      ring
    have hsplit : ∀ y, fderiv ℝ ζ y v =
        fderiv ℝ ζ y (v - inner ℝ v e • e) + inner ℝ v e * fderiv ℝ ζ y e := by
      intro y
      rw [map_sub, map_smul, smul_eq_mul]
      ring
    have hint : ∀ w, Integrable (fun y ↦ fderiv ℝ ζ y w) (volume.restrict S) := by
      intro w
      exact (((h1.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport (h2.fderiv_apply (𝕜 := ℝ) w)).integrableOn
    simp_rw [hsplit]
    rw [integral_add (hint _) ((hint e).const_mul _), integral_const_mul, hH' ζ _ h1 h2 hw,
      zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hv (hM' ζ h1 h2 h3)
  set u : EuclideanSpace ℝ (Fin N) → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hu_loc : LocallyIntegrable u volume := (locallyIntegrable_const (1 : ℝ)).indicator hSm
  set r : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have hr_pos : ∀ j, 0 < r j := fun j ↦ by positivity
  set b : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := fun j ↦
    ⟨r j / 2, r j, half_pos (hr_pos j), half_lt_self (hr_pos j)⟩
  have hball_pos : ∀ ρ : ℝ, 0 < ρ → 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) ρ) := by
    intro ρ hρ
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 hρ).ne'
      measure_closedBall_lt_top.ne
  have hb_int : ∀ j, Integrable (b j) volume := fun j ↦
    (b j).continuous.integrable_of_hasCompactSupport (b j).hasCompactSupport
  have hb_ge : ∀ j, volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (r j / 2)) ≤ ∫ z, b j z := by
    intro j
    rw [← integral_indicator_one measurableSet_closedBall]
    refine integral_mono ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)) (hb_int j) fun z ↦ ?_
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (r j / 2)
    · rw [indicator_of_mem hz, Pi.one_apply, (b j).one_of_mem_closedBall hz]
    · rw [indicator_of_notMem hz]
      exact (b j).nonneg
  have hb_pos : ∀ j, 0 < ∫ z, b j z := fun j ↦
    (hball_pos _ (half_pos (hr_pos j))).trans_le (hb_ge j)
  set φ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun j z ↦ (∫ w, b j w)⁻¹ * b j z
  have hφc1 : ∀ j, ContDiff ℝ 1 (φ j) := fun j ↦ contDiff_const.mul (b j).contDiff
  have hφcs : ∀ j, HasCompactSupport (φ j) := fun j ↦ (b j).hasCompactSupport.mul_left
  have hφnn : ∀ j z, 0 ≤ φ j z := fun j z ↦
    mul_nonneg (inv_nonneg.2 (hb_pos j).le) (b j).nonneg
  have hφint : ∀ j, ∫ z, φ j z = 1 := by
    intro j
    simp only [φ]
    rw [integral_const_mul, inv_mul_cancel₀ (hb_pos j).ne']
  have hφsupp : ∀ j z, φ j z ≠ 0 → ‖z‖ < r j := by
    intro j z hz
    have hz' : b j z ≠ 0 := right_ne_zero_of_mul hz
    have : z ∈ Function.support (b j) := hz'
    rw [(b j).support_eq] at this
    simpa using this
  set U : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun j ↦ convolution (φ j) u (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hmono : ∀ j x x', inner ℝ x e ≤ inner ℝ x' e → U j x ≤ U j x' := by
    intro j x x' hxx'
    set D : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := fun z ↦ convolution (fderiv ℝ (φ j)) u
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin N))) volume z
    have hD : ∀ z, HasFDerivAt (U j) (D z) z := fun z ↦
      (hφcs j).hasFDerivAt_convolution_left _ (hφc1 j) hu_loc z
    have hDv : ∀ z v, 0 ≤ inner ℝ v e → 0 ≤ D z v := by
      intro z v hv
      have hI : Integrable (fun t ↦ ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin N)))
          (fderiv ℝ (φ j) (z - t)) (u t)) volume :=
        ((hφcs j).fderiv (𝕜 := ℝ)).convolutionExists_left _
          ((hφc1 j).continuous_fderiv one_ne_zero) hu_loc z |>.integrable_swap
      simp only [D]
      rw [convolution_eq_swap, ContinuousLinearMap.integral_apply hI]
      simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hind : (fun t ↦ fderiv ℝ (φ j) (z - t) v * u t) =
          S.indicator (fun t ↦ fderiv ℝ (φ j) (z - t) v) := by
        ext t
        by_cases ht : t ∈ S <;> simp [u, ht]
      rw [hind, integral_indicator hSm]
      set ζ : EuclideanSpace ℝ (Fin N) → ℝ := fun t ↦ φ j (z - t)
      have hζc1 : ContDiff ℝ 1 ζ := (hφc1 j).comp (contDiff_const.sub contDiff_id)
      have hζcs : HasCompactSupport ζ := (hφcs j).comp_homeomorph (Homeomorph.subLeft z)
      have hζnn : ∀ t, 0 ≤ ζ t := fun t ↦ hφnn j _
      have hζd : ∀ t, fderiv ℝ ζ t v = -(fderiv ℝ (φ j) (z - t) v) := by
        intro t
        have h1 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin N) ↦ z - t) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) t :=
          (hasFDerivAt_id t).const_sub z
        have h2 : HasFDerivAt ζ ((fderiv ℝ (φ j) (z - t)).comp
            (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) t :=
          (((hφc1 j).differentiable one_ne_zero) (z - t)).hasFDerivAt.comp t h1
        rw [h2.fderiv]
        simp
      have := hK ζ hζc1 hζcs hζnn v hv
      simp_rw [hζd, integral_neg] at this
      linarith
    set g : ℝ → ℝ := fun s ↦ U j (x + s • (x' - x))
    have hg : ∀ s, HasDerivAt g (D (x + s • (x' - x)) (x' - x)) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ ↦ x + s • (x' - x)) (x' - x) s := by
        simpa using ((hasDerivAt_id s).smul_const (x' - x)).const_add x
      exact (hD _).comp_hasDerivAt s h1
    have hgm : Monotone g := monotone_of_deriv_nonneg (fun s ↦ (hg s).differentiableAt)
      (fun s ↦ by
        rw [(hg s).deriv]
        refine hDv _ _ ?_
        rw [inner_sub_left]
        linarith)
    have := hgm zero_le_one
    simpa [g] using this
  have hconv : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), Tendsto (fun j ↦ U j x) atTop (𝓝 (u x)) := by
    filter_upwards [(Besicovitch.vitaliFamily
      (volume : Measure (EuclideanSpace ℝ (Fin N)))).ae_tendsto_average_norm_sub hu_loc] with x h₀
    have hr : Tendsto r atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall hr_pos⟩
    have hlim := (h₀.comp (Besicovitch.tendsto_filterAt volume x)).comp hr
    have hU : ∀ j, U j x = ∫ t, φ j (x - t) • u t := fun j ↦ by
      simp only [U, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
    simp_rw [hU]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
    refine tendsto_integral_smul_of_tendsto_average_norm_sub (2 ^ N)
      (a := fun j ↦ Metric.closedBall x (r j)) hlim ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun j ↦ hu_loc.integrableOn_isCompact (isCompact_closedBall _ _)
    · refine tendsto_const_nhds.congr fun j ↦ ?_
      rw [integral_sub_left_eq_self (φ j) volume x, hφint j]
    · refine Eventually.of_forall fun j t ht ↦ ?_
      have := hφsupp j _ ht
      rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
      exact this.le
    · refine Eventually.of_forall fun j t ↦ ?_
      have hV := Measure.addHaar_real_closedBall' volume x (hr_pos j).le
      have hV' := Measure.addHaar_real_closedBall' volume (0 : EuclideanSpace ℝ (Fin N)) (half_pos (hr_pos j)).le
      rw [hfin] at hV hV'
      have hle1 : |φ j (x - t)| ≤ (∫ w, b j w)⁻¹ := by
        rw [abs_of_nonneg (hφnn j _)]
        calc φ j (x - t) = (∫ w, b j w)⁻¹ * b j (x - t) := rfl
          _ ≤ (∫ w, b j w)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (b j).le_one (inv_nonneg.2 (hb_pos j).le)
          _ = _ := mul_one _
      have hle2 : (∫ w, b j w)⁻¹ ≤ (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (r j / 2)))⁻¹ :=
        inv_anti₀ (hball_pos _ (half_pos (hr_pos j))) (hb_ge j)
      have heq : (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (r j / 2)))⁻¹ =
          2 ^ N / volume.real (Metric.closedBall x (r j)) := by
        have hV1 : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) := hball_pos 1 one_pos
        have := hr_pos j
        rw [hV, hV', div_pow]
        field_simp
      calc |φ j (x - t)| ≤ _ := hle1
        _ ≤ _ := hle2
        _ = _ := heq
  have hgood : ∀ x x', Tendsto (fun j ↦ U j x) atTop (𝓝 (u x)) →
      Tendsto (fun j ↦ U j x') atTop (𝓝 (u x')) → inner ℝ x e ≤ inner ℝ x' e → u x ≤ u x' :=
    fun x x' hx hx' hxx' ↦ le_of_tendsto_of_tendsto' hx hx' fun j ↦ hmono j x x' hxx'
  set Z : Set (EuclideanSpace ℝ (Fin N)) := {x | ¬ Tendsto (fun j ↦ U j x) atTop (𝓝 (u x))}
  have hZ : volume Z = 0 := ae_iff.1 hconv
  have hinner : ∀ x : EuclideanSpace ℝ (Fin N), |inner ℝ x e| ≤ ‖x‖ := fun x ↦ by
    simpa [he] using abs_real_inner_le_norm x e
  have hA : ∀ x₀, x₀ ∉ Z → inner ℝ x₀ e < 0 → x₀ ∉ S := by
    intro x₀ hx₀ hneg hx₀S
    have hR : 0 < -inner ℝ x₀ e := neg_pos.2 hneg
    have h1 := (hP' _ hR).2
    have h2 : volume (Metric.ball 0 (-inner ℝ x₀ e) \ S) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) hZ
      by_contra hxZ
      obtain ⟨hxb, hxS⟩ := hx
      rw [Metric.mem_ball, dist_zero_right] at hxb
      have hle : inner ℝ x₀ e ≤ inner ℝ x e := by
        have := hinner x
        have := neg_abs_le (inner ℝ x e)
        linarith
      have := hgood x₀ x (not_not.1 hx₀) (not_not.1 hxZ) hle
      simp only [u, indicator_of_mem hx₀S, indicator_of_notMem hxS] at this
      linarith
    rw [h2] at h1
    exact lt_irrefl _ h1
  have hB : ∀ x₀, x₀ ∉ Z → 0 < inner ℝ x₀ e → x₀ ∈ S := by
    intro x₀ hx₀ hpos
    by_contra hx₀S
    have h1 := (hP' _ hpos).1
    have h2 : volume (S ∩ Metric.ball 0 (inner ℝ x₀ e)) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) hZ
      by_contra hxZ
      obtain ⟨hxS, hxb⟩ := hx
      rw [Metric.mem_ball, dist_zero_right] at hxb
      have hle : inner ℝ x e ≤ inner ℝ x₀ e := by
        have := hinner x
        have := le_abs_self (inner ℝ x e)
        linarith
      have := hgood x x₀ (not_not.1 hxZ) (not_not.1 hx₀) hle
      simp only [u, indicator_of_mem hxS, indicator_of_notMem hx₀S] at this
      linarith
    rw [h2] at h1
    exact lt_irrefl _ h1
  have hplane : volume {x : EuclideanSpace ℝ (Fin N) | inner ℝ x e = 0} = 0 := by
    have hset : {x : EuclideanSpace ℝ (Fin N) | inner ℝ x e = 0} =
        ((Submodule.span ℝ {e})ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) := by
      ext x
      simp [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    rw [hset]
    refine Measure.addHaar_submodule volume _ fun h ↦ ?_
    have he' : e ∈ (Submodule.span ℝ {e})ᗮ := h ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq, he]
      at he'
    norm_num at he'
  rw [eventuallyEqSet_iff, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hZ hplane)
  by_contra hxn
  simp only [mem_union, mem_ofPred_eq, not_or] at hxn
  obtain ⟨hxZ, hx0⟩ := hxn
  apply hx
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · exact ⟨fun hxS ↦ absurd hxS (hA x hxZ hlt), fun h ↦ absurd h (not_lt.2 hlt.le)⟩
  · exact ⟨fun _ ↦ hgt, fun _ ↦ hB x hxZ hgt⟩
theorem IsGaussGreenPair.tendsto_blowUp_halfSpace : ∀ (n : ℕ) (U E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))), IsOpen U → NullMeasurableSet E volume → IsGaussGreenPair U E μ ν → ∀ (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ reducedBoundary U μ ν), ∀ K : Set (EuclideanSpace ℝ (Fin (n + 1))), IsCompact K → Tendsto (fun r : ℝ ↦ volume (K ∩ symmDiff (blowUp x r '' E) {y | 0 < inner ℝ y (reducedNormal U μ ν x hx)})) (𝓝[>] 0) (𝓝 0) := by
  intro n U E μ ν hU hE hGG x hx K hK
  have he : ‖reducedNormal U μ ν x hx‖ = 1 := (reducedNormal_spec U μ ν x hx).2
  set e := reducedNormal U μ ν x hx
  obtain ⟨ρ₁, hρ₁, hballU, C, c, hc, hbounds, hexc⟩ :=
    density_estimates n U E μ ν hU hE hGG x hx
  have hId : ∀ r R : ℝ, 0 < r → 0 < R → r * R < ρ₁ → ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ Metric.ball 0 R →
      ∫ z in blowUp x r '' E, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g z =
        -((r ^ n)⁻¹ * ∫ y, inner ℝ (g (blowUp x r y)) (ν y) ∂μ) := by
    intro r R hr _ hrR g hg hgc hgs
    refine blowUp_gaussGreen_identity n U E μ ν x r hU hE hGG hr g hg hgc
      (hgs.trans ?_)
    have h := (((blowUp_image_volume (n + 1) x r U).2 hr).2 R).2
    rw [sdiff_eq_empty.2 ((Metric.ball_subset_ball hrR.le).trans hballU), image_empty,
      sdiff_eq_empty] at h
    exact h
  have hfin : ∀ ρ ∈ Ioo 0 ρ₁, μ (Metric.ball x ρ) < ∞ := fun ρ hρ ↦
    (hbounds ρ hρ).1.trans_lt ENNReal.ofReal_lt_top
  have hdiv := blowUp_divergence_bound (n + 1) n E μ ν x ρ₁ C hGG.2.2.2.1
    (fun ρ hρ ↦ (hbounds ρ hρ).1) hId
  obtain ⟨hHor, hVert⟩ := blowUp_directional_limits (n + 1) n E μ ν x e ρ₁
    hGG.2.2.1 hGG.2.2.2.1 he hρ₁ hfin hexc hId
  have hwin : ∀ R : ℝ, 0 < R → ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r * R < ρ₁ := by
    intro R hR
    filter_upwards [Ioo_mem_nhdsGT (div_pos hρ₁ hR)] with r hr
    exact ⟨hr.1, (lt_div_iff₀ hR).1 hr.2⟩
  apply tendsto_of_subseq_tendsto
  intro rs hrs
  set F : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦ blowUp x (rs k) '' E
  have hFm : ∀ k, NullMeasurableSet (F k) volume := fun k ↦
    (blowUp_image_volume (n + 1) x (rs k) E).1 hE
  have hbd : ∀ R : ℝ, 0 < R → ∃ C' : ℝ, ∀ᶠ k in atTop, ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ Metric.ball 0 R →
      (∀ y, ‖g y‖ ≤ 1) →
      ∫ y in F k, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g y ≤ C' := by
    intro R hR
    refine ⟨max C 0 * R ^ n, ?_⟩
    filter_upwards [hrs.eventually (hwin R hR)] with k hk
    exact hdiv (rs k) R hk.1 hR hk.2
  obtain ⟨φ, hφ, G, hGm, hconv⟩ := indicator_compactness (n + 1) F hFm hbd
  have hrsφ : Tendsto (fun k ↦ rs (φ k)) atTop (𝓝[>] 0) := hrs.comp hφ.tendsto_atTop
  obtain ⟨hint, hvol⟩ := l1loc_limit_transfer (n + 1) (fun k ↦ F (φ k)) G
    (fun k ↦ hFm (φ k)) hGm.nullMeasurableSet hconv
  have hH : ∀ (ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))), ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      inner ℝ v e = 0 → ∫ y in G, fderiv ℝ ζ y v = 0 := by
    intro ζ v hζ hζc hv
    exact tendsto_nhds_unique (hint _ ((hζ.continuous_fderiv one_ne_zero).clm_apply
      continuous_const) (hζc.fderiv_apply ℝ v)) ((hHor ζ v hζ hζc hv).comp hrsφ)
  have hM : ∀ ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ → (∀ y, 0 ≤ ζ y) →
      ∫ y in G, fderiv ℝ ζ y e ≤ 0 := by
    intro ζ hζ hζc hζ0
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    exact le_of_tendsto (hint _ ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hζc.fderiv_apply ℝ e)) (hrsφ.eventually (hVert ζ hζ hζc hζ0 δ hδ))
  have hP : ∀ R : ℝ, 0 < R →
      0 < volume (G ∩ Metric.ball 0 R) ∧ 0 < volume (Metric.ball 0 R \ G) := by
    intro R hR
    obtain ⟨h1, h2⟩ := hvol (Metric.ball 0 R) Metric.isBounded_ball
    have hpos : 0 < ENNReal.ofReal (c * R ^ (n + 1)) :=
      ENNReal.ofReal_pos.2 (mul_pos hc (pow_pos hR _))
    have hev : ∀ᶠ k in atTop,
        ENNReal.ofReal (c * R ^ (n + 1)) ≤ volume (F (φ k) ∩ Metric.ball 0 R) ∧
        ENNReal.ofReal (c * R ^ (n + 1)) ≤ volume (Metric.ball 0 R \ F (φ k)) := by
      filter_upwards [hrsφ.eventually (hwin R hR)] with k hk
      obtain ⟨hr, hrR⟩ := hk
      obtain ⟨-, hlow1, hlow2⟩ := hbounds _ ⟨mul_pos hr hR, hrR⟩
      obtain ⟨hs1, hs2⟩ :=
        ((blowUp_image_volume (n + 1) x (rs (φ k)) E).2 hr).2 R
      have key : ∀ A : Set (EuclideanSpace ℝ (Fin (n + 1))),
          ENNReal.ofReal (c * (rs (φ k) * R) ^ (n + 1)) ≤ volume A →
          ENNReal.ofReal (c * R ^ (n + 1)) ≤ volume (blowUp x (rs (φ k)) '' A) := by
        intro A hA
        rw [((blowUp_image_volume (n + 1) x (rs (φ k)) A).2 hr).1]
        calc ENNReal.ofReal (c * R ^ (n + 1))
            = ENNReal.ofReal ((rs (φ k) ^ (n + 1))⁻¹) *
                ENNReal.ofReal (c * (rs (φ k) * R) ^ (n + 1)) := by
              rw [← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hr.le _))]
              congr 1
              rw [mul_pow]
              field_simp
          _ ≤ _ := by gcongr
      exact ⟨hs1 ▸ key _ hlow1, hs2 ▸ key _ hlow2⟩
    exact ⟨hpos.trans_le (ge_of_tendsto h1 (hev.mono fun k hk ↦ hk.1)),
      hpos.trans_le (ge_of_tendsto h2 (hev.mono fun k hk ↦ hk.2))⟩
  have hGH : volume (symmDiff G {y | 0 < inner ℝ y e}) = 0 :=
    halfSpace_rigidity (n + 1) G e hGm.nullMeasurableSet he hH hM hP
  refine ⟨φ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv K hK)
    (fun _ ↦ zero_le) fun k ↦ ?_⟩
  calc volume (K ∩ symmDiff (blowUp x (rs (φ k)) '' E) {y | 0 < inner ℝ y e})
      ≤ volume ((K ∩ symmDiff (F (φ k)) G) ∪ symmDiff G {y | 0 < inner ℝ y e}) := by
        refine measure_mono fun y hy ↦ ?_
        rcases symmDiff_triangle (F (φ k)) G {y | 0 < inner ℝ y e} hy.2 with h | h
        · exact Or.inl ⟨hy.1, h⟩
        · exact Or.inr h
    _ ≤ volume (K ∩ symmDiff (F (φ k)) G) + volume (symmDiff G {y | 0 < inner ℝ y e}) :=
        measure_union_le _ _
    _ = volume (K ∩ symmDiff (F (φ k)) G) := by rw [hGH, add_zero]
end DifferentialGeometry.Analysis.GeometricMeasure.FinitePerimeter
