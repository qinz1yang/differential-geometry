/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.BoundaryLocalization
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.BesicovitchFedererProjection
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.MassMeasureRepresentation
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal _root_.Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

open DifferentialGeometry.Analysis.GeometricMeasure.Currents
open CurrentOn

local notation "Eucl " n:max => EuclideanSpace ℝ (Fin n)

private theorem weighted_tangent_ae :
    ∀ (P m : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ), IsOpen U → M ⊆ U →
      NullMeasurableSet M (μHE[m + 1] : Measure (Eucl P)) → CountablyRectifiable (m + 1) M →
      (∀ x ∈ M, 0 < θ x) →
      (∀ K : Set (Eucl P), IsCompact K → K ⊆ U →
        IntegrableOn θ (M ∩ K) (μHE[m + 1] : Measure (Eucl P))) →
      ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∃ V : Submodule ℝ (Eucl P),
        HasWeightedApproximateTangentSpaceAt (m + 1) M θ x V := by
  intro P m
  have hblow : ∀ (x : Eucl P) (r : ℝ), 0 < r → ∀ (S : Set (Eucl P)) (F : Eucl P → ℝ),
      ∫ y in blowUp x r '' S, F y ∂(μHE[m + 1] : Measure (Eucl P)) =
        (r ^ (m + 1))⁻¹ * ∫ z in S, F (blowUp x r z) ∂(μHE[m + 1] : Measure (Eucl P)) := by
    intro x r hr S F
    set μ := (μHE[m + 1] : Measure (Eucl P)) with hμ
    let e : Eucl P ≃ₜ Eucl P :=
      (Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
    have he : (e : Eucl P → Eucl P) = blowUp x r := rfl
    have hemb : MeasurableEmbedding (blowUp x r) := he ▸ e.measurableEmbedding
    have himg : ∀ Z : Set (Eucl P), μ (blowUp x r '' Z) =
        ((‖r⁻¹‖₊ ^ (m + 1) : ℝ≥0) : ℝ≥0∞) * μ Z := by
      open scoped Pointwise in
      intro Z
      have h1 : blowUp x r '' Z = r⁻¹ • (IsometryEquiv.subRight x '' Z) := by
        rw [← Set.image_smul, Set.image_image]
        rfl
      rw [h1, hμ, Measure.euclideanHausdorffMeasure_smul₀ _ (inv_ne_zero hr.ne'),
        (IsometryEquiv.subRight x).isometry.euclideanHausdorffMeasure_image]
      rfl
    have hmeas : μ.restrict (blowUp x r '' S) =
        (‖r⁻¹‖₊ ^ (m + 1)) • Measure.map (blowUp x r) (μ.restrict S) := by
      ext T hT
      rw [Measure.restrict_apply hT, Measure.smul_apply, Measure.map_apply hemb.measurable hT,
        Measure.restrict_apply (hemb.measurable hT), ← Set.image_preimage_inter, himg]
      rfl
    rw [hmeas, integral_smul_nnreal_measure, hemb.integral_map, NNReal.smul_def, smul_eq_mul]
    congr 1
    rw [NNReal.coe_pow, coe_nnnorm, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_pow]
  have hdensity : ∀ (θ : Eucl P → ℝ) (S : Set (Eucl P)), MeasurableSet S →
      IntegrableOn θ S (μHE[m + 1] : Measure (Eucl P)) →
      ∀ᵐ x ∂(μHE[m + 1] : Measure (Eucl P)), x ∉ S →
        Tendsto (fun ρ => (∫ z in S ∩ closedBall x ρ, |θ z| ∂(μHE[m + 1] : Measure (Eucl P))) /
          ρ ^ (m + 1)) (𝓝[>] 0) (𝓝 0) := by
    intro θ S hS hθ
    set μ := (μHE[m + 1] : Measure (Eucl P)) with hμ
    set ν : Measure (Eucl P) := (μ.restrict S).withDensity (fun z => ‖θ z‖ₑ) with hν
    have hνS : ν.toOuterMeasure S < ∞ := by
      rw [Measure.toOuterMeasure_apply, hν, withDensity_apply _ hS, Measure.restrict_restrict hS,
        inter_self]
      exact hθ.2
    have hcar : OuterMeasure.IsCaratheodory ν.toOuterMeasure S :=
      le_toOuterMeasure_caratheodory ν S hS
    have h1 := ae_dimensionalUpperDensity_eq_zero_outside
      ν.toOuterMeasure (OuterMeasure.measure_toOuterMeasure_isBorelRegular ν)
      (n := ((m + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) hcar hνS
    rw [HausdorffMeasure.normalizedHausdorffMeasureReal_nat_eq_euclideanHausdorffMeasure]
      at h1
    filter_upwards [h1] with x hx hxS
    have hlim := hx hxS
    have htend : Tendsto (dimensionalDensityQuotient ν.toOuterMeasure
        ((m + 1 : ℕ) : ℝ) (by positivity) S x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_le_liminf_of_limsup_le bot_le hlim.le
    set ω := realUnitBallVolume ((m + 1 : ℕ) : ℝ) (by positivity) with hω
    have hω0 : ω ≠ 0 := (realUnitBallVolume_pos (Nat.cast_nonneg _)).ne'
    have hωtop : ω ≠ ∞ := realUnitBallVolume_ne_top _ (by positivity)
    have hωreal : ω.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hω0, hωtop⟩
    have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    rw [ENNReal.toReal_zero] at hreal
    have hmul := hreal.const_mul ω.toReal
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ0 : (0 : ℝ) < ρ := hρ
    simp only [Function.comp_apply, dimensionalDensityQuotient]
    have hI : 0 ≤ ∫ z in S ∩ closedBall x ρ, |θ z| ∂μ := integral_nonneg fun z => abs_nonneg (θ z)
    have hball : ν.toOuterMeasure (S ∩ closedBall x ρ) =
        ENNReal.ofReal (∫ z in S ∩ closedBall x ρ, |θ z| ∂μ) := by
      have hSB : (S ∩ closedBall x ρ) ∩ S = S ∩ closedBall x ρ := by
        ext z; simp only [mem_inter_iff]; tauto
      rw [Measure.toOuterMeasure_apply, hν, withDensity_apply _ (hS.inter measurableSet_closedBall),
        Measure.restrict_restrict (hS.inter measurableSet_closedBall), hSB,
        ← ofReal_integral_norm_eq_lintegral_enorm (hθ.mono_set inter_subset_left)]
      simp only [Real.norm_eq_abs]
    rw [hball, ENNReal.toReal_div, ENNReal.toReal_ofReal hI, ENNReal.toReal_mul,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hρ0.le, Real.rpow_natCast, ← hω]
    field_simp
  have hparam : ∀ M : Set (Eucl P), CountablyRectifiable (m + 1) M →
      ∃ N : Set (Eucl P), (μHE[m + 1] : Measure (Eucl P)) N = 0 ∧
      ∃ (G : ℕ → Eucl (m + 1) → Eucl P) (T : ℕ → Set (Eucl (m + 1))) (κ : ℕ → ℝ),
        (∀ p, ∃ K, LipschitzWith K (G p)) ∧ (∀ p, MeasurableSet (T p)) ∧ (∀ p, 0 < κ p) ∧
        (∀ p, ∀ b ∈ T p, DifferentiableAt ℝ (G p) b ∧ Function.Injective (fderiv ℝ (G p) b)) ∧
        (∀ p, ∀ b ∈ T p, ∀ b' ∈ T p, κ p * ‖b - b'‖ ≤ ‖G p b - G p b'‖) ∧
        M ⊆ N ∪ ⋃ p, G p '' T p := by
    intro M hM
    obtain ⟨M₀, hM₀, F, hF, hcover⟩ := hM
    have hchoice : ∀ L : Eucl (m + 1) →L[ℝ] Eucl P, ∃ δ : ℝ≥0, 0 < δ ∧ ∃ k : ℝ, 0 < k ∧
        (Function.Injective L → ∀ (t : Set (Eucl (m + 1))) (g : Eucl (m + 1) → Eucl P),
          ApproximatesLinearOn g L t δ → ∀ b ∈ t, ∀ b' ∈ t, k * ‖b - b'‖ ≤ ‖g b - g b'‖) := by
      intro L
      by_cases hL : Function.Injective L
      · obtain ⟨K, hKpos, hK⟩ := (L : Eucl (m + 1) →ₗ[ℝ] Eucl P).exists_antilipschitzWith
          (LinearMap.ker_eq_bot.mpr hL)
        have hK0 : (0 : ℝ) < K := hKpos
        refine ⟨(2 * K)⁻¹, by positivity, (2 * (K : ℝ))⁻¹, by positivity,
          fun _ t g hg b hb b' hb' => ?_⟩
        have h1 : ‖b - b'‖ ≤ K * ‖L (b - b')‖ := by
          have := hK.le_mul_dist b b'
          simpa only [dist_eq_norm, ContinuousLinearMap.coe_coe, map_sub] using this
        have h2 : ‖g b - g b' - L (b - b')‖ ≤ ((2 * K)⁻¹ : ℝ≥0) * ‖b - b'‖ := hg b hb b' hb'
        have h3 : ‖L (b - b')‖ ≤ ‖g b - g b'‖ + ‖g b - g b' - L (b - b')‖ := by
          have := norm_sub_le (g b - g b') (g b - g b' - L (b - b'))
          simpa using this
        push_cast at h2
        have h4 : ‖b - b'‖ / K ≤ ‖L (b - b')‖ := by
          rw [div_le_iff₀ hK0]; linarith
        have h5 : (2 * (K : ℝ))⁻¹ * ‖b - b'‖ = ‖b - b'‖ / K - (2 * (K : ℝ))⁻¹ * ‖b - b'‖ := by
          field_simp; ring
        linarith
      · exact ⟨1, one_pos, 1, one_pos, fun h => (hL h).elim⟩
    choose δ hδpos k hkpos hk using hchoice
    have hpart : ∀ j, ∃ (t : ℕ → Set (Eucl (m + 1))) (κ : ℕ → ℝ),
        (∀ i, MeasurableSet (t i)) ∧ (∀ i, t i ⊆ AreaFormula.regularSet (F j)) ∧
        AreaFormula.regularSet (F j) ⊆ ⋃ i, t i ∧ (∀ i, 0 < κ i) ∧
        ∀ i, ∀ b ∈ t i, ∀ b' ∈ t i, κ i * ‖b - b'‖ ≤ ‖F j b - F j b'‖ := by
      intro j
      set R := AreaFormula.regularSet (F j) with hRdef
      have hRmeas : MeasurableSet R := AreaFormula.measurableSet_regularSet _
      rcases eq_empty_or_nonempty R with hR | hR
      · refine ⟨fun _ => ∅, fun _ => 1, fun _ => MeasurableSet.empty, fun _ => empty_subset _,
          by rw [hR]; exact empty_subset _, fun _ => one_pos, fun i b hb => hb.elim⟩
      obtain ⟨t, A, -, ht, hcov, happrox, hactual⟩ :=
        exists_partition_approximatesLinearOn_of_hasFDerivWithinAt (F j) R (fderiv ℝ (F j))
          (fun x hx => hx.1.hasFDerivAt.hasFDerivWithinAt) δ (fun L => (hδpos L).ne')
      refine ⟨fun i => R ∩ t i, fun i => k (A i), fun i => hRmeas.inter (ht i),
        fun i => inter_subset_left, ?_, fun i => hkpos _, ?_⟩
      · intro b hb
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hb)
        exact mem_iUnion.2 ⟨i, hb, hi⟩
      · intro i b hb b' hb'
        obtain ⟨y, hy, hAy⟩ := hactual hR i
        exact hk (A i) (hAy ▸ hy.2) (R ∩ t i) (F j) (happrox i) b hb b' hb'
    choose t κ ht_meas ht_sub ht_cov hκpos hlow using hpart
    have hfin : Module.finrank ℝ (Eucl (m + 1)) = m + 1 := finrank_euclideanSpace_fin
    refine ⟨M₀ ∪ ⋃ j, F j '' (univ \ AreaFormula.regularSet (F j)), ?_,
      fun p => F p.unpair.1, fun p => t p.unpair.1 p.unpair.2, fun p => κ p.unpair.1 p.unpair.2,
      fun p => hF p.unpair.1, fun p => ht_meas _ _, fun p => hκpos _ _,
      fun p b hb => ht_sub _ _ hb, fun p => hlow _ _, ?_⟩
    · refine measure_union_null hM₀ (measure_iUnion_null fun j => ?_)
      obtain ⟨K, hK⟩ := hF j
      have := AreaFormula.image_compl_regularSet_eq_zero hK univ
      rwa [hfin] at this
    · intro x hx
      rcases hcover hx with h0 | h1
      · exact Or.inl (Or.inl h0)
      · obtain ⟨j, b, rfl⟩ := mem_iUnion.1 h1
        by_cases hb : b ∈ AreaFormula.regularSet (F j)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 (ht_cov j hb)
          refine Or.inr (mem_iUnion.2 ⟨Nat.pair j i, ?_⟩)
          simp only [Nat.unpair_pair]
          exact ⟨b, hi, rfl⟩
        · exact Or.inl (Or.inr (mem_iUnion.2 ⟨j, b, ⟨mem_univ _, hb⟩, rfl⟩))
  have hlinear : ∀ L : Eucl (m + 1) →L[ℝ] Eucl P, Function.Injective L → ∀ f : Eucl P → ℝ,
      ∫ y in (LinearMap.range (L : Eucl (m + 1) →ₗ[ℝ] Eucl P) : Set (Eucl P)), f y
          ∂(μHE[m + 1] : Measure (Eucl P)) =
        (L : Eucl (m + 1) →ₗ[ℝ] Eucl P).normDet *
          ∫ c, f (L c) ∂(volume : Measure (Eucl (m + 1))) := by
    intro L hL f
    have hfin : Module.finrank ℝ (Eucl (m + 1)) = m + 1 := finrank_euclideanSpace_fin
    have hvol : (μHE[m + 1] : Measure (Eucl (m + 1))) = volume := by
      have := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Eucl (m + 1))
      rwa [hfin] at this
    have hmp := AreaFormula.measurePreserving_linearMap_normDet_smul
      (L : Eucl (m + 1) →ₗ[ℝ] Eucl P) hL
    rw [hfin, hvol] at hmp
    have hemb : MeasurableEmbedding (L : Eucl (m + 1) →ₗ[ℝ] Eucl P) :=
      (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hL)).measurableEmbedding
    have h := hmp.integral_comp hemb f
    rw [integral_smul_measure, ENNReal.toReal_ofReal (LinearMap.normDet_nonneg _)] at h
    rw [LinearMap.coe_range]
    simp only [ContinuousLinearMap.coe_coe] at h ⊢
    rw [← h, smul_eq_mul]
  have hblowup : ∀ (M : Set (Eucl P)) (θ : Eucl P → ℝ), MeasurableSet M →
      IntegrableOn θ M (μHE[m + 1] : Measure (Eucl P)) →
      ∀ (G : Eucl (m + 1) → Eucl P) (K : ℝ≥0), LipschitzWith K G →
      ∀ T : Set (Eucl (m + 1)), MeasurableSet T → ∀ κ : ℝ, 0 < κ →
      (∀ b ∈ T, DifferentiableAt ℝ G b ∧ Function.Injective (fderiv ℝ G b)) →
      (∀ b ∈ T, ∀ b' ∈ T, κ * ‖b - b'‖ ≤ ‖G b - G b'‖) →
      ∀ h : Eucl (m + 1) → ℝ,
      h = (T ∩ G ⁻¹' M).indicator
        (fun c => AreaFormula.areaJacobian G c * θ (G c)) →
      Integrable h volume →
      ∀ b : Eucl (m + 1), b ∈ T → G b ∈ M →
      (∀ c : ℝ, 0 < c →
        Tendsto (fun r => ⨍ z in closedBall b (c * r), ‖h z - h b‖) (𝓝[>] 0) (𝓝 0)) →
      Tendsto (fun ρ => (∫ z in (M \ G '' T) ∩ closedBall (G b) ρ, |θ z|
        ∂(μHE[m + 1] : Measure (Eucl P))) / ρ ^ (m + 1)) (𝓝[>] 0) (𝓝 0) →
      HasWeightedApproximateTangentSpaceAt (m + 1) M θ (G b)
        (LinearMap.range (fderiv ℝ G b : Eucl (m + 1) →ₗ[ℝ] Eucl P)) := by
    intro M θ hM hθ G K hG T hT κ hκ hreg hlow h hh hint b hbT hbM hleb hdens
    set μ := (μHE[m + 1] : Measure (Eucl P)) with hμ
    set x := G b with hx
    set L := fderiv ℝ G b with hLdef
    obtain ⟨hdiff, hLinj⟩ := hreg b hbT
    have hLd : HasFDerivAt G L b := hdiff.hasFDerivAt
    set A := T ∩ G ⁻¹' M with hAdef
    have hA : MeasurableSet A := hT.inter (hG.continuous.measurable hM)
    have hinjT : InjOn G T := by
      intro b₁ h₁ b₂ h₂ he
      have h12 := hlow b₁ h₁ b₂ h₂
      rw [he, sub_self, norm_zero] at h12
      have h0 : ‖b₁ - b₂‖ ≤ 0 := by nlinarith [norm_nonneg (b₁ - b₂)]
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
    have hY : MeasurableSet (G '' T) :=
      hT.image_of_continuousOn_injOn hG.continuous.continuousOn hinjT
    set S := M \ G '' T with hSdef
    have hS : MeasurableSet S := hM.diff hY
    have hGA : G '' A = M ∩ G '' T := by
      rw [hAdef, image_inter_preimage, inter_comm]
    have hMsplit : G '' A ∪ S = M := by
      rw [hGA, hSdef, inter_union_sdiff]
    have hdisj : Disjoint (G '' A) S := by
      rw [hGA, hSdef]
      exact disjoint_sdiff_inter.symm
    have hfin : Module.finrank ℝ (Eucl (m + 1)) = m + 1 := finrank_euclideanSpace_fin
    have hvol : (μHE[m + 1] : Measure (Eucl (m + 1))) = volume := by
      have := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Eucl (m + 1))
      rwa [hfin] at this
    have hηx : ∀ r : ℝ, r ≠ 0 → ∀ z : Eucl P, x + r • blowUp x r z = z := by
      intro r hr z
      simp only [blowUp, smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]
    have hDscale : ∀ (Φ : Eucl (m + 1) → ℝ) (r : ℝ), 0 < r →
        ∫ c, Φ (b + r • c) ∂volume = (r ^ (m + 1))⁻¹ * ∫ z, Φ z ∂volume := by
      intro Φ r hr
      rw [Measure.integral_comp_smul volume (fun y => Φ (b + y)) r, integral_add_left_eq_self, hfin,
        abs_of_pos (inv_pos.2 (pow_pos hr _)), smul_eq_mul]
    refine ⟨?_, fun f => ?_⟩
    · rw [LinearMap.finrank_range_of_inj hLinj, hfin]
    obtain ⟨R, hR, hfR⟩ := f.hasCompactSupport.exists_pos_le_norm
    obtain ⟨C, hC⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    obtain ⟨KL, hKLpos, hKL⟩ := (L : Eucl (m + 1) →ₗ[ℝ] Eucl P).exists_antilipschitzWith
      (LinearMap.ker_eq_bot.mpr hLinj)
    have hKL0 : (0 : ℝ) < KL := hKLpos
    have hLlow : ∀ c, ‖c‖ ≤ KL * ‖L c‖ := fun c => by
      have := hKL.le_mul_dist c 0
      rwa [dist_zero_right, ContinuousLinearMap.coe_coe, map_zero, dist_zero_right] at this
    set κ₀ := min κ (KL : ℝ)⁻¹ with hκ₀def
    have hκ₀ : 0 < κ₀ := lt_min hκ (inv_pos.2 hKL0)
    set R' := R / κ₀ with hR'def
    have hR' : 0 < R' := div_pos hR hκ₀
    have hκ₀R' : κ₀ * R' = R := by rw [hR'def]; field_simp
    have hcontΔ : ∀ r : ℝ, Continuous fun c => f (blowUp x r (G (b + r • c))) := by
      intro r
      have hGc := hG.continuous
      have hfc := f.continuous
      unfold blowUp
      fun_prop
    have step1 : ∀ r : ℝ, 0 < r → ∫ y in blowUp x r '' M, f y * θ (x + r • y) ∂μ =
        (r ^ (m + 1))⁻¹ * ∫ z in M, f (blowUp x r z) * θ z ∂μ := by
      intro r hr
      rw [hblow x r hr M (fun y => f y * θ (x + r • y))]
      simp only [hηx r hr.ne']
    have hFint : ∀ r : ℝ, IntegrableOn (fun z => f (blowUp x r z) * θ z) M μ := by
      intro r
      refine Integrable.bdd_mul (c := C) hθ ?_ (Eventually.of_forall fun z => hC _)
      have hfc := f.continuous
      unfold blowUp
      exact (by fun_prop : Continuous fun z => f (r⁻¹ • (z - x))).aestronglyMeasurable
    have step2 : ∀ r : ℝ, ∫ z in M, f (blowUp x r z) * θ z ∂μ =
        ∫ z in G '' A, f (blowUp x r z) * θ z ∂μ + ∫ z in S, f (blowUp x r z) * θ z ∂μ := by
      intro r
      have := setIntegral_union hdisj hS
        ((hFint r).mono_set (hMsplit ▸ subset_union_left))
        ((hFint r).mono_set (hMsplit ▸ subset_union_right))
      rwa [hMsplit] at this
    have step3 : ∀ r : ℝ, ∫ z in G '' A, f (blowUp x r z) * θ z ∂μ =
        ∫ c, h c * f (blowUp x r (G c)) ∂volume := by
      intro r
      have harea := AreaFormula.integral_area_formula_of_injective_derivative hA
        (fun c hc => (hreg c hc.1).1) (fun c hc => (hreg c hc.1).2) (hinjT.mono inter_subset_left)
        (fun z => f (blowUp x r z) * θ z)
      rw [hfin, hvol] at harea
      rw [harea, ← integral_indicator hA]
      congr 1
      funext c
      rw [hh]
      by_cases hc : c ∈ A
      · rw [indicator_of_mem hc, indicator_of_mem hc, smul_eq_mul]
        ring
      · rw [indicator_of_notMem hc, indicator_of_notMem hc, zero_mul]
    have step4 : ∀ r : ℝ, 0 < r → (r ^ (m + 1))⁻¹ * ∫ c, h c * f (blowUp x r (G c)) ∂volume =
        ∫ c, h (b + r • c) * f (blowUp x r (G (b + r • c))) ∂volume := by
      intro r hr
      rw [hDscale (fun c => h c * f (blowUp x r (G c))) r hr]
    have van1 : ∀ r : ℝ, 0 < r → ∀ c : Eucl (m + 1), R' < ‖c‖ →
        h (b + r • c) * f (blowUp x r (G (b + r • c))) = 0 := by
      intro r hr c hc
      by_cases hmem : b + r • c ∈ A
      · have hlb := hlow (b + r • c) hmem.1 b hbT
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hlb
        have hfz : f (blowUp x r (G (b + r • c))) = 0 := by
          apply hfR
          rw [blowUp, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, le_inv_mul_iff₀ hr]
          have h1 : κ₀ ≤ κ := min_le_left _ _
          have h2 : R < κ₀ * ‖c‖ := by rw [← hκ₀R']; exact mul_lt_mul_of_pos_left hc hκ₀
          have h3 : κ₀ * ‖c‖ ≤ κ * ‖c‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          nlinarith
        rw [hfz, mul_zero]
      · rw [hh, indicator_of_notMem hmem, zero_mul]
    have van2 : ∀ c : Eucl (m + 1), R' < ‖c‖ → f (L c) = 0 := by
      intro c hc
      apply hfR
      have h1 : κ₀ ≤ (KL : ℝ)⁻¹ := min_le_right _ _
      have h2 : R < κ₀ * ‖c‖ := by rw [← hκ₀R']; exact mul_lt_mul_of_pos_left hc hκ₀
      have h3 : κ₀ * ‖c‖ ≤ (KL : ℝ)⁻¹ * ‖c‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      have h4 : (KL : ℝ)⁻¹ * ‖c‖ ≤ ‖L c‖ := by
        rw [inv_mul_le_iff₀ hKL0]; exact hLlow c
      linarith
    set B : Set (Eucl (m + 1)) := closedBall 0 R' with hBdef
    have hBc : ∀ c, c ∉ B → R' < ‖c‖ := fun c hc => by
      rw [hBdef, mem_closedBall_zero_iff, not_le] at hc; exact hc
    have hBfin : volume B ≠ ∞ := measure_closedBall_lt_top.ne
    have hhcomp : ∀ r : ℝ, 0 < r → Integrable (fun c => h (b + r • c)) volume := fun r hr =>
      (hint.comp_add_left b).comp_smul hr.ne'
    set ω : ℝ := volume.real (closedBall (0 : Eucl (m + 1)) 1) with hωdef
    have hvolball : ∀ ρ : ℝ, 0 ≤ ρ → volume.real (closedBall b ρ) = ρ ^ (m + 1) * ω := by
      intro ρ hρ
      rw [measureReal_def, Measure.addHaar_closedBall' volume b hρ, hfin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hρ _), hωdef, measureReal_def]
    have step5e :
        Tendsto (fun r : ℝ => ∫ c in B, |h (b + r • c) - h b| ∂volume) (𝓝[>] 0) (𝓝 0) := by
      have hlim := (hleb R' hR').const_mul (R' ^ (m + 1) * ω)
      rw [mul_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : (0 : ℝ) < r := hr
      have hρ : 0 ≤ R' * r := by positivity
      have hvpos : 0 < volume.real (closedBall b (R' * r)) := by
        rw [hvolball _ hρ]
        have : 0 < ω := by
          rw [hωdef, measureReal_def]
          exact ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne'
            measure_closedBall_lt_top.ne
        positivity
      symm
      calc ∫ c in B, |h (b + r • c) - h b| ∂volume
          = ∫ c, (closedBall b (R' * r)).indicator (fun z => |h z - h b|) (b + r • c) ∂volume := by
            rw [← integral_indicator measurableSet_closedBall]
            congr 1
            funext c
            by_cases hc : c ∈ B
            · have hc' : b + r • c ∈ closedBall b (R' * r) := by
                rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
                  Real.norm_eq_abs, abs_of_pos hr0]
                rw [hBdef, mem_closedBall_zero_iff] at hc
                nlinarith
              rw [indicator_of_mem hc, indicator_of_mem hc']
            · have hc' : b + r • c ∉ closedBall b (R' * r) := by
                rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
                  Real.norm_eq_abs, abs_of_pos hr0, not_le]
                have := hBc c hc
                nlinarith
              rw [indicator_of_notMem hc, indicator_of_notMem hc']
        _ = (r ^ (m + 1))⁻¹ * ∫ z in closedBall b (R' * r), |h z - h b| ∂volume := by
            rw [hDscale _ r hr0, integral_indicator measurableSet_closedBall]
        _ = (r ^ (m + 1))⁻¹ * (volume.real (closedBall b (R' * r)) *
              ⨍ z in closedBall b (R' * r), ‖h z - h b‖) := by
            rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hvpos.ne']
            simp only [Real.norm_eq_abs]
        _ = R' ^ (m + 1) * ω * ⨍ z in closedBall b (R' * r), ‖h z - h b‖ := by
            rw [hvolball _ hρ, mul_pow]
            field_simp
    have step5f : Tendsto (fun r : ℝ => ∫ c in B, (h (b + r • c) - h b) *
        f (blowUp x r (G (b + r • c))) ∂volume) (𝓝[>] 0) (𝓝 0) := by
      have hlim := step5e.const_mul C
      rw [mul_zero] at hlim
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : (0 : ℝ) < r := hr
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun c => ?_)
      · exact (((hhcomp r hr0).integrableOn.sub (integrableOn_const hBfin)).abs).const_mul C
      · rw [norm_mul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
    have step5g : Tendsto (fun r : ℝ => ∫ c in B, f (blowUp x r (G (b + r • c))) ∂volume)
        (𝓝[>] 0) (𝓝 (∫ c in B, f (L c) ∂volume)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
        (Eventually.of_forall fun r => (hcontΔ r).aestronglyMeasurable)
        (Eventually.of_forall fun r => Eventually.of_forall fun c => hC _)
        (integrableOn_const hBfin) (Eventually.of_forall fun c => ?_)
      have hd : HasDerivAt (fun t : ℝ => b + t • c) c 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add b
      have hLd' : HasFDerivAt G L (b + (0 : ℝ) • c) := by simpa using hLd
      have hcomp := (hLd'.comp_hasDerivAt (0 : ℝ) hd).tendsto_slope_zero_right
      have hlim : Tendsto (fun t : ℝ => blowUp x t (G (b + t • c))) (𝓝[>] 0) (𝓝 (L c)) := by
        refine hcomp.congr' (Eventually.of_forall fun t => ?_)
        simp [blowUp, hx]
      exact (f.continuous.tendsto _).comp hlim
    have step5 : Tendsto
        (fun r : ℝ => ∫ c, h (b + r • c) * f (blowUp x r (G (b + r • c))) ∂volume)
        (𝓝[>] 0) (𝓝 (h b * ∫ c, f (L c) ∂volume)) := by
      have hmodel : ∫ c, f (L c) ∂volume = ∫ c in B, f (L c) ∂volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun c hc => van2 c (hBc c hc)).symm
      rw [hmodel]
      have hlim := step5f.add (step5g.const_mul (h b))
      rw [zero_add] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : (0 : ℝ) < r := hr
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun c hc => van1 r hr0 c (hBc c hc),
        ← integral_const_mul, ← integral_add]
      · congr 1
        funext c
        ring
      · exact (((hhcomp r hr0).integrableOn.sub (integrableOn_const hBfin)).mul_bdd
          (hcontΔ r).aestronglyMeasurable (Eventually.of_forall fun c => hC _))
      · exact (((hcontΔ r).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).const_mul
          (h b))
    have step6 : Tendsto (fun r : ℝ => (r ^ (m + 1))⁻¹ * ∫ z in S, f (blowUp x r z) * θ z ∂μ)
        (𝓝[>] 0) (𝓝 0) := by
      have hRr : Tendsto (fun r : ℝ => R * r) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hc : Continuous fun r : ℝ => R * r := by fun_prop
          have := hc.tendsto 0
          simp only [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact mul_pos hR hr
      have hlim := (hdens.comp hRr).const_mul (C * R ^ (m + 1))
      rw [mul_zero] at hlim
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : (0 : ℝ) < r := hr
      have hvanS : ∀ z, z ∉ closedBall x (R * r) → f (blowUp x r z) * θ z = 0 := by
        intro z hz
        rw [mem_closedBall, dist_eq_norm, not_le] at hz
        rw [hfR, zero_mul]
        rw [blowUp, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, le_inv_mul_iff₀ hr0]
        nlinarith
      have hcut : ∫ z in S, f (blowUp x r z) * θ z ∂μ =
          ∫ z in S ∩ closedBall x (R * r), f (blowUp x r z) * θ z ∂μ := by
        rw [inter_comm, ← Measure.restrict_restrict measurableSet_closedBall,
          setIntegral_eq_integral_of_forall_compl_eq_zero hvanS]
      have hθS : IntegrableOn θ (S ∩ closedBall x (R * r)) μ :=
        hθ.mono_set (inter_subset_left.trans sdiff_subset)
      have hbound : ‖∫ z in S ∩ closedBall x (R * r), f (blowUp x r z) * θ z ∂μ‖ ≤
          C * ∫ z in S ∩ closedBall x (R * r), |θ z| ∂μ := by
        rw [← integral_const_mul]
        refine norm_integral_le_of_norm_le (hθS.abs.const_mul C) (Eventually.of_forall fun z => ?_)
        rw [norm_mul, Real.norm_eq_abs (θ z)]
        exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
      rw [hcut, norm_mul, norm_inv, norm_pow, Real.norm_eq_abs, abs_of_pos hr0]
      calc (r ^ (m + 1))⁻¹ * ‖∫ z in S ∩ closedBall x (R * r), f (blowUp x r z) * θ z ∂μ‖
          ≤ (r ^ (m + 1))⁻¹ * (C * ∫ z in S ∩ closedBall x (R * r), |θ z| ∂μ) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = C * R ^ (m + 1) *
            ((∫ z in S ∩ closedBall x (R * r), |θ z| ∂μ) / (R * r) ^ (m + 1)) := by
            rw [mul_pow]
            field_simp
    have step7 : h b * ∫ c, f (L c) ∂volume =
        θ x * ∫ y in (LinearMap.range (L : Eucl (m + 1) →ₗ[ℝ] Eucl P) : Set (Eucl P)), f y ∂μ := by
      rw [hlinear L hLinj f, hh, indicator_of_mem (show b ∈ A from ⟨hbT, hbM⟩),
        AreaFormula.areaJacobian]
      ring
    rw [← step7]
    have hmain := step5.add step6
    rw [add_zero] at hmain
    refine hmain.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (0 : ℝ) < r := hr
    rw [step1 r hr0, step2 r, mul_add, step3 r, step4 r hr0]
  have hcore : ∀ (M : Set (Eucl P)) (θ : Eucl P → ℝ), MeasurableSet M →
      IntegrableOn θ M (μHE[m + 1] : Measure (Eucl P)) → CountablyRectifiable (m + 1) M →
      ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∃ V : Submodule ℝ (Eucl P),
        HasWeightedApproximateTangentSpaceAt (m + 1) M θ x V := by
    intro M θ hM hθ hrect
    set μ := (μHE[m + 1] : Measure (Eucl P)) with hμ
    obtain ⟨N, hN, G, T, κ, hGlip, hTmeas, hκ, hreg, hlow, hcov⟩ := hparam M hrect
    have hfin : Module.finrank ℝ (Eucl (m + 1)) = m + 1 := finrank_euclideanSpace_fin
    have hvol : (μHE[m + 1] : Measure (Eucl (m + 1))) = volume := by
      have := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Eucl (m + 1))
      rwa [hfin] at this
    have hp : ∀ p, ∀ᵐ x ∂μ.restrict (M ∩ G p '' T p), ∃ V : Submodule ℝ (Eucl P),
        HasWeightedApproximateTangentSpaceAt (m + 1) M θ x V := by
      intro p
      obtain ⟨K, hK⟩ := hGlip p
      have hinjT : InjOn (G p) (T p) := by
        intro b₁ h₁ b₂ h₂ he
        have h12 := hlow p b₁ h₁ b₂ h₂
        rw [he, sub_self, norm_zero] at h12
        have h0 : ‖b₁ - b₂‖ ≤ 0 := by nlinarith [norm_nonneg (b₁ - b₂), hκ p]
        exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
      have hY : MeasurableSet (G p '' T p) :=
        (hTmeas p).image_of_continuousOn_injOn hK.continuous.continuousOn hinjT
      set A := T p ∩ G p ⁻¹' M with hAdef
      have hA : MeasurableSet A := (hTmeas p).inter (hK.continuous.measurable hM)
      set h := A.indicator
        (fun c => AreaFormula.areaJacobian (G p) c * θ (G p c)) with hh
      have hhint : Integrable h volume := by
        rw [hh, integrable_indicator_iff hA]
        have hGA : G p '' A = M ∩ G p '' T p := by
          rw [hAdef, image_inter_preimage, inter_comm]
        have himg :=
          (AreaFormula.integrableOn_image_iff_integrableOn_areaJacobian_smul
            hA (fun c hc => (hreg p c hc.1).1) (fun c hc => (hreg p c hc.1).2)
            (hinjT.mono inter_subset_left) θ).1
        rw [hfin, hvol] at himg
        simpa only [smul_eq_mul] using himg (hθ.mono_set (hGA ▸ inter_subset_left))
      have hleb_ae : ∀ᵐ c ∂(volume : Measure (Eucl (m + 1))), ∀ t : ℝ, 0 < t →
          Tendsto (fun r : ℝ => ⨍ z in closedBall c (t * r), ‖h z - h c‖) (𝓝[>] 0) (𝓝 0) := by
        filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume
          hhint.locallyIntegrable 1] with c hc t ht
        refine hc (fun _ => c) (fun r => t * r) ?_ ?_
        · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have hcont : Continuous fun r : ℝ => t * r := by fun_prop
            have := hcont.tendsto 0
            simp only [mul_zero] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with r hr
            exact mul_pos ht hr
        · filter_upwards [self_mem_nhdsWithin] with r hr
          rw [one_mul]
          exact mem_closedBall_self (mul_pos ht hr).le
      have hdens_ae := hdensity θ (M \ G p '' T p) (hM.diff hY) (hθ.mono_set sdiff_subset)
      set Abad := {c | c ∈ A ∧ ¬ ∀ t : ℝ, 0 < t →
        Tendsto (fun r : ℝ => ⨍ z in closedBall c (t * r), ‖h z - h c‖) (𝓝[>] 0) (𝓝 0)}
        with hAbaddef
      have hAbad : (volume : Measure (Eucl (m + 1))) Abad = 0 :=
        measure_mono_null (fun c hc => hc.2) (ae_iff.1 hleb_ae)
      have hGAbad : μ (G p '' Abad) = 0 := by
        have := LipschitzOnWith.euclideanHausdorffMeasure_image_le
          (m + 1) (hK.lipschitzOnWith (s := Abad))
        rw [hvol, hAbad, mul_zero] at this
        exact le_antisymm this bot_le
      have hbad : ∀ᵐ x ∂μ, x ∉ G p '' Abad := measure_eq_zero_iff_ae_notMem.1 hGAbad
      filter_upwards [ae_restrict_of_ae hbad, ae_restrict_of_ae hdens_ae,
        ae_restrict_mem (hM.inter hY)] with x hx1 hx2 hx3
      obtain ⟨c, hcT, rfl⟩ := hx3.2
      have hcA : c ∈ A := ⟨hcT, hx3.1⟩
      have hcleb : ∀ t : ℝ, 0 < t →
          Tendsto (fun r : ℝ => ⨍ z in closedBall c (t * r), ‖h z - h c‖) (𝓝[>] 0) (𝓝 0) := by
        by_contra hcon
        exact hx1 ⟨c, ⟨hcA, hcon⟩, rfl⟩
      have hcdens := hx2 (fun hmem => hmem.2 ⟨c, hcT, rfl⟩)
      exact ⟨_, hblowup M θ hM hθ (G p) K hK (T p) (hTmeas p) (κ p) (hκ p) (hreg p) (hlow p) h hh
        hhint c hcT hx3.1 hcleb hcdens⟩
    have hMcov : M ⊆ N ∪ ⋃ p, M ∩ G p '' T p := by
      intro x hx
      rcases hcov hx with h0 | h1
      · exact Or.inl h0
      · obtain ⟨p, hp⟩ := mem_iUnion.1 h1
        exact Or.inr (mem_iUnion.2 ⟨p, hx, hp⟩)
    refine ae_restrict_of_ae_restrict_of_subset hMcov ?_
    rw [ae_restrict_union_iff]
    refine ⟨?_, (ae_restrict_iUnion_iff _ _).2 hp⟩
    rw [Measure.restrict_eq_zero.2 hN, ae_zero]
    exact Filter.eventually_bot
  intro U M θ hU hMU hMm hrect hpos hint
  set μ := (μHE[m + 1] : Measure (Eucl P)) with hμ
  obtain ⟨W, hWcc, hWcov⟩ := exists_compactlyContainedOpen_exhaustion P U hU
  have hloc : ∀ q, ∀ᵐ x ∂μ.restrict (M ∩ W q), ∃ V : Submodule ℝ (Eucl P),
      HasWeightedApproximateTangentSpaceAt (m + 1) M θ x V := by
    intro q
    obtain ⟨hWo, hWc, hWU⟩ := hWcc q
    have hMq : NullMeasurableSet (M ∩ W q) μ := hMm.inter hWo.measurableSet.nullMeasurableSet
    obtain ⟨M', hM'sub, hM'meas, hM'ae⟩ := hMq.exists_measurable_subset_ae_eq
    have hθM' : IntegrableOn θ M' μ :=
      (hint _ hWc hWU).mono_set (hM'sub.trans (inter_subset_inter_right _ subset_closure))
    have hcore := hcore M' θ hM'meas hθM' (hrect.mono (hM'sub.trans inter_subset_left))
    rw [← Measure.restrict_congr_set hM'ae]
    filter_upwards [hcore, ae_restrict_mem hM'meas] with x hx hxM'
    obtain ⟨V, hV⟩ := hx
    refine ⟨V, hasWeightedApproximateTangentSpaceAt_congr_on_open P (m + 1) M' M θ θ x (W q) hWo
      (hM'sub hxM').2 ?_ (Eventually.of_forall fun _ => rfl) rfl V hV⟩
    refine measure_mono_null ?_ (ae_eq_set.1 hM'ae).2
    rintro y ⟨hy | hy, hyW⟩
    · exact absurd (hM'sub hy.1).1 hy.2
    · exact ⟨⟨hy.1, hyW⟩, hy.2⟩
  have hcov : M ⊆ ⋃ q, M ∩ W q := by
    intro x hx
    obtain ⟨i, hi⟩ := hWcov {x} isCompact_singleton (singleton_subset_iff.2 (hMU hx))
    exact mem_iUnion.2 ⟨i, hx, hi rfl⟩
  exact ae_restrict_of_ae_restrict_of_subset hcov ((ae_restrict_iUnion_iff _ _).2 hloc)

private theorem orientation : ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ T : CurrentOn U (m + 1), (∀ W, IsCompactlyContainedOpen W U → T.boundary.massOn W < ∞) → ∀ (M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) (m + 1)), M ⊆ U → NullMeasurableSet M (μHE[m + 1] : Measure (Eucl P)) → CountablyRectifiable (m + 1) M → (∀ x ∈ M, 0 < θ x) → (∀ K : Set (Eucl P), IsCompact K → K ⊆ U → IntegrableOn θ (M ∩ K) (μHE[m + 1] : Measure (Eucl P))) → AEStronglyMeasurable ξ ((μHE[m + 1] : Measure (Eucl P)).restrict M) → (∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∑ α : IncreasingMultiIndex (m + 1) P, (euclideanNVectorCoordinate (ξ x) α) ^ 2 = 1) → (∀ ω : TestFormOn U (m + 1), T ω = rectifiableCurrentIntegral (m + 1) M θ ξ ω) → ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∃ τ : Fin (m + 1) → Eucl P, Orthonormal ℝ τ ∧ HasWeightedApproximateTangentSpaceAt (m + 1) M θ x (Submodule.span ℝ (range τ)) ∧ (ξ x = simpleNVector τ ∨ ξ x = -simpleNVector τ) := by
  intro P m
  classical
  have hLA : ∀ (w : NVector (Eucl P) (m + 1)) (L : Submodule ℝ (Eucl P)),
      Module.finrank ℝ L = m + 1 →
      (∑ α : IncreasingMultiIndex (m + 1) P, (euclideanNVectorCoordinate w α) ^ 2 = 1) →
      (∀ a : Eucl P →L[ℝ] ℝ, (∀ z ∈ L, a z = 0) → ∀ β : Covector (Eucl P) m,
        w (ContinuousAlternatingMap.alternatizeUncurryFin (a.smulRight β)) = 0) →
      ∃ τ : Fin (m + 1) → Eucl P, Orthonormal ℝ τ ∧ Submodule.span ℝ (range τ) = L ∧
        (w = simpleNVector τ ∨ w = -simpleNVector τ) := by
    intro w L hL hw hvan
    classical
    have hnP : m + 1 ≤ P := by
      have := Submodule.finrank_le L
      rwa [hL, finrank_euclideanSpace_fin] at this
    let v : OrthonormalBasis (Fin (m + 1)) ℝ L := (stdOrthonormalBasis ℝ L).reindex (finCongr hL)
    let τ : Fin (m + 1) → Eucl P := fun k => ((v k : L) : Eucl P)
    have hτon : Orthonormal ℝ τ := v.orthonormal.comp_linearIsometry L.subtypeₗᵢ
    have hτspan : Submodule.span ℝ (range τ) = L := by
      have hr : range τ = L.subtype '' range (fun k => v k) := by
        rw [← range_comp]; rfl
      have htop : Submodule.span ℝ (range (fun k => v k)) = ⊤ := by
        simpa using v.toBasis.span_eq
      rw [hr, Submodule.span_image, htop, Submodule.map_top, Submodule.range_subtype]
    let β₀ : IncreasingMultiIndex (m + 1) P := Fin.castLEOrderEmb hnP
    obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin P) ℝ (Eucl P), ∀ k, b (β₀ k) = τ k := by
      let v' : Fin P → Eucl P := fun i => if h : (i : ℕ) < m + 1 then τ ⟨i, h⟩ else 0
      have hs : Orthonormal ℝ ({i : Fin P | (i : ℕ) < m + 1}.domRestrict v') := by
        have he : Function.Injective
            (fun i : {i : Fin P | (i : ℕ) < m + 1} => (⟨(i : Fin P), i.2⟩ : Fin (m + 1))) := by
          intro i j hij
          apply Subtype.ext
          apply Fin.ext
          simpa using congrArg Fin.val hij
        have heq : {i : Fin P | (i : ℕ) < m + 1}.domRestrict v' =
            τ ∘ (fun i : {i : Fin P | (i : ℕ) < m + 1} => (⟨(i : Fin P), i.2⟩ : Fin (m + 1))) := by
          funext i
          have hi : ((i : Fin P) : ℕ) < m + 1 := i.2
          simp only [Set.domRestrict, v', Function.comp_apply]
          rw [dite_eq_left hi]
        rw [heq]
        exact hτon.comp _ he
      obtain ⟨b, hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simp)
      refine ⟨b, fun k => ?_⟩
      have hk : ((β₀ k : Fin P) : ℕ) < m + 1 := k.isLt
      rw [hb (β₀ k) hk]
      simp only [v']
      rw [dite_eq_left hk]
      rfl
    let R : Eucl P →L[ℝ] Eucl P :=
      (b.repr.toContinuousLinearEquiv : Eucl P →L[ℝ] EuclideanSpace ℝ (Fin P))
    have hR : R = (b.repr.toContinuousLinearEquiv : Eucl P →L[ℝ] EuclideanSpace ℝ (Fin P)) := rfl
    let dτ : Fin P → (Eucl P →L[ℝ] ℝ) := fun i => (EuclideanSpace.proj i).comp R
    have hdτ : ∀ i z, dτ i z = inner ℝ (b i) z := fun i z => b.repr_apply_apply z i
    have hdτb : ∀ i j, dτ i (b j) = if i = j then 1 else 0 := by
      intro i j
      rw [hdτ, orthonormal_iff_ite.mp b.orthonormal i j]
    have hexp : ∀ ω : Covector (Eucl P) (m + 1), ω = ∑ β : IncreasingMultiIndex (m + 1) P,
        ω (fun j => b (β j)) • wedgeCovectors (m + 1) (fun j => dτ (β j)) := by
      intro ω
      let S : Eucl P →L[ℝ] Eucl P :=
        (b.repr.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin P) →L[ℝ] Eucl P)
      have hS : S = (b.repr.symm.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin P) →L[ℝ] Eucl P) := rfl
      have h1 := covector_eq_sum_euclideanCovectorCoordinate_smul_wedge P (m + 1)
        (ContinuousAlternatingMap.compContinuousLinearMapCLM S ω)
      have h2 : ω = ContinuousAlternatingMap.compContinuousLinearMapCLM R (ContinuousAlternatingMap.compContinuousLinearMapCLM S ω) := by
        ext u
        simp [ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, hS, hR, Function.comp_def]
      conv_lhs => rw [h2, h1]
      rw [map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_smul, compContinuousLinearMapCLM_wedgeCovectors]
      congr 1
      simp [euclideanCovectorCoordinate, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, hS, Function.comp_def,
        b.repr_symm_single]
    have hdτL : ∀ i : Fin P, m + 1 ≤ (i : ℕ) → ∀ z ∈ L, dτ i z = 0 := by
      intro i hi z hz
      have hle : Submodule.span ℝ (range τ) ≤ LinearMap.ker (dτ i : Eucl P →ₗ[ℝ] ℝ) := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        have hik : i ≠ β₀ k := by
          intro h
          have h' : (i : ℕ) = (k : ℕ) := congrArg Fin.val h
          omega
        simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        rw [← hb k, hdτb, ite_eq_right hik]
      have := hle (hτspan ▸ hz)
      simpa using this
    have hperm : ∀ (γ : Fin (m + 1) → (Eucl P →L[ℝ] ℝ)) (σ : Equiv.Perm (Fin (m + 1))),
        wedgeCovectors (m + 1) (γ ∘ σ) =
          ((Equiv.Perm.sign σ : ℤ) : ℝ) • wedgeCovectors (m + 1) γ := by
      intro γ σ
      ext u
      rw [ContinuousAlternatingMap.smul_apply, wedgeCovectors_apply_det, wedgeCovectors_apply_det,
        smul_eq_mul]
      exact Matrix.det_permute σ (Matrix.of fun i j => γ i (u j))
    have hzero : ∀ β : IncreasingMultiIndex (m + 1) P, β ≠ β₀ →
        w (wedgeCovectors (m + 1) (fun j => dτ (β j))) = 0 := by
      intro β hβ
      have hlast : m + 1 ≤ ((β (Fin.last m) : Fin P) : ℕ) := by
        by_contra hcon
        rw [not_le] at hcon
        apply hβ
        rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
        have hsub : range β ⊆ range β₀ := by
          rintro _ ⟨k, rfl⟩
          have hk : ((β k : Fin P) : ℕ) < m + 1 :=
            lt_of_le_of_lt (β.monotone (Fin.le_last k)) hcon
          exact ⟨⟨β k, hk⟩, Fin.ext rfl⟩
        exact Set.eq_of_subset_of_ncard_le hsub
          (by rw [Set.ncard_range_of_injective β₀.injective,
            Set.ncard_range_of_injective β.injective]) (Set.finite_range _)
      let γ : Fin (m + 1) → (Eucl P →L[ℝ] ℝ) :=
        Fin.cons (dτ (β (Fin.last m))) (fun k => dτ (β (Fin.castSucc k)))
      have hrot : (fun j => dτ (β j)) = γ ∘ finRotate (m + 1) := by
        have h := Fin.snoc_eq_cons_rotate (Fin.init (fun j => dτ (β j))) (dτ (β (Fin.last m)))
        rw [Fin.snoc_init_self] at h
        exact h
      have hγw : wedgeCovectors (m + 1) γ = ContinuousAlternatingMap.alternatizeUncurryFin
          ((dτ (β (Fin.last m))).smulRight
            (wedgeCovectors m (fun k => dτ (β (Fin.castSucc k))))) := rfl
      rw [hrot, hperm, map_smul, hγw,
        hvan _ (hdτL _ hlast) (wedgeCovectors m (fun k => dτ (β (Fin.castSucc k)))), smul_zero]
    have hbτ : (fun j => b (β₀ j)) = τ := funext hb
    let c := w (wedgeCovectors (m + 1) (fun j => dτ (β₀ j)))
    have hwc : w = c • simpleNVector τ := by
      ext ω
      rw [smul_apply, simpleNVector_apply, smul_eq_mul]
      conv_lhs => rw [hexp ω]
      rw [map_sum, Finset.sum_eq_single β₀]
      · rw [map_smul, smul_eq_mul, hbτ, mul_comm]
      · intro β _ hβ
        rw [map_smul, hzero β hβ, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hnorm1 : ∑ α : IncreasingMultiIndex (m + 1) P,
        (wedgeCovectors (m + 1) (fun j => EuclideanSpace.proj (α j)) τ) ^ 2 = 1 := by
      let Θ := wedgeCovectors (m + 1) (fun j => dτ (β₀ j))
      have hΘ : Θ = wedgeCovectors (m + 1) (fun j => dτ (β₀ j)) := rfl
      have h1 := covector_eq_sum_euclideanCovectorCoordinate_smul_wedge P (m + 1) Θ
      have h2 : Θ τ = 1 := by
        rw [hΘ, wedgeCovectors_apply_det]
        convert Matrix.det_one (n := Fin (m + 1)) (R := ℝ)
        ext i j
        rw [Matrix.of_apply, ← hb j, hdτb, Matrix.one_apply]
        simp [β₀.injective.eq_iff]
      have h3 : ∀ α : IncreasingMultiIndex (m + 1) P, euclideanCovectorCoordinate Θ α =
          wedgeCovectors (m + 1) (fun j => EuclideanSpace.proj (α j)) τ := by
        intro α
        rw [euclideanCovectorCoordinate, hΘ, wedgeCovectors_apply_det, wedgeCovectors_apply_det,
          ← Matrix.det_transpose]
        congr 1
        ext i j
        rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, hdτ, hb,
          EuclideanSpace.inner_single_right]
        simp
      calc ∑ α : IncreasingMultiIndex (m + 1) P,
            (wedgeCovectors (m + 1) (fun j => EuclideanSpace.proj (α j)) τ) ^ 2
          = ∑ α : IncreasingMultiIndex (m + 1) P, euclideanCovectorCoordinate Θ α *
              wedgeCovectors (m + 1) (fun j => EuclideanSpace.proj (α j)) τ := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [h3, sq]
        _ = Θ τ := by
            conv_rhs => rw [h1]
            rw [ContinuousAlternatingMap.sum_apply]
            simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        _ = 1 := h2
    have hc2 : c ^ 2 = 1 := by
      rw [hwc] at hw
      simp only [euclideanNVectorCoordinate, smul_apply, simpleNVector_apply,
        smul_eq_mul, mul_pow] at hw
      rwa [← Finset.mul_sum, hnorm1, mul_one] at hw
    refine ⟨τ, hτon, hτspan, ?_⟩
    have hcc : c * c = 1 := by rw [← sq]; exact hc2
    rcases mul_self_eq_one_iff.mp hcc with h | h
    · left
      rw [hwc, h, one_smul]
    · right
      rw [hwc, h]
      ext ω
      simp only [smul_apply, neg_apply, simpleNVector_apply, smul_eq_mul,
        neg_one_mul]
  have hnormsmul : ∀ (t : ℝ) (α : Covector (Eucl P) m),
      euclideanCovectorNorm (t • α) = |t| * euclideanCovectorNorm α := by
    intro t α
    unfold euclideanCovectorNorm
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg t), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs
    · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
    · simp
  have hξbd : ∀ w : NVector (Eucl P) (m + 1),
      ∑ α : IncreasingMultiIndex (m + 1) P, (euclideanNVectorCoordinate w α) ^ 2 = 1 →
      ‖w‖ ≤ (Fintype.card (IncreasingMultiIndex (m + 1) P) : ℝ) := by
    intro w hw
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ω => ?_
    have hω := congrArg w (covector_eq_sum_euclideanCovectorCoordinate_smul_wedge P (m + 1) ω)
    rw [map_sum] at hω
    rw [hω]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ α : IncreasingMultiIndex (m + 1) P, ‖w (euclideanCovectorCoordinate ω α •
            wedgeCovectors (m + 1) fun j => EuclideanSpace.proj (α j))‖
        ≤ ∑ _α : IncreasingMultiIndex (m + 1) P, ‖ω‖ := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [map_smul, smul_eq_mul, norm_mul]
          have h1 : ‖euclideanCovectorCoordinate ω α‖ ≤ ‖ω‖ := by
            have h := ω.le_opNorm (fun j => EuclideanSpace.single (α j) (1 : ℝ))
            simpa [euclideanCovectorCoordinate, PiLp.norm_single] using h
          have h2 : ‖w (wedgeCovectors (m + 1) fun j => EuclideanSpace.proj (α j))‖ ≤ 1 := by
            have hle : (euclideanNVectorCoordinate w α) ^ 2 ≤ 1 := hw ▸
              Finset.single_le_sum (fun β _ => sq_nonneg (euclideanNVectorCoordinate w β))
                (Finset.mem_univ α)
            rw [Real.norm_eq_abs]
            exact (sq_le_one_iff_abs_le_one _).1 hle
          calc ‖euclideanCovectorCoordinate ω α‖ *
                ‖w (wedgeCovectors (m + 1) fun j => EuclideanSpace.proj (α j))‖
              ≤ ‖ω‖ * 1 := mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
            _ = ‖ω‖ := mul_one _
      _ = (Fintype.card (IncreasingMultiIndex (m + 1) P) : ℝ) * ‖ω‖ := by simp
  have hblow : ∀ (x : Eucl P) (r : ℝ), 0 < r → ∀ (S : Set (Eucl P)) (F : Eucl P → ℝ),
      ∫ y in blowUp x r '' S, F y ∂(μHE[m + 1] : Measure (Eucl P)) =
        (r ^ (m + 1))⁻¹ * ∫ z in S, F (blowUp x r z) ∂(μHE[m + 1] : Measure (Eucl P)) := by
    intro x r hr S F
    set μ := (μHE[m + 1] : Measure (Eucl P)) with hμ
    let e : Eucl P ≃ₜ Eucl P :=
      (Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
    have he : (e : Eucl P → Eucl P) = blowUp x r := rfl
    have hemb : MeasurableEmbedding (blowUp x r) := he ▸ e.measurableEmbedding
    have himg : ∀ Z : Set (Eucl P), μ (blowUp x r '' Z) =
        ((‖r⁻¹‖₊ ^ (m + 1) : ℝ≥0) : ℝ≥0∞) * μ Z := by
      open scoped Pointwise in
      intro Z
      have h1 : blowUp x r '' Z = r⁻¹ • (IsometryEquiv.subRight x '' Z) := by
        rw [← Set.image_smul, Set.image_image]
        rfl
      rw [h1, hμ, Measure.euclideanHausdorffMeasure_smul₀ _ (inv_ne_zero hr.ne'),
        (IsometryEquiv.subRight x).isometry.euclideanHausdorffMeasure_image]
      rfl
    have hmeas : μ.restrict (blowUp x r '' S) =
        (‖r⁻¹‖₊ ^ (m + 1)) • Measure.map (blowUp x r) (μ.restrict S) := by
      ext T hT
      rw [Measure.restrict_apply hT, Measure.smul_apply, Measure.map_apply hemb.measurable hT,
        Measure.restrict_apply (hemb.measurable hT), ← Set.image_preimage_inter, himg]
      rfl
    rw [hmeas, integral_smul_nnreal_measure, hemb.integral_map, NNReal.smul_def, smul_eq_mul]
    congr 1
    rw [NNReal.coe_pow, coe_nnnorm, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_pow]
  have hdens : ∀ (κ : Measure (Eucl P)) (x : Eucl P),
      dimensionalUpperDensity κ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x < ⊤ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
        κ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ (m + 1)) := by
    intro κ x hx
    obtain ⟨c, hc1, hc2⟩ := exists_between hx
    have hω0 : realUnitBallVolume ((m + 1 : ℕ) : ℝ) (by positivity) ≠ 0 :=
      (realUnitBallVolume_pos (Nat.cast_nonneg _)).ne'
    have hωtop : realUnitBallVolume ((m + 1 : ℕ) : ℝ) (by positivity) ≠ ⊤ :=
      realUnitBallVolume_ne_top _ (by positivity)
    refine ⟨(c * realUnitBallVolume ((m + 1 : ℕ) : ℝ) (by positivity)).toReal,
      ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hc1, self_mem_nhdsWithin] with r hr hr0
    have hr0' : (0 : ℝ) < r := hr0
    simp only [dimensionalDensityQuotient,
      Measure.toOuterMeasure_apply, univ_inter] at hr
    rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hr0'.le] at hr
    rw [ENNReal.div_lt_iff
      (Or.inl (mul_ne_zero hω0 (ENNReal.ofReal_pos.2 (pow_pos hr0' _)).ne'))
      (Or.inl (ENNReal.mul_ne_top hωtop ENNReal.ofReal_ne_top))] at hr
    calc κ (closedBall x r)
        ≤ c * (realUnitBallVolume ((m + 1 : ℕ) : ℝ) (by positivity) *
            ENNReal.ofReal (r ^ (m + 1))) := hr.le
      _ = ENNReal.ofReal ((c * realUnitBallVolume
            ((m + 1 : ℕ) : ℝ) (by positivity)).toReal * r ^ (m + 1)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ENNReal.mul_ne_top hc2.ne hωtop), mul_assoc]
  intro U hU T hbd M θ ξ hMU hMm hrect hpos hint hξm hξn hT
  set μ := (μHE[m + 1] : Measure (Eucl P)) with hμ
  obtain ⟨W, hWcc, hWcov⟩ := exists_compactlyContainedOpen_exhaustion P U hU
  obtain ⟨ν, hν⟩ :=
    (mass_measure_representation P m U hU T.boundary hbd).1
  have htan := weighted_tangent_ae P m U M θ hU hMU hMm hrect hpos hint
  have hloc : ∀ q, ∀ᵐ x ∂μ.restrict (M ∩ W q), ∃ τ : Fin (m + 1) → Eucl P, Orthonormal ℝ τ ∧
      HasWeightedApproximateTangentSpaceAt (m + 1) M θ x (Submodule.span ℝ (range τ)) ∧
      (ξ x = simpleNVector τ ∨ ξ x = -simpleNVector τ) := by
    intro q
    obtain ⟨hVo, hVc, hVcU⟩ := hWcc q
    set V := W q with hVdef
    have hVU : V ⊆ U := subset_closure.trans hVcU
    have hMV : NullMeasurableSet (M ∩ V) μ := hMm.inter hVo.measurableSet.nullMeasurableSet
    have hθV : IntegrableOn θ (M ∩ V) μ :=
      (hint _ hVc hVcU).mono_set (inter_subset_inter_right _ subset_closure)
    have hθm : AEMeasurable (fun y => ENNReal.ofReal (θ y)) (μ.restrict (M ∩ V)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hθV.aestronglyMeasurable.aemeasurable
    set μq : Measure (Eucl P) :=
      (μ.restrict (M ∩ V)).withDensity (fun y => ENNReal.ofReal (θ y)) with hμq
    have : IsFiniteMeasure μq := by
      refine ⟨?_⟩
      rw [hμq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hθV.2
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    have hac : μ.restrict (M ∩ V) ≪ μq := withDensity_absolutelyContinuous' hθm (by
      filter_upwards [ae_restrict_mem₀ hMV] with y hy
      exact (ENNReal.ofReal_pos.2 (hpos y hy.1)).ne')
    have hμqac : μq ≪ μ.restrict M :=
      (withDensity_absolutelyContinuous _ _).trans
        (Measure.absolutelyContinuous_of_le (Measure.restrict_mono inter_subset_left le_rfl))
    have hμq_int : ∀ F : Eucl P → ℝ, (∀ y ∉ V, F y = 0) →
        ∫ y in M, θ y * F y ∂μ = ∫ y, F y ∂μq := by
      intro F hF
      rw [hμq, integral_withDensity_eq_integral_toReal_smul₀ hθm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have h1 : ∫ y in M ∩ V, θ y * F y ∂μ = ∫ y in M, θ y * F y ∂μ := by
        rw [inter_comm, ← Measure.restrict_restrict hVo.measurableSet]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hF y hy, mul_zero]
      rw [← h1]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem₀ hMV] with y hy
      rw [ENNReal.toReal_ofReal (hpos y hy.1).le, smul_eq_mul]
    have hξq : Integrable ξ μq := Integrable.of_bound (hξm.mono_ac hμqac) _ (by
      filter_upwards [hμqac.ae_le hξn] with y hy
      exact hξbd _ hy)
    have hleb : ∀ᵐ x ∂μq,
        Tendsto (fun r => ⨍ y in closedBall x r, ‖ξ y - ξ x‖ ∂μq) (𝓝[>] 0) (𝓝 0) := by
      filter_upwards [(Besicovitch.vitaliFamily μq).ae_tendsto_average_norm_sub
        hξq.locallyIntegrable] with x hx
      exact hx.comp (Besicovitch.tendsto_filterAt μq x)
    have hdμ : ∀ᵐ x ∂μ, dimensionalUpperDensity μq.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x < ⊤ := by
      have h := density_comparison P (m + 1) μq
        {x | dimensionalUpperDensity μq.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x = ⊤} univ ⊤
        isOpen_univ (subset_univ _) (fun x hx => le_of_eq hx.symm)
      have h0 : μ {x | dimensionalUpperDensity μq.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x = ⊤} =
          0 := by
        by_contra hne
        rw [ENNReal.top_mul hne] at h
        exact (measure_lt_top μq univ).ne (top_le_iff.mp h)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
      exact lt_top_iff_ne_top.2 hx
    have hdν : ∀ᵐ x ∂μ, x ∈ V →
        dimensionalUpperDensity ν.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x < ⊤ := by
      have h := density_comparison P (m + 1) ν
        {x | x ∈ V ∧ dimensionalUpperDensity ν.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x = ⊤} V ⊤
        hVo (fun x hx => hx.1) (fun x hx => le_of_eq hx.2.symm)
      have hνV : ν V < ⊤ := by
        rw [hν.2 V (hWcc q)]
        exact hbd V (hWcc q)
      have h0 : μ {x | x ∈ V ∧
          dimensionalUpperDensity ν.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x = ⊤} = 0 := by
        by_contra hne
        rw [ENNReal.top_mul hne] at h
        exact hνV.ne (top_le_iff.mp h)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxV
      exact lt_top_iff_ne_top.2 fun h => hx ⟨hxV, h⟩
    have hpoint : ∀ x ∈ V, 0 < θ x → ∀ L : Submodule ℝ (Eucl P),
        HasWeightedApproximateTangentSpaceAt (m + 1) M θ x L →
        Tendsto (fun r => ⨍ y in closedBall x r, ‖ξ y - ξ x‖ ∂μq) (𝓝[>] 0) (𝓝 0) →
        ∀ Cμ : ℝ, 0 ≤ Cμ →
        (∀ᶠ r in 𝓝[>] (0 : ℝ), μq (closedBall x r) ≤ ENNReal.ofReal (Cμ * r ^ (m + 1))) →
        ∀ Cν : ℝ, 0 ≤ Cν →
        (∀ᶠ r in 𝓝[>] (0 : ℝ), ν (closedBall x r) ≤ ENNReal.ofReal (Cν * r ^ (m + 1))) →
        ∀ a : Eucl P →L[ℝ] ℝ, (∀ z ∈ L, a z = 0) → ∀ β : Covector (Eucl P) m,
          ξ x (ContinuousAlternatingMap.alternatizeUncurryFin (a.smulRight β)) = 0 := by
      intro x hxV hθx L hL hleb Cμ hCμ0 hCμ Cν hCν0 hCν a ha β
      obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hVo x hxV
      have hδV : closedBall x (ε / 2) ⊆ V := (closedBall_subset_ball (half_lt_self hε)).trans hεV
      let ϕ : ContDiffBump (0 : Eucl P) := ⟨1, 2, one_pos, one_lt_two⟩
      let Ψ : EuclideanForm (Eucl P) m := fun z => (a z * ϕ z) • β
      have hΨ : Ψ = fun z => (a z * ϕ z) • β := rfl
      have hΨsm : IsSmoothForm Ψ := (a.contDiff.mul ϕ.contDiff).smul contDiff_const
      have hΨsupp : tsupport Ψ ⊆ closedBall 0 2 := by
        have hsub : Function.support Ψ ⊆ Function.support ϕ := fun z hz h0 => hz (by simp [hΨ, h0])
        exact (closure_mono hsub).trans ϕ.tsupport_eq.subset
      have hΨtest : IsTestForm Ψ :=
        ⟨hΨsm, (isCompact_closedBall 0 2).of_isClosed_subset (isClosed_tsupport _) hΨsupp⟩
      let Ω : EuclideanForm (Eucl P) (m + 1) := extDeriv Ψ
      have hΩtest : IsTestForm Ω := extDeriv_isTestForm hΨtest
      have hΩcont : Continuous Ω := hΩtest.1.continuous
      have hΩzero : ∀ z : Eucl P, 2 < ‖z‖ → Ω z = 0 := by
        intro z hz
        refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
        have h2 := hΨsupp (tsupport_extDeriv_subset Ψ hmem)
        rw [mem_closedBall_zero_iff] at h2
        linarith
      obtain ⟨CΩ, hCΩ⟩ := hΩcont.bounded_above_of_compact_support hΩtest.2
      have hCΩ0 : 0 ≤ CΩ := (norm_nonneg _).trans (hCΩ 0)
      have hΩL : ∀ z ∈ L,
          Ω z = ϕ z • ContinuousAlternatingMap.alternatizeUncurryFin (a.smulRight β) := by
        intro z hz
        have hd : HasFDerivAt Ψ ((a z • fderiv ℝ ϕ z + ϕ z • a).smulRight β) z :=
          (a.hasFDerivAt.mul
            ((ϕ.contDiff (n := 1)).differentiable (by simp) z).hasFDerivAt).smul_const β
        change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ Ψ z) = _
        rw [hd.fderiv, ha z hz, zero_smul, zero_add,
          ← ContinuousAlternatingMap.alternatizeUncurryFin_smul]
        congr 1
        ext v
        simp [smul_smul]
      let A : ℝ → Eucl P → Eucl P := fun r y => r⁻¹ • (y - x)
      have hA : A = fun r y => r⁻¹ • (y - x) := rfl
      let ψ : ℝ → EuclideanForm (Eucl P) m := fun r y => r • Ψ (A r y)
      have hψ : ψ = fun r y => r • Ψ (A r y) := rfl
      have hAnorm : ∀ r : ℝ, 0 < r → ∀ y, ‖A r y‖ = ‖y - x‖ / r := by
        intro r hr y
        rw [hA, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_eq_div]
      have hAcont : ∀ r : ℝ, Continuous (A r) := fun r => by
        simp only [hA]
        fun_prop
      have hψsupp : ∀ r : ℝ, 0 < r → tsupport (ψ r) ⊆ closedBall x (2 * r) := by
        intro r hr
        refine closure_minimal (fun y hy => ?_) isClosed_closedBall
        have hΨy : Ψ (A r y) ≠ 0 := fun h => hy (by simp only [hψ, h, smul_zero])
        have h2 := hΨsupp (subset_tsupport _ hΨy)
        rw [mem_closedBall_zero_iff, hAnorm r hr, div_le_iff₀ hr] at h2
        rw [mem_closedBall, dist_eq_norm]
        linarith
      have hψtest : ∀ r : ℝ, 0 < r → IsTestForm (ψ r) := by
        intro r hr
        refine ⟨?_, (isCompact_closedBall x (2 * r)).of_isClosed_subset (isClosed_tsupport _)
          (hψsupp r hr)⟩
        exact (hΨsm.comp ((contDiff_id.sub (contDiff_const (c := x))).const_smul r⁻¹)).const_smul r
      have hdψ : ∀ r : ℝ, 0 < r → ∀ y, extDeriv (ψ r) y = Ω (A r y) := by
        intro r hr y
        have hAd : HasFDerivAt (A r) (r⁻¹ • ContinuousLinearMap.id ℝ (Eucl P)) y :=
          ((hasFDerivAt_id y).sub_const x).const_smul r⁻¹
        have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (A r y)) (A r y) :=
          (hΨsm.differentiable (by simp) _).hasFDerivAt
        have hψd : HasFDerivAt (ψ r)
            (r • (fderiv ℝ Ψ (A r y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (Eucl P))) y :=
          (hΨd.comp y hAd).const_smul r
        have heq : r • (fderiv ℝ Ψ (A r y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (Eucl P)) =
            fderiv ℝ Ψ (A r y) := by
          ext v
          simp [smul_smul, mul_inv_cancel₀ hr.ne']
        change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (ψ r) y) =
          ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ Ψ (A r y))
        rw [hψd.fderiv, heq]
      have hΩA : ∀ r : ℝ, 0 < r → ∀ y, y ∉ closedBall x (2 * r) → Ω (A r y) = 0 := by
        intro r hr y hy
        apply hΩzero
        rw [hAnorm r hr, lt_div_iff₀ hr]
        rw [mem_closedBall, dist_eq_norm, not_le] at hy
        linarith
      have hψnorm : ∀ r : ℝ, 0 < r → ∀ y,
          euclideanCovectorNorm (ψ r y) ≤ 2 * r * ‖a‖ * euclideanCovectorNorm β := by
        intro r hr y
        have h1 : ψ r y = (r * (a (A r y) * ϕ (A r y))) • β := by
          simp only [hψ, hΨ, smul_smul]
        have hz : |a (A r y) * ϕ (A r y)| ≤ 2 * ‖a‖ := by
          by_cases h0 : ϕ (A r y) = 0
          · rw [h0, mul_zero, abs_zero]
            positivity
          · have hlt : ‖A r y‖ < 2 := by
              have hmem : A r y ∈ Function.support ϕ := h0
              rw [ϕ.support_eq, mem_ball_zero_iff] at hmem
              exact hmem
            rw [abs_mul, abs_of_nonneg ϕ.nonneg]
            have ha' : |a (A r y)| ≤ ‖a‖ * ‖A r y‖ := by
              rw [← Real.norm_eq_abs]
              exact a.le_opNorm _
            calc |a (A r y)| * ϕ (A r y) ≤ (‖a‖ * ‖A r y‖) * 1 :=
                  mul_le_mul ha' ϕ.le_one ϕ.nonneg (by positivity)
              _ ≤ 2 * ‖a‖ := by
                rw [mul_one, mul_comm]
                exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg a)
        rw [h1, hnormsmul, abs_mul, abs_of_pos hr]
        have hβ0 := euclideanCovectorNorm_nonneg β
        calc r * |a (A r y) * ϕ (A r y)| * euclideanCovectorNorm β
            ≤ r * (2 * ‖a‖) * euclideanCovectorNorm β :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hr.le) hβ0
          _ = 2 * r * ‖a‖ * euclideanCovectorNorm β := by ring
      let I : ℝ → ℝ := fun r => ∫ y, ξ y (Ω (A r y)) ∂μq
      let I₀ : ℝ → ℝ := fun r => ∫ y, ξ x (Ω (A r y)) ∂μq
      have hvanV : ∀ r : ℝ, 0 < r → 2 * r ≤ ε / 2 → ∀ y, y ∉ V → Ω (A r y) = 0 :=
        fun r hr hrε y hy => hΩA r hr y fun h => hy (hδV (closedBall_subset_closedBall hrε h))
      have hscale : ∀ c : ℝ, 0 < c → Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝[>] 0) := by
        intro c hc
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hcont : Continuous fun r : ℝ => c * r := by fun_prop
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact mul_pos hc hr
      have hbdry : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          |I r| ≤ Cν * (4 * r) ^ (m + 1) * (2 * r * ‖a‖ * euclideanCovectorNorm β) := by
        filter_upwards [(hscale 4 four_pos).eventually hCν,
          Ioo_mem_nhdsGT (show (0 : ℝ) < ε / 8 by positivity)] with r hrν hr
        obtain ⟨hr0, hrε⟩ := hr
        have h4ε : 4 * r ≤ ε / 2 := by linarith
        have hmem : ψ r ∈ testFormOnSubmodule U m :=
          show IsTestForm (ψ r) ∧ tsupport (ψ r) ⊆ U from ⟨hψtest r hr0, (hψsupp r hr0).trans
            ((closedBall_subset_closedBall (by linarith)).trans (hδV.trans hVU))⟩
        have hval : T.boundary ⟨ψ r, hmem⟩ = I r := by
          rw [CurrentOn.boundary_apply, hT, rectifiableCurrentIntegral]
          have hω : ∀ y, ((extDerivTestOn U m ⟨ψ r, hmem⟩ : TestFormOn U (m + 1)) :
              EuclideanForm (Eucl P) (m + 1)) y = Ω (A r y) := hdψ r hr0
          simp only [hω]
          exact hμq_int (fun y => ξ y (Ω (A r y)))
            fun y hy => by rw [hvanV r hr0 (by linarith) y hy, map_zero]
        have hcc : IsCompactlyContainedOpen (ball x (4 * r)) U :=
          ⟨isOpen_ball, (isCompact_closedBall x (4 * r)).of_isClosed_subset isClosed_closure
            closure_ball_subset_closedBall,
            closure_ball_subset_closedBall.trans
              ((closedBall_subset_closedBall h4ε).trans (hδV.trans hVU))⟩
        rw [← hval]
        refine abs_apply_le_of_massOn_le P m U (ball x (4 * r)) T.boundary
          ⟨ψ r, hmem⟩ (Cν * (4 * r) ^ (m + 1)) _ (by positivity) ?_ ?_ (hψnorm r hr0)
        · rw [← hν.2 _ hcc]
          exact (measure_mono ball_subset_closedBall).trans hrν
        · exact (hψsupp r hr0).trans (closedBall_subset_ball (by linarith))
      let f : CompactlySupportedContinuousMap (Eucl P) ℝ :=
        ⟨⟨fun z => ξ x (Ω z), (ξ x).continuous.comp hΩcont⟩, hΩtest.2.comp_left (map_zero (ξ x))⟩
      have hmain : Tendsto (fun r => (r ^ (m + 1))⁻¹ * I₀ r) (𝓝[>] 0)
          (𝓝 (θ x * ∫ z in (L : Set (Eucl P)), f z ∂μ)) := by
        refine (hL.2 f).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / 4 by positivity)] with r hr
        obtain ⟨hr0, hrε⟩ := hr
        rw [hblow x r hr0 M (fun y => f y * θ (x + r • y))]
        congr 1
        change _ = ∫ y, ξ x (Ω (A r y)) ∂μq
        rw [← hμq_int (fun y => ξ x (Ω (A r y)))
          fun y hy => by rw [hvanV r hr0 (by linarith) y hy, map_zero]]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        change ξ x (Ω (r⁻¹ • (z - x))) * θ (x + r • (r⁻¹ • (z - x))) = θ z * ξ x (Ω (r⁻¹ • (z - x)))
        rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel, mul_comm]
      have hξΩ : ∀ r : ℝ, Integrable (fun y => ξ y (Ω (A r y))) μq := by
        intro r
        have : SecondCountableTopologyEither (Eucl P) (Covector (Eucl P) (m + 1)) :=
          secondCountableTopologyEither_of_left _ _
        refine Integrable.mono' (hξq.norm.mul_const CΩ) ?_ (Eventually.of_forall fun y => ?_)
        · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
            (hξq.aestronglyMeasurable.prodMk (hΩcont.comp (hAcont r)).aestronglyMeasurable)
        · exact ((ξ y).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCΩ _) (norm_nonneg (ξ y)))
      have hxΩ : ∀ r : ℝ, Integrable (fun y => ξ x (Ω (A r y))) μq := fun r =>
        Integrable.of_bound ((ξ x).continuous.comp (hΩcont.comp (hAcont r))).aestronglyMeasurable
          (‖ξ x‖ * CΩ) (Eventually.of_forall fun y =>
            ((ξ x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCΩ _) (norm_nonneg (ξ x))))
      have herr : Tendsto (fun r => (r ^ (m + 1))⁻¹ * (I r - I₀ r)) (𝓝[>] 0) (𝓝 0) := by
        have hlim := (hleb.comp (hscale 2 two_pos)).const_mul (CΩ * Cμ * 2 ^ (m + 1))
        rw [mul_zero] at hlim
        refine squeeze_zero_norm' ?_ hlim
        filter_upwards [(hscale 2 two_pos).eventually hCμ, self_mem_nhdsWithin] with r hrμ hr
        have hr0 : (0 : ℝ) < r := hr
        have hdiff : I r - I₀ r = ∫ y, (ξ y - ξ x) (Ω (A r y)) ∂μq := by
          change (∫ y, ξ y (Ω (A r y)) ∂μq) - ∫ y, ξ x (Ω (A r y)) ∂μq = _
          rw [← integral_sub (hξΩ r) (hxΩ r)]
          rfl
        have hle : ‖∫ y, (ξ y - ξ x) (Ω (A r y)) ∂μq‖ ≤
            ∫ y, CΩ * (closedBall x (2 * r)).indicator (fun y => ‖ξ y - ξ x‖) y ∂μq := by
          refine norm_integral_le_of_norm_le
            (((hξq.sub (integrable_const (ξ x))).norm.indicator
              measurableSet_closedBall).const_mul CΩ)
            (Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ closedBall x (2 * r)
          · rw [indicator_of_mem hy]
            calc ‖(ξ y - ξ x) (Ω (A r y))‖ ≤ ‖ξ y - ξ x‖ * ‖Ω (A r y)‖ := (ξ y - ξ x).le_opNorm _
              _ ≤ ‖ξ y - ξ x‖ * CΩ := mul_le_mul_of_nonneg_left (hCΩ _) (norm_nonneg (ξ y - ξ x))
              _ = CΩ * ‖ξ y - ξ x‖ := mul_comm _ _
          · simp [indicator_of_notMem hy, hΩA r hr0 y hy]
        have hint : ∫ y, CΩ * (closedBall x (2 * r)).indicator (fun y => ‖ξ y - ξ x‖) y ∂μq =
            CΩ * (μq.real (closedBall x (2 * r)) *
              ⨍ y in closedBall x (2 * r), ‖ξ y - ξ x‖ ∂μq) := by
          rw [integral_const_mul, integral_indicator measurableSet_closedBall,
            ← measure_smul_setAverage _ (measure_ne_top μq (closedBall x (2 * r))), smul_eq_mul]
        have hμB : μq.real (closedBall x (2 * r)) ≤ Cμ * (2 * r) ^ (m + 1) := by
          rw [measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) hrμ
        have havg0 : 0 ≤ ⨍ y in closedBall x (2 * r), ‖ξ y - ξ x‖ ∂μq := by
          rw [setAverage_eq]
          exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
            (integral_nonneg fun y => norm_nonneg (ξ y - ξ x))
        simp only [Function.comp_apply]
        rw [norm_mul, norm_inv, norm_pow, Real.norm_eq_abs, abs_of_pos hr0, hdiff]
        calc (r ^ (m + 1))⁻¹ * ‖∫ y, (ξ y - ξ x) (Ω (A r y)) ∂μq‖
            ≤ (r ^ (m + 1))⁻¹ * (CΩ * (μq.real (closedBall x (2 * r)) *
                ⨍ y in closedBall x (2 * r), ‖ξ y - ξ x‖ ∂μq)) := by
              rw [← hint]
              exact mul_le_mul_of_nonneg_left hle (by positivity)
          _ ≤ (r ^ (m + 1))⁻¹ * (CΩ * (Cμ * (2 * r) ^ (m + 1) *
                ⨍ y in closedBall x (2 * r), ‖ξ y - ξ x‖ ∂μq)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hμB havg0) hCΩ0) (by positivity)
          _ = CΩ * Cμ * 2 ^ (m + 1) * ⨍ y in closedBall x (2 * r), ‖ξ y - ξ x‖ ∂μq := by
              have hrn : (r ^ (m + 1))⁻¹ * r ^ (m + 1) = 1 :=
                inv_mul_cancel₀ (pow_ne_zero _ hr0.ne')
              rw [mul_pow]
              linear_combination
                (CΩ * Cμ * 2 ^ (m + 1) * ⨍ y in closedBall x (2 * r), ‖ξ y - ξ x‖ ∂μq) * hrn
      have hlim1 : Tendsto (fun r => (r ^ (m + 1))⁻¹ * I r) (𝓝[>] 0)
          (𝓝 (θ x * ∫ z in (L : Set (Eucl P)), f z ∂μ)) := by
        have h := hmain.add herr
        rw [add_zero] at h
        refine h.congr' (Eventually.of_forall fun r => ?_)
        change (r ^ (m + 1))⁻¹ * I₀ r + (r ^ (m + 1))⁻¹ * (I r - I₀ r) = (r ^ (m + 1))⁻¹ * I r
        ring
      have hlim2 : Tendsto (fun r => (r ^ (m + 1))⁻¹ * I r) (𝓝[>] 0) (𝓝 0) := by
        have hlin : Tendsto
            (fun r : ℝ => Cν * 4 ^ (m + 1) * (2 * ‖a‖ * euclideanCovectorNorm β) * r)
            (𝓝[>] 0) (𝓝 0) := by
          have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          simpa using h0.const_mul (Cν * 4 ^ (m + 1) * (2 * ‖a‖ * euclideanCovectorNorm β))
        refine squeeze_zero_norm' ?_ hlin
        filter_upwards [hbdry, self_mem_nhdsWithin] with r hr hr0
        have hr0' : (0 : ℝ) < r := hr0
        rw [norm_mul, norm_inv, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr0']
        calc (r ^ (m + 1))⁻¹ * |I r|
            ≤ (r ^ (m + 1))⁻¹ *
                (Cν * (4 * r) ^ (m + 1) * (2 * r * ‖a‖ * euclideanCovectorNorm β)) :=
              mul_le_mul_of_nonneg_left hr (by positivity)
          _ = Cν * 4 ^ (m + 1) * (2 * ‖a‖ * euclideanCovectorNorm β) * r := by
              have hrn : (r ^ (m + 1))⁻¹ * r ^ (m + 1) = 1 :=
                inv_mul_cancel₀ (pow_ne_zero _ hr0'.ne')
              rw [mul_pow]
              linear_combination (Cν * 4 ^ (m + 1) * (2 * ‖a‖ * euclideanCovectorNorm β) * r) * hrn
      have hfL : ∫ z in (L : Set (Eucl P)), f z ∂μ =
          ξ x (ContinuousAlternatingMap.alternatizeUncurryFin (a.smulRight β)) *
            ∫ z in (L : Set (Eucl P)), ϕ z ∂μ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun L.closed_of_finiteDimensional.measurableSet fun z hz => ?_
        change ξ x (Ω z) = ξ x (ContinuousAlternatingMap.alternatizeUncurryFin (a.smulRight β)) * ϕ z
        rw [hΩL z hz, map_smul, smul_eq_mul, mul_comm]
      have hLϕ : 0 < ∫ z in (L : Set (Eucl P)), ϕ z ∂μ := by
        have :=
          regular_euclideanHausdorffMeasure_restrict_submodule hL.1
        rw [integral_pos_iff_support_of_nonneg (fun z => ϕ.nonneg)
          (ϕ.continuous.integrable_of_hasCompactSupport ϕ.hasCompactSupport), ϕ.support_eq]
        have h0 : (0 : Eucl P) ∈ (μ.restrict (L : Set (Eucl P))).support := by
          rw [support_euclideanHausdorffMeasure_restrict_submodule hL.1]
          exact L.zero_mem
        exact (Measure.mem_support_iff_forall _).1 h0 _ (ball_mem_nhds 0 ϕ.rOut_pos)
      have h0 := tendsto_nhds_unique hlim1 hlim2
      rw [hfL] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hθx.ne'
      · rcases mul_eq_zero.mp h with h' | h'
        · exact h'
        · exact absurd h' hLϕ.ne'
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left htan,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hξn, hac.ae_le hleb,
      ae_restrict_of_ae hdμ, ae_restrict_of_ae hdν, ae_restrict_mem₀ hMV]
      with x hxL hxn hxleb hxdμ hxdν hxMV
    obtain ⟨L, hL⟩ := hxL
    obtain ⟨Cμ, hCμ0, hCμ⟩ := hdens μq x hxdμ
    obtain ⟨Cν, hCν0, hCν⟩ := hdens ν x (hxdν hxMV.2)
    obtain ⟨τ, hτon, hτspan, hsign⟩ := hLA (ξ x) L hL.1 hxn
      (hpoint x hxMV.2 (hpos x hxMV.1) L hL hxleb Cμ hCμ0 hCμ Cν hCν0 hCν)
    refine ⟨τ, hτon, ?_, hsign⟩
    rw [hτspan]
    exact hL
  have hcov : M ⊆ ⋃ q, M ∩ W q := by
    intro x hx
    obtain ⟨i, hi⟩ := hWcov {x} isCompact_singleton (singleton_subset_iff.2 (hMU hx))
    exact mem_iUnion.2 ⟨i, hx, hi rfl⟩
  exact ae_restrict_of_ae_restrict_of_subset hcov ((ae_restrict_iUnion_iff _ _).2 hloc)

private theorem positive_density_cover_null : ∀ (P n : ℕ) (ν : Measure (Eucl P)) (W : ℕ → Set (Eucl P)) (S : Set (Eucl P)), (∀ q, IsOpen (W q)) → (∀ q, ν (W q) < ∞) → S ⊆ ⋃ q, W q → (∀ x ∈ S, 0 < dimensionalUpperDensity ν.toOuterMeasure (n : ℝ) (by positivity) univ x) → (∃ C : ℕ → Set (Eucl P), S ⊆ ⋃ i, C i ∧ ∀ i, (μHE[n] : Measure (Eucl P)) (C i) < ∞) ∧ (ν S = 0 → (μHE[n] : Measure (Eucl P)) S = 0) := by
  intro P n ν W S hWo hWfin hSW hpos
  obtain ⟨A, hAS, hAW, hAD, hcover⟩ : ∃ A : ℕ → ℕ → Set (Eucl P), (∀ j q, A j q ⊆ S) ∧
      (∀ j q, A j q ⊆ W q) ∧ (∀ j q, ∀ x ∈ A j q,
        ((j : ℝ≥0∞) + 1)⁻¹ ≤ dimensionalUpperDensity ν.toOuterMeasure (n : ℝ) (by positivity) univ x) ∧
      S ⊆ ⋃ j, ⋃ q, A j q := by
    refine ⟨fun j q => {x | x ∈ S ∧ x ∈ W q ∧
      ((j : ℝ≥0∞) + 1)⁻¹ ≤ dimensionalUpperDensity ν.toOuterMeasure (n : ℝ) (by positivity) univ x},
      fun j q x hx => hx.1, fun j q x hx => hx.2.1, fun j q x hx => hx.2.2, ?_⟩
    intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.1 (hSW hx)
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (hpos x hx).ne'
    refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨q, hx, hq, ?_⟩⟩
    calc ((k : ℝ≥0∞) + 1)⁻¹ ≤ (k : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
      _ ≤ _ := hk.le
  have ht0 : ∀ j : ℕ, ((j : ℝ≥0∞) + 1)⁻¹ ≠ 0 := fun j =>
    ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top j, ENNReal.one_ne_top⟩)
  refine ⟨⟨fun i => A (Nat.unpair i).1 (Nat.unpair i).2, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨j, q, hjq⟩ : ∃ j q, x ∈ A j q := by simpa only [mem_iUnion] using hcover hx
    refine mem_iUnion.2 ⟨Nat.pair j q, ?_⟩
    simpa only [Nat.unpair_pair] using hjq
  · intro i
    have h := density_comparison P n ν
      (A (Nat.unpair i).1 (Nat.unpair i).2) (W (Nat.unpair i).2) _ (hWo _) (hAW _ _) (hAD _ _)
    rcases ENNReal.mul_lt_top_iff.1 (h.trans_lt (hWfin _)) with h1 | h1 | h1
    · exact h1.2
    · exact absurd h1 (ht0 _)
    · simp [h1]
  · intro hS0
    have hpiece : ∀ j q, (μHE[n] : Measure (Eucl P)) (A j q) = 0 := by
      intro j q
      by_contra hne
      have hc : 0 < ((j : ℝ≥0∞) + 1)⁻¹ * (μHE[n] : Measure (Eucl P)) (A j q) :=
        ENNReal.mul_pos (ht0 j) hne
      have : IsFiniteMeasure (ν.restrict (W q)) := isFiniteMeasure_restrict.2 (hWfin q).ne
      obtain ⟨O, hSO, hOo, hOlt⟩ := Set.exists_isOpen_lt_of_lt (μ := ν.restrict (W q)) S _
        (((Measure.restrict_apply_le _ _).trans hS0.le).trans_lt hc)
      rw [Measure.restrict_apply hOo.measurableSet] at hOlt
      exact (density_comparison P n ν (A j q) (O ∩ W q) _
        (hOo.inter (hWo q)) (fun x hx => ⟨hSO (hAS j q hx), hAW j q hx⟩) (hAD j q)).not_gt hOlt
    exact measure_mono_null hcover
      (measure_iUnion_null fun j => measure_iUnion_null fun q => hpiece j q)

private theorem rn_positive_real_density : ∀ (X : Type) [MeasurableSpace X] (ν μ : Measure X) (B : Set X), MeasurableSet B → SigmaFinite (ν.restrict B) → SigmaFinite μ → μ Bᶜ = 0 → μ ≪ ν → ∃ (M : Set X) (θ : X → ℝ), M ⊆ B ∧ MeasurableSet M ∧ Measurable θ ∧ (∀ x ∈ M, 0 < θ x) ∧ (∀ K : Set X, MeasurableSet K → μ K < ∞ → IntegrableOn θ (M ∩ K) ν) ∧ μ = (ν.restrict M).withDensity (fun x => ENNReal.ofReal (θ x)) := by
  intro X _ ν μ B hB _ _ hμB hμν
  have hac : μ ≪ ν.restrict B := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    rw [Measure.restrict_apply hs] at hs0
    exact measure_mono_null (inter_union_sdiff s B).symm.subset
      (measure_union_null (hμν hs0) (measure_mono_null (fun x hx => hx.2) hμB))
  obtain ⟨h, hh, hrep, hfin⟩ : ∃ h : X → ℝ≥0∞, Measurable h ∧
      μ = (ν.restrict B).withDensity h ∧ ∀ᵐ x ∂(ν.restrict B), h x < ∞ := by
    exact ⟨μ.rnDeriv (ν.restrict B), Measure.measurable_rnDeriv _ _,
      (Measure.withDensity_rnDeriv_eq μ (ν.restrict B) hac).symm, Measure.rnDeriv_lt_top _ _⟩
  have hθ : Measurable fun x => (h x).toReal := hh.ennreal_toReal
  have hM : MeasurableSet (B ∩ {x | 0 < (h x).toReal}) :=
    hB.inter (measurableSet_lt measurable_const hθ)
  have hrepM : μ = (ν.restrict (B ∩ {x | 0 < (h x).toReal})).withDensity
      (fun x => ENNReal.ofReal (h x).toReal) := by
    have hae : h =ᵐ[ν.restrict B] (B ∩ {x | 0 < (h x).toReal}).indicator
        (fun x => ENNReal.ofReal (h x).toReal) := by
      filter_upwards [hfin, ae_restrict_mem hB] with x hxfin hxB
      by_cases hx : 0 < (h x).toReal
      · rw [indicator_of_mem (show x ∈ B ∩ {x | 0 < (h x).toReal} from ⟨hxB, hx⟩),
          ENNReal.ofReal_toReal hxfin.ne]
      · rw [indicator_of_notMem fun hxM => hx hxM.2]
        exact ((ENNReal.toReal_eq_zero_iff _).mp
          (le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg)).resolve_right hxfin.ne
    rw [hrep, withDensity_congr_ae hae, withDensity_indicator hM, Measure.restrict_restrict hM,
      inter_eq_left.mpr inter_subset_left]
  refine ⟨B ∩ {x | 0 < (h x).toReal}, fun x => (h x).toReal, inter_subset_left, hM, hθ,
    fun x hx => hx.2, fun K hK hμK => ⟨hθ.aestronglyMeasurable, ?_⟩, hrepM⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => ENNReal.toReal_nonneg)]
  rw [hrepM, withDensity_apply _ hK, Measure.restrict_restrict hK, inter_comm K] at hμK
  exact hμK

private theorem structure_projection : ∀ (P m : ℕ) (A : Set (Eucl P)), PurelyUnrectifiable (m + 1) A → (∃ S : ℕ → Set (Eucl P), A ⊆ ⋃ j, S j ∧ ∀ j, (μHE[m + 1] : Measure (Eucl P)) (S j) < ∞) → ∃ Q : Eucl P ≃ₗᵢ[ℝ] Eucl P, ∀ α : IncreasingMultiIndex (m + 1) P, (volume : Measure (Eucl (m + 1))) ((fun x : Eucl P => (WithLp.toLp 2 (fun i : Fin (m + 1) => Q x (α i)) : Eucl (m + 1))) '' A) = 0 := by
  have bf := besicovitch_federer_projection_null_ae
  classical
  intro P m A hA hS
  by_cases hnP : m + 1 ≤ P
  swap
  · refine ⟨LinearIsometryEquiv.refl ℝ _, fun α => absurd ?_ hnP⟩
    simpa using Fintype.card_le_of_injective α α.injective
  have hFA : ∀ Z : Set (Fin (m + 1) → Eucl P), MeasurableSet Z →
      (volume : Measure (Fin (m + 1) → Eucl P)) Z = 0 →
      (∀ (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (w : Fin (m + 1) → Eucl P),
        (fun i => ∑ l, G i l • w l) ∈ Z → w ∈ Z) →
      ∃ Q : Eucl P ≃ₗᵢ[ℝ] Eucl P, ∀ α : IncreasingMultiIndex (m + 1) P,
        (fun i => Q.symm (EuclideanSpace.single (α i) (1 : ℝ))) ∉ Z := by
    intro Z hZm hZ0 hZpre
    have hUc : ∀ c : Fin P → Eucl P, Orthonormal ℝ c →
        ∃ U : Eucl P ≃ₗᵢ[ℝ] Eucl P, ∀ x : Eucl P, U x = ∑ k, x k • c k := by
      intro c hc
      have hsp : ⊤ ≤ Submodule.span ℝ (Set.range c) :=
        (hc.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
      refine ⟨(OrthonormalBasis.mk hc hsp).repr.symm, fun x => ?_⟩
      rw [← (OrthonormalBasis.mk hc hsp).sum_repr_symm]
      simp
    have hTON : ∀ b : Fin P → Eucl P, Orthonormal ℝ b →
        Orthonormal ℝ (fun k : Fin P => (WithLp.toLp 2 (fun i : Fin P => b i k) : Eucl P)) := by
      intro b hb
      have hsp : ⊤ ≤ Submodule.span ℝ (Set.range b) :=
        (hb.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
      rw [orthonormal_iff_ite]
      intro k l
      have h := (OrthonormalBasis.mk hb hsp).sum_inner_mul_inner
        (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ))
      simp only [OrthonormalBasis.coe_mk, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_right, PiLp.single_apply] at h
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial] at h ⊢
      convert h using 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_comm]
      · by_cases hkl : k = l <;> simp [hkl, eq_comm]
    have hTonGen : ∀ (μ : Measure (Fin P → Eucl P)), IsFiniteMeasure μ → μ univ ≠ 0 →
        (∀ (O : Eucl P ≃ₗᵢ[ℝ] Eucl P) (S' : Set (Fin P → Eucl P)), MeasurableSet S' →
          μ ((fun a i => O (a i)) ⁻¹' S') = μ S') →
        (∀ᵐ a ∂μ, LinearIndependent ℝ a) →
        ∀ (GS : (Fin P → Eucl P) → (Fin P → Eucl P)), Measurable GS →
        (∀ (O : Eucl P ≃ₗᵢ[ℝ] Eucl P) a, GS (fun i => O (a i)) = fun i => O (GS a i)) →
        (∀ a, LinearIndependent ℝ a → Orthonormal ℝ (GS a)) →
        ∀ (S' : Set (Fin P → Eucl P)), MeasurableSet S' →
        μ (GS ⁻¹' S') =
          μ ((fun a k => (WithLp.toLp 2 (fun i : Fin P => GS a i k) : Eucl P)) ⁻¹' S') := by
      intro μ hfin hμ0 hμinv hμind GS hGSm hGSeq hGSon S' hS'
      set T : (Fin P → Eucl P) → (Fin P → Eucl P) :=
        fun b k => (WithLp.toLp 2 (fun i : Fin P => b i k) : Eucl P) with hT
      set st : (Fin P → Eucl P) → (Fin P → Eucl P) → (Fin P → Eucl P) :=
        fun c b i => ∑ k, b i k • c k with hst
      have hco : ∀ k : Fin P, Continuous fun x : Eucl P => x k := fun k =>
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
      have hTc : Continuous T := by
        refine continuous_pi fun k => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        exact (hco k).comp (continuous_apply i)
      have hstc : Continuous (fun p : (Fin P → Eucl P) × (Fin P → Eucl P) => st p.1 p.2) := by
        refine continuous_pi fun i => continuous_finsetSum _ fun k _ => ?_
        exact ((hco k).comp ((continuous_apply i).comp continuous_snd)).smul
          ((continuous_apply k).comp continuous_fst)
      have hTT : ∀ b, T (T b) = b := by
        intro b; funext k; ext i; simp [hT]
      have hstT : ∀ b c, st c b = T (st (T b) (T c)) := by
        intro b c; funext i; ext j; simp [hT, hst, mul_comm]
      have hUst : ∀ c, Orthonormal ℝ c →
          ∃ U : Eucl P ≃ₗᵢ[ℝ] Eucl P, ∀ b, st c b = fun i => U (b i) := by
        intro c hc
        obtain ⟨U, hU⟩ := hUc c hc
        exact ⟨U, fun b => by funext i; simp [hst, hU]⟩
      have hTm : Measurable T := hTc.measurable
      set M : Set ((Fin P → Eucl P) × (Fin P → Eucl P)) :=
        {p | st (T (GS p.2)) (GS p.1) ∈ S'} with hM
      have hMm : MeasurableSet M :=
        hS'.preimage (hstc.measurable.comp ((hTm.comp (hGSm.comp measurable_snd)).prodMk
          (hGSm.comp measurable_fst)))
      have h1 : (μ.prod μ) M = μ ((fun a => T (GS a)) ⁻¹' S') * μ univ := by
        rw [Measure.prod_apply hMm]
        have hae : ∀ᵐ x ∂μ, μ (Prod.mk x ⁻¹' M) = μ ((fun a => T (GS a)) ⁻¹' S') := by
          filter_upwards [hμind] with x hx
          obtain ⟨U, hU⟩ := hUst (T (GS x)) (hTON _ (hGSon x hx))
          have hset : Prod.mk x ⁻¹' M =
              (fun a i => U (a i)) ⁻¹' ((fun a => T (GS a)) ⁻¹' S') := by
            ext y
            simp only [hM, mem_preimage, mem_ofPred_eq]
            rw [hstT, hTT, hU, ← hGSeq]
          rw [hset, hμinv U ((fun a => T (GS a)) ⁻¹' S') ((hTm.comp hGSm) hS')]
        rw [lintegral_congr_ae hae, lintegral_const, mul_comm]
      have h2 : (μ.prod μ) M = μ (GS ⁻¹' S') * μ univ := by
        rw [Measure.prod_apply_symm hMm]
        have hae : ∀ᵐ y ∂μ, μ ((fun x => (x, y)) ⁻¹' M) = μ (GS ⁻¹' S') := by
          filter_upwards [hμind] with y hy
          obtain ⟨U, hU⟩ := hUst (T (GS y)) (hTON _ (hGSon y hy))
          have hset : (fun x => (x, y)) ⁻¹' M = (fun a i => U (a i)) ⁻¹' (GS ⁻¹' S') := by
            ext x
            simp only [hM, mem_preimage, mem_ofPred_eq]
            rw [hU, ← hGSeq]
          rw [hset, hμinv U (GS ⁻¹' S') (hGSm hS')]
        rw [lintegral_congr_ae hae, lintegral_const, mul_comm]
      exact (ENNReal.mul_left_inj hμ0 (measure_ne_top μ univ)).mp (h2.symm.trans h1)
    have hGSeq : ∀ (O : Eucl P ≃ₗᵢ[ℝ] Eucl P) (a : Fin P → Eucl P),
        InnerProductSpace.gramSchmidtNormed ℝ (fun i => O (a i)) =
          fun i => O (InnerProductSpace.gramSchmidtNormed ℝ a i) := by
      intro O a
      have key : ∀ k, InnerProductSpace.gramSchmidt ℝ (fun i => O (a i)) k =
          O (InnerProductSpace.gramSchmidt ℝ a k) := by
        intro k
        induction k using WellFoundedLT.induction with
        | _ k ih =>
          rw [InnerProductSpace.gramSchmidt_def ℝ (fun i => O (a i)) k,
            InnerProductSpace.gramSchmidt_def ℝ a k]
          simp only [Submodule.starProjection_singleton]
          rw [map_sub, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [ih i (Finset.mem_Iio.mp hi)]
          simp [LinearIsometryEquiv.inner_map_map, map_smul]
      funext k
      simp only [InnerProductSpace.gramSchmidtNormed, key, LinearIsometryEquiv.norm_map, map_smul]
    have hGSm : Measurable (fun a : Fin P → Eucl P => InnerProductSpace.gramSchmidtNormed ℝ a) := by
      have key : ∀ k, Measurable (fun a : Fin P → Eucl P =>
          InnerProductSpace.gramSchmidt ℝ a k) := by
        intro k
        induction k using WellFoundedLT.induction with
        | _ k ih =>
          have h : (fun a : Fin P → Eucl P => InnerProductSpace.gramSchmidt ℝ a k) = fun a =>
              a k - ∑ i ∈ Finset.Iio k, (inner ℝ (InnerProductSpace.gramSchmidt ℝ a i) (a k) /
                ‖InnerProductSpace.gramSchmidt ℝ a i‖ ^ 2) • InnerProductSpace.gramSchmidt ℝ a i := by
            funext a
            have := InnerProductSpace.gramSchmidt_def'' ℝ a k
            simp only [RCLike.ofReal_real_eq_id, id] at this
            exact eq_sub_of_add_eq this.symm
          rw [h]
          refine (measurable_pi_apply k).sub (Finset.measurable_sum _ fun i hi => ?_)
          have hi' := ih i (Finset.mem_Iio.mp hi)
          have hin : Measurable fun a : Fin P → Eucl P =>
              inner ℝ (InnerProductSpace.gramSchmidt ℝ a i) (a k) :=
            continuous_inner.measurable.comp (hi'.prodMk (measurable_pi_apply k))
          exact (hin.div (hi'.norm.pow_const 2)).smul hi'
      refine measurable_pi_iff.mpr fun k => ?_
      simp only [InnerProductSpace.gramSchmidtNormed, RCLike.ofReal_real_eq_id, id]
      exact ((key k).norm.inv).smul (key k)
    have hGSspan : ∀ a : Fin P → Eucl P, ∃ G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        ∀ i : Fin (m + 1), InnerProductSpace.gramSchmidtNormed ℝ a (Fin.castLE hnP i) =
          ∑ l, G i l • a (Fin.castLE hnP l) := by
      intro a
      have h : ∀ i : Fin (m + 1), ∃ c : Fin (m + 1) → ℝ, ∑ l, c l • a (Fin.castLE hnP l) =
          InnerProductSpace.gramSchmidtNormed ℝ a (Fin.castLE hnP i) := by
        intro i
        rw [← Submodule.mem_span_range_iff_exists_fun]
        have hmem := InnerProductSpace.gramSchmidt_mem_span ℝ a (le_refl (Fin.castLE hnP i))
        have hsub : a '' Set.Iic (Fin.castLE hnP i) ⊆
            Set.range (fun l : Fin (m + 1) => a (Fin.castLE hnP l)) := by
          rintro _ ⟨k, hk, rfl⟩
          have hk' : (k : ℕ) < m + 1 := lt_of_le_of_lt (by simpa [Fin.le_def] using hk) i.isLt
          exact ⟨⟨k, hk'⟩, by simp⟩
        unfold InnerProductSpace.gramSchmidtNormed
        exact Submodule.smul_mem _ _ (Submodule.span_mono hsub hmem)
      choose G hG using h
      exact ⟨G, fun i => (hG i).symm⟩
    have hperm : ∀ α : IncreasingMultiIndex (m + 1) P, ∃ O : Eucl P ≃ₗᵢ[ℝ] Eucl P,
        ∀ (x : Eucl P) (i : Fin (m + 1)), O x (α i) = x (Fin.castLE hnP i) := by
      intro α
      let e₀ : {x // x ∈ Set.range (Fin.castLE hnP)} ≃ {y // y ∈ Set.range α} :=
        (Equiv.ofInjective _ (Fin.castLE_injective hnP)).symm.trans
          (Equiv.ofInjective α α.injective)
      let σ : Equiv.Perm (Fin P) := e₀.extendSubtype
      have hσ : ∀ i, σ (Fin.castLE hnP i) = α i := by
        intro i
        simp only [σ]
        rw [Equiv.extendSubtype_apply_of_mem e₀ _ ⟨i, rfl⟩]
        simp [e₀]
      refine ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ, fun x i => ?_⟩
      rw [← hσ i]
      simp [LinearIsometryEquiv.piLpCongrLeft_apply]
    set B : Set (Fin P → Eucl P) := ball 0 2 ∩ {a | LinearIndependent ℝ a} with hB
    set μ : Measure (Fin P → Eucl P) := (volume : Measure (Fin P → Eucl P)).restrict B with hμ
    have hBopen : IsOpen B := isOpen_ball.inter (isOpen_setOfPred_linearIndependent (𝕜 := ℝ))
    have hBm : MeasurableSet B := hBopen.measurableSet
    have hfin : IsFiniteMeasure μ :=
      isFiniteMeasure_restrict.mpr ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    have hμ0 : μ univ ≠ 0 := by
      rw [Measure.restrict_apply_univ]
      refine (hBopen.measure_pos _ ⟨fun i => EuclideanSpace.single i 1, ?_, ?_⟩).ne'
      · rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
        intro i
        simp
      · exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin P)).linearIndependent
    have hμinv : ∀ (O : Eucl P ≃ₗᵢ[ℝ] Eucl P) (S' : Set (Fin P → Eucl P)), MeasurableSet S' →
        μ ((fun a i => O (a i)) ⁻¹' S') = μ S' := by
      intro O S' hS'
      have hΨ : MeasurePreserving (fun (a : Fin P → Eucl P) i => O (a i)) volume volume :=
        measurePreserving_pi (fun _ => volume) (fun _ => volume) (fun _ => O.measurePreserving)
      have hBpre : (fun (a : Fin P → Eucl P) i => O (a i)) ⁻¹' B = B := by
        ext a
        simp only [hB, mem_preimage, mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq,
          pi_norm_lt_iff (show (0 : ℝ) < 2 by norm_num), LinearIsometryEquiv.norm_map]
        have : LinearIndependent ℝ (fun i => O (a i)) ↔ LinearIndependent ℝ a :=
          LinearMap.linearIndependent_iff (v := a) O.toLinearEquiv.toLinearMap
            (LinearEquiv.ker O.toLinearEquiv)
        rw [this]
      have hpre : (fun (a : Fin P → Eucl P) i => O (a i)) ⁻¹' S' ∩ B =
          (fun (a : Fin P → Eucl P) i => O (a i)) ⁻¹' (S' ∩ B) := by
        rw [preimage_inter, hBpre]
      rw [Measure.restrict_apply (hΨ.measurable hS'), Measure.restrict_apply hS', hpre,
        hΨ.measure_preimage (hS'.inter hBm).nullMeasurableSet]
    have hμind : ∀ᵐ a ∂μ, LinearIndependent ℝ a := by
      rw [ae_restrict_iff' hBm]
      exact Filter.Eventually.of_forall fun a ha => ha.2
    have hproj : (volume : Measure (Fin P → Eucl P))
        {a | (fun i : Fin (m + 1) => a (Fin.castLE hnP i)) ∈ Z} = 0 := by
      let p : Fin P → Prop := fun k => (k : ℕ) < m + 1
      have hmp := measurePreserving_piEquivPiSubtypeProd
        (fun _ : Fin P => (volume : Measure (Eucl P))) p
      let f : Fin (m + 1) ≃ {k : Fin P // p k} :=
        { toFun := fun i => ⟨Fin.castLE hnP i, i.isLt⟩
          invFun := fun k => ⟨k.1, k.2⟩
          left_inv := fun i => by simp
          right_inv := fun k => by ext; simp }
      have hf := measurePreserving_piCongrLeft
        (fun _ : {k : Fin P // p k} => (volume : Measure (Eucl P))) f
      set Z' : Set ({k : Fin P // p k} → Eucl P) := {w | (fun i : Fin (m + 1) => w (f i)) ∈ Z}
        with hZ'
      have hZ'0 : Measure.pi (fun _ : {k : Fin P // p k} => (volume : Measure (Eucl P))) Z' = 0 := by
        rw [← hf.measure_preimage_equiv Z']
        have hpre : (MeasurableEquiv.piCongrLeft (fun _ => Eucl P) f) ⁻¹' Z' = Z := by
          ext v
          simp only [hZ', mem_preimage, mem_ofPred_eq]
          congr! 1
        rw [hpre]
        exact hZ0
      have hset : {a : Fin P → Eucl P | (fun i : Fin (m + 1) => a (Fin.castLE hnP i)) ∈ Z} =
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin P => Eucl P) p) ⁻¹' (Z' ×ˢ univ) := by
        ext a
        simp [hZ', f, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
      rw [hset, volume_pi, hmp.measure_preimage_equiv, Measure.prod_prod, hZ'0, zero_mul]
    set GS : (Fin P → Eucl P) → (Fin P → Eucl P) :=
      fun a => InnerProductSpace.gramSchmidtNormed ℝ a with hGS
    have hGSon : ∀ a, LinearIndependent ℝ a → Orthonormal ℝ (GS a) :=
      fun a ha => InnerProductSpace.gramSchmidtNormed_orthonormal ha
    have hGSeq' : ∀ (O : Eucl P ≃ₗᵢ[ℝ] Eucl P) a, GS (fun i => O (a i)) = fun i => O (GS a i) :=
      hGSeq
    have hGSm' : Measurable GS := hGSm
    set T : (Fin P → Eucl P) → (Fin P → Eucl P) :=
      fun b k => (WithLp.toLp 2 (fun i : Fin P => b i k) : Eucl P) with hT
    have hco : ∀ k : Fin P, Continuous fun x : Eucl P => x k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    have hTc : Continuous T := by
      refine continuous_pi fun k => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      exact (hco k).comp (continuous_apply i)
    have hTm : Measurable T := hTc.measurable
    have hTon := hTonGen μ hfin hμ0 hμinv hμind GS hGSm' hGSeq' hGSon
    have hS : ∀ β : Fin (m + 1) → Fin P,
        MeasurableSet {b : Fin P → Eucl P | (fun i => b (β i)) ∈ Z} :=
      fun β => hZm.preimage (measurable_pi_iff.mpr fun i => measurable_pi_apply (β i))
    have hbad : ∀ α : IncreasingMultiIndex (m + 1) P, μ {a | (fun i => GS a (α i)) ∈ Z} = 0 := by
      intro α
      obtain ⟨O, hO⟩ := hperm α
      have e1 : μ {a | (fun i => GS a (α i)) ∈ Z} = μ {a | (fun i => T (GS a) (α i)) ∈ Z} :=
        hTon _ (hS α)
      have hX : MeasurableSet {a | (fun i => T (GS a) (α i)) ∈ Z} := (hTm.comp hGSm') (hS α)
      have e2 : μ {a | (fun i => T (GS a) (α i)) ∈ Z} =
          μ {a | (fun i => T (GS a) (Fin.castLE hnP i)) ∈ Z} := by
        rw [← hμinv O _ hX]
        congr 1
        ext a
        simp only [mem_preimage, mem_ofPred_eq]
        rw [hGSeq']
        have : (fun i => T (fun j => O (GS a j)) (α i)) =
            (fun i => T (GS a) (Fin.castLE hnP i)) := by
          funext i; ext j; simp [hT, hO]
        rw [this]
      have e3 : μ {a | (fun i => T (GS a) (Fin.castLE hnP i)) ∈ Z} =
          μ {a | (fun i => GS a (Fin.castLE hnP i)) ∈ Z} :=
        (hTon _ (hS (Fin.castLE hnP))).symm
      have e4 : μ {a | (fun i => GS a (Fin.castLE hnP i)) ∈ Z} ≤
          μ {a | (fun i => a (Fin.castLE hnP i)) ∈ Z} := by
        refine measure_mono fun a ha => ?_
        obtain ⟨G, hG⟩ := hGSspan a
        have h' : (fun i => GS a (Fin.castLE hnP i)) =
            fun i => ∑ l, G i l • a (Fin.castLE hnP l) := funext hG
        exact hZpre G _ (h' ▸ ha)
      have e5 : μ {a | (fun i => a (Fin.castLE hnP i)) ∈ Z} = 0 :=
        le_antisymm ((Measure.restrict_le_self _).trans_eq hproj) zero_le
      rw [e1, e2, e3]
      exact le_antisymm (e4.trans e5.le) zero_le
    have hfinite : Finite (IncreasingMultiIndex (m + 1) P) :=
      Finite.of_injective (fun f : Fin (m + 1) ↪o Fin P => (f : Fin (m + 1) → Fin P))
        (fun f g h => RelEmbedding.ext (congrFun h))
    have hN : μ ({a | LinearIndependent ℝ a}ᶜ ∪
        ⋃ α : IncreasingMultiIndex (m + 1) P, {a | (fun i => GS a (α i)) ∈ Z}) = 0 := by
      refine measure_union_null ?_ (measure_iUnion_null hbad)
      rw [Measure.restrict_apply' hBm]
      refine measure_mono_null (fun a ha => ?_) measure_empty
      exact ha.1 ha.2.2
    obtain ⟨a, ha⟩ : ({a | LinearIndependent ℝ a}ᶜ ∪
        ⋃ α : IncreasingMultiIndex (m + 1) P, {a | (fun i => GS a (α i)) ∈ Z})ᶜ.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at h
      rw [h] at hN
      exact hμ0 hN
    simp only [mem_compl_iff, mem_union, not_or, mem_iUnion, not_exists, mem_ofPred_eq,
      not_not] at ha
    obtain ⟨hind, hgood⟩ := ha
    obtain ⟨U, hU⟩ := hUc (GS a) (hGSon a hind)
    refine ⟨U.symm, fun α => ?_⟩
    simp only [LinearIsometryEquiv.symm_symm, hU]
    have hsum : (fun i => ∑ k, (EuclideanSpace.single (α i) (1 : ℝ)) k • GS a k) =
        fun i => GS a (α i) := by
      funext i
      simp [PiLp.single_apply]
    rw [hsum]
    exact hgood α
  obtain ⟨K, hKc, hKfin, hKpu, hnull⟩ : ∃ K : ℕ → Set (Eucl P), (∀ j, IsCompact (K j)) ∧
      (∀ j, (μHE[m + 1] : Measure (Eucl P)) (K j) < ∞) ∧
      (∀ j, PurelyUnrectifiable (m + 1) (K j)) ∧
      (μHE[m + 1] : Measure (Eucl P)) (A \ ⋃ j, K j) = 0 := by
    obtain ⟨S, hAS, hSfin⟩ := hS
    set μ : Measure (Eucl P) := μHE[m + 1] with hμ
    let A' : ℕ → Set (Eucl P) := fun j => A ∩ S j
    have hA'fin : ∀ j, μ (A' j) ≠ ∞ := fun j =>
      ((measure_mono inter_subset_right).trans_lt (hSfin j)).ne
    let B : ℕ → Set (Eucl P) := fun j => toMeasurable μ (A' j)
    have hBmeas : ∀ j, MeasurableSet (B j) := fun j => measurableSet_toMeasurable _ _
    have hAB : ∀ j, A' j ⊆ B j := fun j => subset_toMeasurable _ _
    have hBfin : ∀ j, μ (B j) < ∞ := fun j => by
      simp only [B, measure_toMeasurable]; exact (hA'fin j).lt_top
    have hBinter : ∀ j F, MeasurableSet F → μ (toMeasurable μ (A' j) ∩ F) = μ (A' j ∩ F) :=
      fun j F hF => Measure.measure_toMeasurable_inter hF (hA'fin j)
    have hBpu : ∀ j, PurelyUnrectifiable (m + 1) (B j) := by
      intro j
      obtain ⟨R, Pp, hRP, -, hRmeas, -, hRrect, hPpu⟩ :=
        measurable_rectifiable_purelyUnrectifiable_decomposition
          (n := m + 1) (hBmeas j).nullMeasurableSet (fun _ => B j)
          (subset_iUnion_of_subset 0 subset_rfl) (fun _ => hBfin j)
      have hRsub : R ⊆ B j := by rw [hRP]; exact subset_union_left
      have hR0 : μ R = 0 := by
        have h1 := hBinter j R hRmeas
        rw [inter_eq_right.mpr hRsub] at h1
        rw [h1]
        exact hA _ (inter_subset_left.trans inter_subset_left) (hRrect.mono inter_subset_right)
      intro T hT hTrect
      have hcov : T ⊆ (T ∩ R) ∪ (T ∩ Pp) := by
        intro x hx
        have hxB := hT hx
        rw [hRP] at hxB
        rcases hxB with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      refine measure_mono_null hcov (measure_union_null (measure_mono_null inter_subset_right hR0) ?_)
      exact hPpu _ inter_subset_right (hTrect.mono inter_subset_left)
    have hcomp : ∀ j, ∃ C : ℕ → Set (Eucl P), (∀ i, IsCompact (C i)) ∧ (∀ i, C i ⊆ B j) ∧
        μ (B j \ ⋃ i, C i) = 0 := by
      intro j
      have : IsFiniteMeasure (μ.restrict (B j)) := isFiniteMeasure_restrict.mpr (hBfin j).ne
      have happrox : ∀ i : ℕ, ∃ C ⊆ B j, IsCompact C ∧
          μ.restrict (B j) (B j \ C) < ((i : ℝ≥0∞) + 1)⁻¹ := fun i =>
        (hBmeas j).exists_isCompact_sdiff_lt (measure_ne_top _ _) (by simp)
      choose C hCsub hCc hCsmall using happrox
      refine ⟨C, hCc, hCsub, ?_⟩
      have hle : ∀ i : ℕ, μ.restrict (B j) (B j \ ⋃ k, C k) ≤ ((i : ℝ≥0∞) + 1)⁻¹ := fun i =>
        ((measure_mono (sdiff_subset_sdiff_right (subset_iUnion C i))).trans (hCsmall i).le)
      have h0 : μ.restrict (B j) (B j \ ⋃ k, C k) = 0 := by
        refine le_antisymm (ENNReal.le_of_forall_pos_le_add ?_) zero_le
        intro ε hε _
        obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ℝ≥0∞)) (by simpa using hε.ne')
        calc μ.restrict (B j) (B j \ ⋃ k, C k) ≤ ((i : ℝ≥0∞) + 1)⁻¹ := hle i
          _ ≤ (i : ℝ≥0∞)⁻¹ := by gcongr; exact le_self_add
          _ ≤ ε := hi.le
          _ ≤ 0 + ε := by simp
      rwa [Measure.restrict_apply' (hBmeas j), inter_eq_left.mpr sdiff_subset] at h0
    choose C hCc hCsub hCnull using hcomp
    refine ⟨fun k => C (Nat.unpair k).1 (Nat.unpair k).2, fun k => hCc _ _, fun k => ?_,
      fun k => ?_, ?_⟩
    · exact (measure_mono (hCsub _ _)).trans_lt (hBfin _)
    · exact (hBpu _).mono (hCsub _ _)
    · have hsub : A \ ⋃ k, C (Nat.unpair k).1 (Nat.unpair k).2 ⊆ ⋃ j, (B j \ ⋃ i, C j i) := by
        intro x hx
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hAS hx.1)
        refine mem_iUnion.mpr ⟨j, hAB j ⟨hx.1, hj⟩, ?_⟩
        intro hxC
        obtain ⟨i, hi⟩ := mem_iUnion.mp hxC
        exact hx.2 (mem_iUnion.mpr ⟨Nat.pair j i, by simpa [Nat.unpair_pair] using hi⟩)
      exact measure_mono_null hsub (measure_iUnion_null hCnull)
  let L : (Fin (m + 1) → Eucl P) → Eucl P → Eucl (m + 1) :=
    fun v x => (WithLp.toLp 2 (fun i : Fin (m + 1) => inner ℝ (v i) x) : Eucl (m + 1))
  have hLmeas : ∀ K' : Set (Eucl P), IsCompact K' →
      Measurable (fun v => (volume : Measure (Eucl (m + 1))) (L v '' K')) := by
    intro K' hK'
    let Λ : (Fin (m + 1) → Eucl P) × Eucl P → Eucl (m + 1) := fun p => L p.1 p.2
    have hΛ : Continuous Λ := by
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro i
      exact ((continuous_apply i).comp continuous_fst).inner continuous_snd
    let Γ : Set ((Fin (m + 1) → Eucl P) × Eucl (m + 1)) := {q | ∃ x ∈ K', Λ (q.1, x) = q.2}
    have hΓ : IsClosed Γ := by
      have : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
      let C' : Set (((Fin (m + 1) → Eucl P) × Eucl (m + 1)) × K') :=
        {r | Λ (r.1.1, (r.2 : Eucl P)) = r.1.2}
      have hC' : IsClosed C' := isClosed_eq
        (hΛ.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))
        (continuous_snd.comp continuous_fst)
      have himg : Prod.fst '' C' = Γ := by
        ext q
        constructor
        · rintro ⟨r, hr, rfl⟩
          exact ⟨r.2, r.2.2, hr⟩
        · rintro ⟨x, hx, hq⟩
          exact ⟨(q, ⟨x, hx⟩), hq, rfl⟩
      rw [← himg]
      exact isClosedMap_fst_of_compactSpace C' hC'
    have hmeas := measurable_measure_prodMk_left (ν := (volume : Measure (Eucl (m + 1))))
      hΓ.measurableSet
    have hsec : ∀ v : Fin (m + 1) → Eucl P, Prod.mk v ⁻¹' Γ = L v '' K' := by
      intro v
      ext y
      simp only [mem_image, mem_preimage, mem_ofPred_eq, Γ, Λ]
    simp_rw [← hsec]
    exact hmeas
  have hLrec : ∀ (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v : Fin (m + 1) → Eucl P)
      (S' : Set (Eucl P)), (volume : Measure (Eucl (m + 1))) (L (fun i => ∑ l, G i l • v l) '' S') =
        ENNReal.ofReal |G.det| * (volume : Measure (Eucl (m + 1))) (L v '' S') := by
    intro G v S'
    let g : Eucl (m + 1) →ₗ[ℝ] Eucl (m + 1) := Matrix.toEuclideanLin G
    have hcomp : L (fun i => ∑ l, G i l • v l) = g ∘ L v := by
      funext x
      ext i
      simp [L, g, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, sum_inner, inner_smul_left]
    have hdet : LinearMap.det g = G.det := by
      simp only [g, Matrix.toEuclideanLin]
      simp
    rw [hcomp, Set.image_comp, Measure.addHaar_image_linearMap, hdet]
  let Z : Set (Fin (m + 1) → Eucl P) :=
    ⋃ j, {v | 0 < (volume : Measure (Eucl (m + 1))) (L v '' K j)}
  have hZm : MeasurableSet Z :=
    MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (hLmeas (K j) (hKc j))
  have hZ0 : (volume : Measure (Fin (m + 1) → Eucl P)) Z = 0 := by
    refine measure_iUnion_null fun j => ?_
    have h := bf P m (K j) (hKc j).isClosed.measurableSet (hKfin j) (hKpu j)
    rw [ae_iff] at h
    refine measure_mono_null (fun v hv => ?_) h
    simp only [mem_ofPred_eq] at hv ⊢
    exact hv.ne'
  have hZpre : ∀ (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (w : Fin (m + 1) → Eucl P),
      (fun i => ∑ l, G i l • w l) ∈ Z → w ∈ Z := by
    intro G w hw
    simp only [Z, mem_iUnion, mem_ofPred_eq] at hw ⊢
    obtain ⟨j, hj⟩ := hw
    refine ⟨j, pos_iff_ne_zero.mpr fun h0 => ?_⟩
    rw [hLrec G w (K j), h0, mul_zero] at hj
    exact lt_irrefl _ hj
  obtain ⟨Q, hQ⟩ := hFA Z hZm hZ0 hZpre
  refine ⟨Q, fun α => ?_⟩
  set v : Fin (m + 1) → Eucl P := fun i => Q.symm (EuclideanSpace.single (α i) (1 : ℝ)) with hvdef
  have hv : ∀ j, (volume : Measure (Eucl (m + 1))) (L v '' K j) = 0 := by
    intro j
    by_contra hne
    exact hQ α (mem_iUnion.mpr ⟨j, pos_iff_ne_zero.mpr hne⟩)
  have hrows : (fun x : Eucl P => (WithLp.toLp 2 (fun i : Fin (m + 1) => Q x (α i)) : Eucl (m + 1)))
      = L v := by
    funext x
    simp only [L, v]
    congr 1
    funext i
    rw [← LinearIsometryEquiv.inner_map_map Q, LinearIsometryEquiv.apply_symm_apply,
      EuclideanSpace.inner_single_left]
    simp
  rw [hrows]
  have hsub : L v '' A ⊆ (⋃ j, L v '' K j) ∪ L v '' (A \ ⋃ j, K j) := by
    rintro y ⟨x, hxA, rfl⟩
    by_cases hx : x ∈ ⋃ j, K j
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact Or.inl (mem_iUnion.mpr ⟨j, mem_image_of_mem _ hj⟩)
    · exact Or.inr (mem_image_of_mem _ ⟨hxA, hx⟩)
  refine measure_mono_null hsub (measure_union_null (measure_iUnion_null hv) ?_)
  let ℓ : Eucl P →ₗ[ℝ] Eucl (m + 1) :=
    { toFun := L v
      map_add' := by
        intro x y
        simp only [L]
        ext i
        simp [inner_add_right]
      map_smul' := by
        intro c x
        simp only [L]
        ext i
        simp [inner_smul_right] }
  let f : Eucl P →L[ℝ] Eucl (m + 1) := LinearMap.toContinuousLinearMap ℓ
  have hf : (f : Eucl P → Eucl (m + 1)) = L v := rfl
  have hvol : (volume : Measure (Eucl (m + 1))) = (μHE[m + 1] : Measure (Eucl (m + 1))) := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Eucl (m + 1))
    simpa [finrank_euclideanSpace] using h.symm
  rw [hvol, ← hf]
  have hle := LipschitzOnWith.euclideanHausdorffMeasure_image_le
    (A := A \ ⋃ j, K j) (m + 1) (f.lipschitzWith.lipschitzOnWith)
  rw [hnull, mul_zero] at hle
  exact le_antisymm hle zero_le

private theorem mass_measure_rectifiable : ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ T : CurrentOn U (m + 1), (∀ W, IsCompactlyContainedOpen W U → T.massOn W + T.boundary.massOn W < ∞) → ∀ μ : Measure (Eucl P), CurrentOn.IsMassMeasure T μ → (∀ᵐ x ∂μ, 0 < dimensionalUpperDensity μ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x) → ∃ (M : Set (Eucl P)) (θ : Eucl P → ℝ), M ⊆ U ∧ MeasurableSet M ∧ CountablyRectifiable (m + 1) M ∧ Measurable θ ∧ (∀ x ∈ M, 0 < θ x) ∧ (∀ K : Set (Eucl P), IsCompact K → K ⊆ U → IntegrableOn θ (M ∩ K) (μHE[m + 1] : Measure (Eucl P))) ∧ μ = ((μHE[m + 1] : Measure (Eucl P)).restrict M).withDensity (fun x => ENNReal.ofReal (θ x)) := by
  intro P m U hU T hmass μ hμ hdens
  obtain ⟨W, hWU, hWK⟩ := exists_compactlyContainedOpen_exhaustion P U hU
  have hWo : ∀ i, IsOpen (W i) := fun i => (hWU i).1
  have hWfin : ∀ i, μ (W i) < ∞ := fun i => by
    rw [hμ.2 _ (hWU i)]
    exact le_self_add.trans_lt (hmass _ (hWU i))
  have hUW : U ⊆ ⋃ i, W i := fun x hx => by
    obtain ⟨i, hi⟩ := hWK {x} isCompact_singleton (singleton_subset_iff.2 hx)
    exact mem_iUnion.2 ⟨i, hi (mem_singleton x)⟩
  have hμσ : SigmaFinite μ := by
    refine ⟨⟨⟨fun i => W i ∪ Uᶜ, fun _ => trivial, fun i => ?_, ?_⟩⟩⟩
    · exact (measure_union_le _ _).trans_lt (by rw [hμ.1, add_zero]; exact hWfin i)
    · refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ U
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hUW hx)
        exact mem_iUnion.2 ⟨i, Or.inl hi⟩
      · exact mem_iUnion.2 ⟨0, Or.inr hx⟩
  have hac := mass_measure_abs_continuous P m U hU T hmass μ hμ
  obtain ⟨B₀, hB₀m, hB₀U, hB₀D, hμB₀⟩ : ∃ B₀ : Set (Eucl P), MeasurableSet B₀ ∧ B₀ ⊆ U ∧
      (∀ x ∈ B₀, 0 < dimensionalUpperDensity μ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x) ∧
      μ B₀ᶜ = 0 := by
    set Z := toMeasurable μ {x | ¬ 0 < dimensionalUpperDensity μ.toOuterMeasure
      ((m + 1 : ℕ) : ℝ) (by positivity) univ x} with hZ
    have hZ0 : μ Z = 0 := by
      rw [hZ, measure_toMeasurable]
      exact ae_iff.1 hdens
    refine ⟨U \ Z, hU.measurableSet.diff (measurableSet_toMeasurable _ _), sdiff_subset,
      fun x hx => ?_, measure_mono_null (fun x hx => ?_) (measure_union_null hμ.1 hZ0)⟩
    · by_contra h
      exact hx.2 (subset_toMeasurable _ _ h)
    · by_cases hxU : x ∈ U
      · exact Or.inr (by_contra fun hxZ => hx ⟨hxU, hxZ⟩)
      · exact Or.inl hxU
  obtain ⟨C, hB₀C, hCfin⟩ := (positive_density_cover_null P (m + 1) μ W
    B₀ hWo hWfin (hB₀U.trans hUW) hB₀D).1
  obtain ⟨R, P', hRP, -, -, hP'm, hRrect, hP'pure⟩ :=
    measurable_rectifiable_purelyUnrectifiable_decomposition
      hB₀m.nullMeasurableSet C hB₀C hCfin
  have hP'B₀ : P' ⊆ B₀ := subset_union_right.trans hRP.symm.subset
  obtain ⟨Q, hQ⟩ := structure_projection P m P' hP'pure
    ⟨C, hP'B₀.trans hB₀C, hCfin⟩
  obtain ⟨Bk, hBkP', hBkm, hBkae⟩ := hP'm.exists_measurable_subset_ae_eq
  have hμBk : μ Bk = 0 := projection_null P m U hU T hmass μ hμ Q Bk
    hBkm fun α => measure_mono_null (image_mono hBkP') (hQ α)
  have hμP' : μ P' = 0 :=
    measure_mono_null (union_sdiff_cancel hBkP').symm.subset
      (measure_union_null hμBk (hac (ae_le_set.1 hBkae.symm.le)))
  have hP'0 : (μHE[m + 1] : Measure (Eucl P)) P' = 0 :=
    (positive_density_cover_null P (m + 1) μ W P' hWo hWfin
      (hP'B₀.trans (hB₀U.trans hUW)) fun x hx => hB₀D x (hP'B₀ hx)).2 hμP'
  have hB₀rect : CountablyRectifiable (m + 1) B₀ := by
    have h := countablyRectifiable_sUnion (n := m + 1) (D := {R, P'})
      ((countable_singleton P').insert R) (by
        rintro S (rfl | rfl)
        exacts [hRrect, countablyRectifiable_of_measure_zero hP'0])
    rwa [sUnion_pair, ← hRP] at h
  obtain ⟨M, θ, hMB₀, hMm, hθm, hθpos, hθint, hrep⟩ :=
    rn_positive_real_density (Eucl P) (μHE[m + 1] : Measure (Eucl P)) μ
      B₀ hB₀m (sigmaFinite_restrict_of_hausdorff_finite_cover C hB₀C
        hCfin) hμσ hμB₀ hac
  refine ⟨M, θ, hMB₀.trans hB₀U, hMm, hB₀rect.mono hMB₀, hθm, hθpos, fun K hK hKU => ?_, hrep⟩
  obtain ⟨i, hi⟩ := hWK K hK hKU
  exact hθint K hK.measurableSet ((measure_mono hi).trans_lt (hWfin i))

theorem isRectifiable_of_positive_upperDensity :
  ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ T : CurrentOn U (m + 1),
    (∀ W, IsCompactlyContainedOpen W U → T.massOn W + T.boundary.massOn W < ∞) →
    (∃ μ : Measure (Eucl P), CurrentOn.IsMassMeasure T μ ∧
      ∀ᵐ x ∂μ, 0 < dimensionalUpperDensity μ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x) →
    CurrentOn.IsRectifiable T := by
  intro P m U hU T hT ⟨μ, hμ, hdens⟩
  obtain ⟨M, θ, hMU, hM, hMrect, hθm, hθpos, hθint, rfl⟩ :=
    mass_measure_rectifiable P m U hU T hT μ hμ hdens
  obtain ⟨ξ, hξm, hξ1, hrep⟩ :=
    (mass_measure_representation P (m + 1) U hU T fun W hW =>
      (hT W hW).trans_le' le_self_add).2 _ hμ
  have hτ : ∀ ω : TestFormOn U (m + 1), T ω = rectifiableCurrentIntegral (m + 1) M θ ξ ω := fun ω => by
    rw [(hrep ω).2, integral_withDensity_eq_integral_toReal_smul hθm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), rectifiableCurrentIntegral]
    exact setIntegral_congr_fun hM fun x hx => by
      rw [ENNReal.toReal_ofReal (hθpos x hx).le, smul_eq_mul]
  have hξ1' : ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M),
      ∑ α : IncreasingMultiIndex (m + 1) P, (euclideanNVectorCoordinate (ξ x) α) ^ 2 = 1 := by
    filter_upwards [(ae_withDensity_iff hθm.ennreal_ofReal).1 hξ1, ae_restrict_mem hM]
      with x hx hxM
    exact hx (ENNReal.ofReal_pos.2 (hθpos x hxM)).ne'
  exact ⟨M, θ, ξ, ⟨hMU, hM.nullMeasurableSet, hMrect, hθpos, hθint, hξm.aestronglyMeasurable,
    orientation P m U hU T (fun W hW => (hT W hW).trans_le' le_add_self)
      M θ ξ hMU hM.nullMeasurableSet hMrect hθpos hθint hξm.aestronglyMeasurable hξ1' hτ⟩, hτ⟩

end DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
