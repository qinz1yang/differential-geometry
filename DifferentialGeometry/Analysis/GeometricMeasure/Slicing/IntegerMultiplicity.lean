/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.LipschitzPushforwardConvergence
public import DifferentialGeometry.Analysis.GeometricMeasure.Slicing.SliceTriple
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.BoundaryLocalization

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

local notation "Eucl " n:max => EuclideanSpace ℝ (Fin n)

namespace DifferentialGeometry.Analysis.GeometricMeasure.Slicing

open Currents
open CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

private theorem continuous_left_inverse :
    ∀ (n P : ℕ), ∃ Λ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P)) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      ContinuousOn Λ {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P) | Function.Injective A} ∧
      ∀ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P), Function.Injective A →
        (Λ A).comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) ∧ ∀ v : EuclideanSpace ℝ (Fin P), ‖A (Λ A v)‖ ≤ ‖v‖ := by
  intro n P
  have hunit : ∀ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P), Function.Injective A →
      IsUnit ((ContinuousLinearMap.adjoint A).comp A) := by
    intro A hA
    have hinj : Function.Injective ((ContinuousLinearMap.adjoint A).comp A) :=
      (ContinuousLinearMap.adjoint_comp_self_injective_iff A).2 hA
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  refine ⟨fun A => (Ring.inverse ((ContinuousLinearMap.adjoint A).comp A)).comp
    (ContinuousLinearMap.adjoint A), ?_, fun A hA => ?_⟩
  · intro A₀ hA₀
    have hadj : Continuous fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P) => ContinuousLinearMap.adjoint A :=
      ContinuousLinearMap.adjoint.continuous
    have hinv : ContinuousAt (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P) =>
        Ring.inverse ((ContinuousLinearMap.adjoint A).comp A)) A₀ := by
      have h := NormedRing.inverse_continuousAt (hunit A₀ hA₀).unit
      rw [IsUnit.unit_spec] at h
      exact h.comp_of_eq (hadj.clm_comp continuous_id).continuousAt rfl
    exact (hinv.clm_comp hadj.continuousAt).continuousWithinAt
  have hu := hunit A hA
  refine ⟨?_, fun v => ?_⟩
  · rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def,
      Ring.inverse_mul_cancel _ hu]
    rfl
  · beta_reduce
    set p := A ((Ring.inverse ((ContinuousLinearMap.adjoint A).comp A)).comp
      (ContinuousLinearMap.adjoint A) v) with hp
    have hAp : ContinuousLinearMap.adjoint A p = ContinuousLinearMap.adjoint A v := by
      have h := congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T (ContinuousLinearMap.adjoint A v))
        (Ring.mul_inverse_cancel _ hu)
      simpa [ContinuousLinearMap.mul_def, hp] using h
    have horth : inner ℝ (v - p) p = 0 := by
      rw [hp, ← ContinuousLinearMap.adjoint_inner_left, ← hp, map_sub, hAp, sub_self,
        inner_zero_left]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [sub_add_cancel] at h
    exact (mul_self_le_mul_self_iff (norm_nonneg p) (norm_nonneg v)).2
      (by nlinarith [mul_self_nonneg ‖v - p‖])



private theorem pointwise_cutoff_tendsto :
    ∀ (P : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (f : EuclideanSpace ℝ (Fin P) → ℝ) (L : ℝ≥0), LipschitzOnWith L f U → ∀ (ν : Measure (EuclideanSpace ℝ (Fin P))) (F : EuclideanSpace ℝ (Fin P) → ℝ), Integrable F ν → (∀ x, x ∉ U → F x = 0) → ∀ (t : ℝ) (χ : ℝ → ℝ → ℝ), (∀ h : ℝ, 0 < h → Measurable (χ h)) → (∀ h s : ℝ, 0 < h → |χ h s| ≤ 1) → (∀ h s : ℝ, 0 < h → s ≤ t - h → χ h s = 1) → (∀ h s : ℝ, 0 < h → t ≤ s → χ h s = 0) → Tendsto (fun h : ℝ => ∫ x, χ h (f x) * F x ∂ν) (𝓝[>] 0) (𝓝 (∫ x in {x | x ∈ U ∧ f x < t}, F x ∂ν)) := by
  intro P U hU f L hf ν F hF hF0 t χ hχm hχb hχ1 hχ0
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  have hgc : Continuous g := hg.continuous
  set A : Set (EuclideanSpace ℝ (Fin P)) := {x | x ∈ U ∧ f x < t} with hA
  have hAeq : A = U ∩ g ⁻¹' Iio t := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      exact ⟨hx, show g x < t from hfg hx ▸ hfx⟩
    · rintro ⟨hx, hgx⟩
      exact ⟨hx, show f x < t from (hfg hx).symm ▸ hgx⟩
  have hAm : MeasurableSet A := by
    rw [hAeq]
    exact (hU.inter (isOpen_Iio.preimage hgc)).measurableSet
  rw [← integral_indicator hAm]
  have hfg' : ∀ h x, χ h (f x) * F x = χ h (g x) * F x := by
    intro h x
    by_cases hx : x ∈ U
    · rw [hfg hx]
    · simp [hF0 x hx]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖) ?_ ?_ hF.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have : (fun x => χ h (f x) * F x) = fun x => χ h (g x) * F x := funext (hfg' h)
    rw [this]
    exact ((hχm h hh).comp hgc.measurable).aestronglyMeasurable.mul hF.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_eq_abs (χ h (f x))]
    calc |χ h (f x)| * ‖F x‖ ≤ 1 * ‖F x‖ := by gcongr; exact hχb h _ hh
      _ = ‖F x‖ := one_mul _
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ U
    · by_cases hft : f x < t
      · rw [indicator_of_mem (show x ∈ A from ⟨hx, hft⟩)]
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hft)] with h hh
        rw [hχ1 h (f x) hh.1 (by linarith [hh.2]), one_mul]
      · rw [indicator_of_notMem (show x ∉ A from fun h => hft h.2)]
        apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        rw [hχ0 h (f x) hh (not_lt.mp hft), zero_mul]
    · rw [indicator_of_notMem (show x ∉ A from fun h => hx h.1), hF0 x hx]
      simp


private theorem extDeriv_smul_eq_smul_add :
    ∀ (P m : ℕ) (ψ : EuclideanSpace ℝ (Fin P) → ℝ) (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) (x : EuclideanSpace ℝ (Fin P)), DifferentiableAt ℝ ψ x → DifferentiableAt ℝ ω x → extDeriv (fun y => ψ y • ω y : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x = ψ x • extDeriv ω x + ContinuousAlternatingMap.alternatizeUncurryFin ((fderiv ℝ ψ x).smulRight (ω x)) := by
  intro P m ψ ω x hψ hω
  simp only [extDeriv, extDeriv]
  rw [fderiv_fun_smul hψ hω, ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul]
private theorem exists_testForm_smul :
    ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (φ : TestFormOn U k) (ψ : EuclideanSpace ℝ (Fin P) → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      ∃ η : TestFormOn U k, ∀ x, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x =
        ψ x • (φ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x := by
  intro P k U φ ψ hψ
  obtain ⟨⟨hφ, hφc⟩, hφU⟩ := φ.2
  exact ⟨⟨ψ • (φ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k), ⟨hψ.smul hφ, hφc.smul_left⟩,
    (tsupport_smul_subset_right ψ _).trans hφU⟩, fun _ => rfl⟩
private theorem exists_testForm_wedge :
    ∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (ω : TestFormOn U m) (α : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α →
      ∃ η : TestFormOn U (m + 1), ∀ x, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x =
        ContinuousAlternatingMap.alternatizeUncurryFin
          ((α x).smulRight ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x)) := by
  intro P m U ω α hα
  obtain ⟨⟨hωs, hωc⟩, hωU⟩ := ω.2
  have hsupp : Function.support (fun x => ContinuousAlternatingMap.alternatizeUncurryFin
      ((α x).smulRight ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x))) ⊆
      Function.support (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) := by
    intro x hx h0
    apply hx
    simp only [h0, ContinuousLinearMap.smulRight_zero]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (EuclideanSpace ℝ (Fin P)) ℝ)
  refine ⟨⟨fun x => ContinuousAlternatingMap.alternatizeUncurryFin
      ((α x).smulRight ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x)),
    ⟨?_, hωc.mono hsupp⟩, (closure_mono hsupp).trans hωU⟩, fun x => rfl⟩
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (EuclideanSpace ℝ (Fin P)) ℝ).contDiff.comp
    (hα.smulRight hωs)


private theorem chart_preimage_null : ∀ (P n : ℕ) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ), 0 < c → (∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → ∀ Z : Set (EuclideanSpace ℝ (Fin P)), (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) Z = 0 → (volume : Measure (EuclideanSpace ℝ (Fin n))) (Ω ∩ Φ ⁻¹' Z) = 0 := by
  intro P n Φ Ω c hc hΦ Z hZ
  have hinj : InjOn Φ Ω := by
    intro w hw w' hw' h
    have h1 := hΦ w hw w' hw'
    rw [h, sub_self, norm_zero] at h1
    have h2 : ‖w - w'‖ ≤ 0 := by
      by_contra h3
      exact absurd h1 (not_le.mpr (mul_pos hc (lt_of_not_ge h3)))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  set Ψ := Function.invFunOn Φ Ω
  have hleft : LeftInvOn Ψ Φ Ω := hinj.leftInvOn_invFunOn
  have hlip : LipschitzOnWith (Real.toNNReal c⁻¹) Ψ (Φ '' Ω) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    rw [hleft hw, hleft hw', dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hΦ w hw w' hw'
  have hsub : Ω ∩ Φ ⁻¹' Z ⊆ Ψ '' (Φ '' Ω ∩ Z) := by
    rintro w ⟨hw, hwZ⟩
    exact ⟨Φ w, ⟨⟨w, hw, rfl⟩, hwZ⟩, hleft hw⟩
  have himg : (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) (Ψ '' (Φ '' Ω ∩ Z)) = 0 := by
    have h1 := (hlip.mono fun _ hy => hy.1).euclideanHausdorffMeasure_image_le (A := Φ '' Ω ∩ Z) n
    have h2 : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (Φ '' Ω ∩ Z) = 0 :=
      measure_mono_null (fun _ hy => hy.2) hZ
    rw [h2, mul_zero] at h1
    exact nonpos_iff_eq_zero.mp h1
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact measure_mono_null hsub himg



private theorem ae_pullback : ∀ (P n : ℕ) (M : Set (EuclideanSpace ℝ (Fin P))) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin P) → Prop), MeasurableSet Ω → Measurable Φ → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M ∩ Φ '' Ω)), p x) → NullMeasurableSet (Ω ∩ Φ ⁻¹' M) (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧ ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ω ∩ Φ ⁻¹' M)), p (Φ w) := by
  intro P n M Φ Ω p hΩ hΦ ⟨c, hc, hanti⟩ hM hp
  have hnull := chart_preimage_null P n Φ Ω c hc hanti
  obtain ⟨B, hBM, hB, hBae⟩ := hM.exists_measurable_subset_ae_eq
  have hS : Ω ∩ Φ ⁻¹' M = (Ω ∩ Φ ⁻¹' B) ∪ (Ω ∩ Φ ⁻¹' (M \ B)) := by
    ext w
    by_cases hw : Φ w ∈ B
    · simp [hw, hBM hw]
    · simp [hw]
  have hSm : NullMeasurableSet (Ω ∩ Φ ⁻¹' M) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [hS]
    exact (hΩ.inter (hΦ hB)).nullMeasurableSet.union_null (hnull _ (ae_eq_set.mp hBae).2)
  refine ⟨hSm, (ae_restrict_iff'₀ hSm).mpr ?_⟩
  have hZ : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ({x | ¬p x} ∩ (M ∩ Φ '' Ω)) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.le_restrict_apply _ _).trans_eq (ae_iff.mp hp))
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) (hnull _ hZ)
  have hw' : ¬(w ∈ Ω ∩ Φ ⁻¹' M → p (Φ w)) := hw
  obtain ⟨⟨hwΩ, hwM⟩, hwp⟩ := not_imp.mp hw'
  exact ⟨hwΩ, hwp, hwM, mem_image_of_mem Φ hwΩ⟩


private theorem chart_nondiff_image_null :
    ∀ (P Q n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ≥0), IsOpen U → LocallyLipschitzOn U f → IsOpen Ω →
      LipschitzOnWith K Φ Ω →
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))
        (Φ '' {w | w ∈ Ω ∧ Φ w ∈ U ∧ ¬ DifferentiableAt ℝ (f ∘ Φ) w}) = 0 := by
  intro P Q n U f Φ Ω K hU hf hΩ hΦ
  have hloc : ∀ w ∈ Ω ∩ Φ ⁻¹' U, ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ w ∈ V ∧ V ⊆ Ω ∧
      ∃ C : ℝ≥0, LipschitzOnWith C (f ∘ Φ) V := by
    rintro w ⟨hwΩ, hwU⟩
    obtain ⟨C, t, ht, hft⟩ := hf hwU
    rw [hU.nhdsWithin_eq hwU] at ht
    have hcont : ContinuousAt Φ w := hΦ.continuousOn.continuousAt (hΩ.mem_nhds hwΩ)
    have hmem : Ω ∩ Φ ⁻¹' t ∈ 𝓝 w := inter_mem (hΩ.mem_nhds hwΩ) (hcont.preimage_mem_nhds ht)
    obtain ⟨V, hVsub, hVo, hwV⟩ := _root_.mem_nhds_iff.1 hmem
    exact ⟨V, hVo, hwV, fun y hy => (hVsub hy).1,
      C * K, hft.comp (hΦ.mono fun y hy => (hVsub hy).1) fun y hy => (hVsub hy).2⟩
  choose! V hVo hwV hVΩ C hC using hloc
  obtain ⟨T, hTsub, hTc, hTU⟩ :=
    TopologicalSpace.isOpen_biUnion_countable (Ω ∩ Φ ⁻¹' U) V fun w hw => hVo w hw
  have hZ : (volume : Measure (EuclideanSpace ℝ (Fin n)))
      {w | w ∈ Ω ∧ Φ w ∈ U ∧ ¬ DifferentiableAt ℝ (f ∘ Φ) w} = 0 := by
    have hcover : {w | w ∈ Ω ∧ Φ w ∈ U ∧ ¬ DifferentiableAt ℝ (f ∘ Φ) w} ⊆
        ⋃ w ∈ T, {y | y ∈ V w ∧ ¬ DifferentiableAt ℝ (f ∘ Φ) y} := by
      rintro y ⟨hyΩ, hyU, hyd⟩
      have hy : y ∈ ⋃ w ∈ T, V w := hTU ▸ mem_biUnion ⟨hyΩ, hyU⟩ (hwV y ⟨hyΩ, hyU⟩)
      obtain ⟨w, hwT, hyV⟩ := mem_iUnion₂.1 hy
      exact mem_biUnion hwT ⟨hyV, hyd⟩
    refine measure_mono_null hcover ((measure_biUnion_null_iff hTc).2 fun w hwT => ?_)
    have hw := hTsub hwT
    have hR := (hC w hw).ae_differentiableWithinAt_of_mem (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    rw [ae_iff] at hR
    refine measure_mono_null (fun y hy => ?_) hR
    obtain ⟨hyV, hyd⟩ := hy
    exact fun h => hyd ((h hyV).differentiableAt ((hVo w hw).mem_nhds hyV))
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hZ
  have himage := LipschitzOnWith.euclideanHausdorffMeasure_image_le
    (Y := EuclideanSpace ℝ (Fin P)) n (hΦ.mono fun w (hw : w ∈ {w | w ∈ Ω ∧ Φ w ∈ U ∧
      ¬ DifferentiableAt ℝ (f ∘ Φ) w}) => hw.1)
  rw [hZ, mul_zero] at himage
  exact nonpos_iff_eq_zero.1 himage


 
private theorem coarea_null_sets : ∀ (P : ℕ) (μ ν : Measure (Eucl P)) (M : Set (Eucl P)) (f : Eucl P → ℝ) (G : Eucl P → Eucl P), Measurable f → Measurable G → (∀ g : Eucl P → ℝ≥0∞, Measurable g → AEMeasurable (fun t : ℝ => ∫⁻ x in M ∩ f ⁻¹' {t}, g x ∂ν) (volume : Measure ℝ) ∧ ∫⁻ t, (∫⁻ x in M ∩ f ⁻¹' {t}, g x ∂ν) ∂(volume : Measure ℝ) = ∫⁻ x in M, ‖G x‖ₑ * g x ∂μ) → (∀ c : ℝ, ∀ᵐ x ∂(μ.restrict M), f x = c → G x = 0) ∧ ∀ Z : Set (Eucl P), Z ⊆ M → μ Z = 0 → ∀ᵐ t ∂(volume : Measure ℝ), ν (Z ∩ f ⁻¹' {t}) = 0 := by
  intro P μ ν M f G hf hG CA
  constructor
  · intro c
    have hmc : MeasurableSet (f ⁻¹' {c}) := hf (measurableSet_singleton c)
    obtain ⟨-, hCA⟩ := CA ((f ⁻¹' {c}).indicator 1) (measurable_one.indicator hmc)
    
    have hslice : ∀ t, t ≠ c → ∫⁻ x in M ∩ f ⁻¹' {t}, (f ⁻¹' {c}).indicator 1 x ∂ν = 0 := by
      intro t ht
      rw [lintegral_indicator_one hmc, Measure.restrict_apply hmc]
      convert measure_empty (μ := ν)
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro hxc _ hxt
      exact ht (hxt.symm.trans hxc)
    
    have hL : ∫⁻ t, (∫⁻ x in M ∩ f ⁻¹' {t}, (f ⁻¹' {c}).indicator 1 x ∂ν)
        ∂(volume : Measure ℝ) = 0 := by
      have : (fun t => ∫⁻ x in M ∩ f ⁻¹' {t}, (f ⁻¹' {c}).indicator 1 x ∂ν) =ᵐ[volume] 0 := by
        have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c := by
          simp [ae_iff, measure_singleton]
        filter_upwards [hne] with t ht
        exact hslice t ht
      rw [lintegral_congr_ae this]
      simp
    
    rw [hL] at hCA
    have hmeas : AEMeasurable (fun x => ‖G x‖ₑ * (f ⁻¹' {c}).indicator 1 x) (μ.restrict M) :=
      (hG.enorm.mul (measurable_one.indicator hmc)).aemeasurable
    have h0 := (lintegral_eq_zero_iff' hmeas).1 hCA.symm
    filter_upwards [h0] with x hx hfx
    have hxc : x ∈ f ⁻¹' {c} := hfx
    simp only [Pi.zero_apply, indicator_of_mem hxc, Pi.one_apply, mul_one, enorm_eq_zero] at hx
    exact hx
  · intro Z hZM hZ
    
    have hZ'm : MeasurableSet (toMeasurable μ Z) := measurableSet_toMeasurable μ Z
    have hZ'0 : μ (toMeasurable μ Z) = 0 := by rw [measure_toMeasurable]; exact hZ
    obtain ⟨hae, hCA⟩ := CA ((toMeasurable μ Z).indicator 1) (measurable_one.indicator hZ'm)
    
    have hR : ∫⁻ x in M, ‖G x‖ₑ * (toMeasurable μ Z).indicator 1 x ∂μ = 0 := by
      have hnull : ∀ᵐ x ∂μ, x ∉ toMeasurable μ Z := measure_eq_zero_iff_ae_notMem.1 hZ'0
      have : (fun x => ‖G x‖ₑ * (toMeasurable μ Z).indicator 1 x) =ᵐ[μ.restrict M] 0 := by
        filter_upwards [ae_restrict_of_ae hnull] with x hx
        simp [indicator_of_notMem hx]
      rw [lintegral_congr_ae this]
      simp
    
    rw [hR] at hCA
    have h0 := (lintegral_eq_zero_iff' hae).1 hCA
    filter_upwards [h0] with t ht
    simp only [Pi.zero_apply] at ht
    rw [lintegral_indicator_one hZ'm, Measure.restrict_apply hZ'm] at ht
    refine measure_mono_null (fun x hx => ?_) ht
    exact ⟨subset_toMeasurable μ Z hx.1, hZM hx.1, hx.2⟩

 
private theorem mollify :
    ∀ (P : ℕ) (h : Eucl P → ℝ) (L : ℝ≥0), LipschitzWith L h → ∃ g : ℕ → Eucl P → ℝ,
      (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k)) ∧ (∀ k, LipschitzWith L (g k)) ∧
        TendstoUniformly g h atTop := by
  intro P h L hL
  
  have hbump : ∀ k : ℕ, ∃ ρ : Eucl P → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ ∧
      HasCompactSupport ρ ∧ (∀ y, 0 ≤ ρ y) ∧
      Function.support ρ ⊆ ball (0 : Eucl P) (1 / ((k : ℝ) + 1)) ∧ ∫ y, ρ y = 1 := by
    intro k
    have hσ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    let φ : ContDiffBump (0 : Eucl P) :=
      ⟨1 / ((k : ℝ) + 1) / 2, 1 / ((k : ℝ) + 1), half_pos hσ, half_lt_self hσ⟩
    have hint : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have hpos : 0 < ∫ y, φ y := by
      refine (integral_pos_iff_support_of_nonneg φ.nonneg' hint).mpr ?_
      rw [φ.support_eq]
      exact measure_ball_pos _ _ hσ
    have hsupp : Function.support (fun y => φ y / ∫ y, φ y) ⊆ Function.support φ :=
      fun y hy h0 => hy (by simp [h0])
    refine ⟨fun y => φ y / ∫ y, φ y, φ.contDiff.div_const _, φ.hasCompactSupport.mono hsupp,
      fun y => div_nonneg φ.nonneg hpos.le, φ.support_eq ▸ hsupp, ?_⟩
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const]
    exact mul_inv_cancel₀ hpos.ne'
  choose ρ hρs hρc hρn hρsupp hρi using hbump
  have hρint : ∀ k, Integrable (ρ k) := fun k => integrable_of_integral_eq_one (hρi k)
  
  have hex : ∀ k, ConvolutionExists (ρ k) h (ContinuousLinearMap.lsmul ℝ ℝ) volume := fun k =>
    (hρc k).convolutionExists_left _ (hρs k).continuous hL.continuous.locallyIntegrable
  refine ⟨fun k => convolution (ρ k) h (ContinuousLinearMap.lsmul ℝ ℝ) volume, ?_, ?_, ?_⟩
  
  · intro k
    exact (hρc k).contDiff_convolution_left _ (hρs k) hL.continuous.locallyIntegrable
  
  · intro k
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    have hx := (hex k x).integrable
    have hx' := (hex k x').integrable
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hx hx' ⊢
    rw [dist_eq_norm, ← integral_sub hx hx']
    refine (norm_integral_le_of_norm_le ((hρint k).mul_const ((L : ℝ) * dist x x'))
      (Eventually.of_forall fun t => ?_)).trans ?_
    · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hρn k t), ← dist_eq_norm]
      gcongr
      · exact hρn k t
      · calc dist (h (x - t)) (h (x' - t)) ≤ L * dist (x - t) (x' - t) := hL.dist_le_mul _ _
          _ = L * dist x x' := by rw [dist_sub_right]
    · rw [integral_mul_const, hρi k, one_mul]
  
  · have hbound : ∀ k x, dist (convolution (ρ k) h (ContinuousLinearMap.lsmul ℝ ℝ) volume x) (h x)
        ≤ L * (1 / ((k : ℝ) + 1)) := by
      intro k x
      refine dist_convolution_le (by positivity) (hρsupp k) (hρn k) (hρi k)
        hL.continuous.aestronglyMeasurable fun y hy => ?_
      calc dist (h y) (h x) ≤ L * dist y x := hL.dist_le_mul _ _
        _ ≤ L * (1 / ((k : ℝ) + 1)) := by
          gcongr
          exact (mem_ball.mp hy).le
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hlim : Tendsto (fun k : ℕ => (L : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (L : ℝ)
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk x
    rw [dist_comm]
    exact (hbound k x).trans_lt hk

 
private theorem multiplier_tendsto :
    ∀ (P : ℕ) (ν : Measure (Eucl P)) (F : Eucl P → ℝ) (K : Set (Eucl P)) (f : Eucl P → ℝ)
      (g : ℕ → Eucl P → ℝ), Integrable F ν → IsCompact K → (∀ x, x ∉ K → F x = 0) →
      Continuous f → (∀ k, Continuous (g k)) → TendstoUniformly g f atTop →
      Tendsto (fun k => ∫ x, g k x * F x ∂ν) atTop (𝓝 (∫ x, f x * F x ∂ν)) := by
  intro P ν F K f g hF hK hFK hf hg hgf
  
  
  have hint : ∀ φ : Eucl P → ℝ, Continuous φ → Integrable (fun x => φ x * F x) ν := by
    intro φ hφ
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
    refine (hF.norm.const_mul B).mono' (hφ.aestronglyMeasurable.mul hF.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    by_cases hx : x ∈ K
    · exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)
    · simp [hFK x hx]
  
  
  set I := ∫ x, ‖F x‖ ∂ν
  have hI : 0 ≤ I := integral_nonneg fun x => norm_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (I + 1) := div_pos hε (by linarith)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hgf _ hδ)
  refine ⟨k₀, fun k hk => ?_⟩
  rw [dist_eq_norm, ← integral_sub (hint _ (hg k)) (hint _ hf)]
  calc ‖∫ x, (g k x * F x - f x * F x) ∂ν‖ ≤ ∫ x, ε / (I + 1) * ‖F x‖ ∂ν := by
        refine norm_integral_le_of_norm_le (hF.norm.const_mul _) (ae_of_all _ fun x => ?_)
        rw [← sub_mul, norm_mul, ← dist_eq_norm, dist_comm]
        exact mul_le_mul_of_nonneg_right (hk₀ k hk x).le (norm_nonneg _)
    _ = ε / (I + 1) * I := integral_const_mul _ _
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

 
private theorem smooth_leibniz :
    ∀ (P m : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) (m + 1)) (T : CurrentOn U (m + 1)), (∀ η : TestFormOn U (m + 1), T η = rectifiableCurrentIntegral (m + 1) M θ ξ η) → ∀ (μ : Measure (Eucl P)) (v : Eucl P → NVector (Eucl P) (m + 1)) (μ' : Measure (Eucl P)) (v' : Eucl P → NVector (Eucl P) m), IsMeasureRepresentation T μ v → IsMeasureRepresentation T.boundary μ' v' → ∀ (ω : TestFormOn U m) (ψ : Eucl P → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → ∫ x in M, θ x * ξ x (ContinuousAlternatingMap.alternatizeUncurryFin ((fderiv ℝ ψ x).smulRight ((ω : EuclideanForm (Eucl P) m) x))) ∂(μHE[m + 1] : Measure (Eucl P)) = (∫ x, ψ x * v' x ((ω : EuclideanForm (Eucl P) m) x) ∂μ') - (∫ x, ψ x * v x (extDeriv (ω : EuclideanForm (Eucl P) m) x) ∂μ) := by
  intro P m U M θ ξ T hT μ v μ' v' hv hv' ω ψ hψ
  
  have hdω : ((extDerivTestOn U m ω : TestFormOn U (m + 1)) :
      EuclideanForm (Eucl P) (m + 1)) = extDeriv (ω : EuclideanForm (Eucl P) m) :=
    rfl
  obtain ⟨η₁, hη₁⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Slicing.exists_testForm_smul P m U ω ψ hψ
  obtain ⟨η₂, hη₂⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Slicing.exists_testForm_smul P (m + 1) U (extDerivTestOn U m ω) ψ hψ
  obtain ⟨η₃, hη₃⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Slicing.exists_testForm_wedge P m U ω (fderiv ℝ ψ) (hψ.fderiv_right (by simp))
  
  have hd : extDerivTestOn U m η₁ = η₂ + η₃ := by
    have hω : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ω : EuclideanForm (Eucl P) m) := ω.2.1.1
    have h₁ : (η₁ : EuclideanForm (Eucl P) m) =
        fun y => ψ y • (ω : EuclideanForm (Eucl P) m) y := funext hη₁
    apply Subtype.ext
    funext x
    change extDeriv (η₁ : EuclideanForm (Eucl P) m) x =
      (η₂ : EuclideanForm (Eucl P) (m + 1)) x + (η₃ : EuclideanForm (Eucl P) (m + 1)) x
    rw [h₁, hη₂, hη₃, hdω, DifferentialGeometry.Analysis.GeometricMeasure.Slicing.extDeriv_smul_eq_smul_add P m ψ _ x
      (hψ.differentiable (by simp) x) (hω.differentiable (by simp) x)]
  
  have hb : T.boundary η₁ = T η₂ + T η₃ := by
    rw [CurrentOn.boundary_apply, hd]
    exact map_add T.toAlgebraicCurrent η₂ η₃
  
  have h₁ : T.boundary η₁ = ∫ x, ψ x * v' x ((ω : EuclideanForm (Eucl P) m) x) ∂μ' := by
    simp only [(hv' η₁).2, hη₁, map_smul, smul_eq_mul]
  have h₂ : T η₂ =
      ∫ x, ψ x * v x (extDeriv (ω : EuclideanForm (Eucl P) m) x) ∂μ := by
    simp only [(hv η₂).2, hη₂, hdω, map_smul, smul_eq_mul]
  have h₃ : T η₃ = ∫ x in M, θ x * ξ x (ContinuousAlternatingMap.alternatizeUncurryFin
      ((fderiv ℝ ψ x).smulRight ((ω : EuclideanForm (Eucl P) m) x)))
      ∂(μHE[m + 1] : Measure (Eucl P)) := by
    simp only [hT η₃, rectifiableCurrentIntegral, hη₃]
  rw [← h₁, ← h₂, ← h₃, hb]
  ring

 
private theorem borel_density :
    ∀ (P m : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) (m + 1)) (G : Eucl P → Eucl P) (ω : TestFormOn U m), IsRectifiableTriple U (m + 1) M θ ξ → Measurable G → ∃ g : Eucl P → ℝ, Measurable g ∧ Integrable g ((μHE[m + 1] : Measure (Eucl P)).restrict M) ∧ (∀ x, G x = 0 → g x = 0) ∧ ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), (G x ≠ 0 → g x = θ x * (ξ x).comp ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).comp (ContinuousLinearMap.smulRightL ℝ (Eucl P) (Covector (Eucl P) m) (innerSL ℝ (‖G x‖⁻¹ • G x)))) ((ω : EuclideanForm (Eucl P) m) x)) ∧ θ x * ξ x (ContinuousAlternatingMap.alternatizeUncurryFin ((innerSL ℝ (G x)).smulRight ((ω : EuclideanForm (Eucl P) m) x))) = ‖G x‖ * g x := by
  intro P m U M θ ξ G ω hM hG
  have hwc : Continuous (ω : EuclideanForm (Eucl P) m) := ω.2.1.1.continuous
  have hKc : IsCompact (tsupport (ω : EuclideanForm (Eucl P) m)) := ω.2.1.2
  have hKU : tsupport (ω : EuclideanForm (Eucl P) m) ⊆ U := ω.2.2
  obtain ⟨K, hK⟩ : ∃ K : Set (Eucl P), K = tsupport (ω : EuclideanForm (Eucl P) m) := ⟨_, rfl⟩
  rw [← hK] at hKc hKU
  have hKm : MeasurableSet K := hK ▸ (isClosed_tsupport _).measurableSet
  have hw0 : ∀ x, x ∉ K → (ω : EuclideanForm (Eucl P) m) x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (hK ▸ hx)
  obtain ⟨Cw, hCw⟩ := hwc.bounded_above_of_compact_support ω.2.1.2
  
  have hθK : IntegrableOn θ (M ∩ K) (μHE[m + 1] : Measure (Eucl P)) := hM.integrableOn K hKc hKU
  obtain ⟨θ', hθ'm, hθθ'⟩ := hθK.aestronglyMeasurable
  obtain ⟨ξ', hξ'm, hξξ'⟩ := hM.aestronglyMeasurable
  
  have hνm : Measurable (fun x => ‖G x‖⁻¹ • G x) := (hG.norm.inv).smul hG
  have hνle : ∀ x, ‖‖G x‖⁻¹ • G x‖ ≤ 1 := by
    intro x
    rw [norm_smul, norm_inv, norm_norm]
    by_cases h : ‖G x‖ = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  obtain ⟨β, hβ⟩ : ∃ β : Eucl P → Covector (Eucl P) (m + 1), β = fun x =>
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((innerSL ℝ (‖G x‖⁻¹ • G x)).smulRight ((ω : EuclideanForm (Eucl P) m) x)) := ⟨_, rfl⟩
  have hBc : Continuous (fun p : Eucl P × Covector (Eucl P) m =>
      ContinuousAlternatingMap.alternatizeUncurryFin ((innerSL ℝ p.1).smulRight p.2)) := by
    have h2 : Continuous (fun p : Eucl P × Covector (Eucl P) m => (innerSL ℝ p.1).smulRight p.2) :=
      (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := Eucl P) (F := Covector (Eucl P) m)).continuous.comp
        (((innerSL ℝ).continuous.comp continuous_fst).prodMk continuous_snd)
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).continuous.comp h2
  have hβm : StronglyMeasurable β := by
    have h3 : StronglyMeasurable (fun x => ((‖G x‖⁻¹ • G x : Eucl P), (ω : EuclideanForm (Eucl P) m) x)) :=
      hνm.stronglyMeasurable.prodMk hwc.stronglyMeasurable
    have h4 := hBc.comp_stronglyMeasurable h3
    beta_reduce at h4
    rw [hβ]; exact h4
  have hβle : ∀ x, ‖β x‖ ≤ (m + 1) * Cw := by
    intro x
    rw [hβ]
    calc ‖ContinuousAlternatingMap.alternatizeUncurryFin
            ((innerSL ℝ (‖G x‖⁻¹ • G x)).smulRight ((ω : EuclideanForm (Eucl P) m) x))‖
        ≤ ((m : ℝ) + 1) * ‖(innerSL ℝ (‖G x‖⁻¹ • G x)).smulRight ((ω : EuclideanForm (Eucl P) m) x)‖ :=
          ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _
      _ = ((m : ℝ) + 1) * (‖‖G x‖⁻¹ • G x‖ * ‖(ω : EuclideanForm (Eucl P) m) x‖) := by
          rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
      _ ≤ ((m : ℝ) + 1) * (1 * Cw) := by
          gcongr
          · exact hνle x
          · exact hCw x
      _ = (m + 1) * Cw := by ring
  have hξβm : StronglyMeasurable (fun x => ξ' x (β x)) := by
    have h4 := (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hξ'm.prodMk hβm)
    beta_reduce at h4
    exact h4
  
  have hSm : MeasurableSet {x | x ∈ K ∧ G x ≠ 0} :=
    hKm.inter (hG (measurableSet_singleton (0 : Eucl P))).compl
  obtain ⟨g, hg⟩ : ∃ g : Eucl P → ℝ,
      g = {x | x ∈ K ∧ G x ≠ 0}.indicator (fun x => θ' x * ξ' x (β x)) := ⟨_, rfl⟩
  have hgm : Measurable g := by
    rw [hg]
    exact (hθ'm.measurable.mul hξβm.measurable).indicator hSm
  
  have hθae : ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), x ∈ K → θ x = θ' x := by
    have : ∀ᵐ x ∂(((μHE[m + 1] : Measure (Eucl P)).restrict M).restrict K), θ x = θ' x := by
      rw [Measure.restrict_restrict hKm, inter_comm]; exact hθθ'
    exact (ae_restrict_iff' hKm).1 this
  have hunit : ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M),
      ∀ α : Covector (Eucl P) (m + 1), |ξ x α| ≤ ‖α‖ := by
    filter_upwards [hM.orients] with x hx
    obtain ⟨τ, hτ, -, hξx⟩ := hx
    intro α
    have h1 : |simpleNVector τ α| ≤ ‖α‖ := by
      rw [simpleNVector_apply, ← Real.norm_eq_abs]
      calc ‖α τ‖ ≤ ‖α‖ * ∏ i, ‖τ i‖ := α.le_opNorm τ
        _ = ‖α‖ := by simp [hτ.1]
    rcases hξx with h | h
    · rw [h]; exact h1
    · rw [h]; simpa [abs_neg] using h1
  refine ⟨g, hgm, ?_, ?_, ?_⟩
  · have hθ'K : IntegrableOn θ' (M ∩ K) (μHE[m + 1] : Measure (Eucl P)) := hθK.congr_fun_ae hθθ'
    have hind : Integrable (K.indicator θ') ((μHE[m + 1] : Measure (Eucl P)).restrict M) := by
      rw [integrable_indicator_iff hKm, IntegrableOn, Measure.restrict_restrict hKm, inter_comm]
      exact hθ'K
    refine Integrable.mono' ((hind.norm).const_mul ((m + 1) * Cw)) hgm.aestronglyMeasurable ?_
    filter_upwards [hξξ', hunit] with x hξx hux
    by_cases hS : x ∈ K ∧ G x ≠ 0
    · rw [hg, indicator_of_mem (show x ∈ {x | x ∈ K ∧ G x ≠ 0} from hS), indicator_of_mem hS.1, norm_mul]
      have : ‖ξ' x (β x)‖ ≤ (m + 1) * Cw := by
        rw [← hξx, Real.norm_eq_abs]; exact (hux (β x)).trans (hβle x)
      calc ‖θ' x‖ * ‖ξ' x (β x)‖ ≤ ‖θ' x‖ * ((m + 1) * Cw) := by gcongr
        _ = (m + 1) * Cw * ‖θ' x‖ := by ring
    · rw [hg, indicator_of_notMem (show x ∉ {x | x ∈ K ∧ G x ≠ 0} from hS), norm_zero]
      have hCw0 : 0 ≤ Cw := (norm_nonneg _).trans (hCw x)
      positivity
  · intro x hx
    rw [hg, indicator_of_notMem (show x ∉ {x | x ∈ K ∧ G x ≠ 0} from fun h => h.2 hx)]
  · filter_upwards [hξξ', hθae] with x hξx hθx
    have hcomp : (ξ x).comp ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).comp
        (ContinuousLinearMap.smulRightL ℝ (Eucl P) (Covector (Eucl P) m) (innerSL ℝ (‖G x‖⁻¹ • G x))))
          ((ω : EuclideanForm (Eucl P) m) x) = ξ x (β x) := by
      rw [hβ]; rfl
    have part1 : G x ≠ 0 → g x = θ x * ξ x (β x) := by
      intro hG0
      by_cases hxK : x ∈ K
      · rw [hg, indicator_of_mem (show x ∈ {x | x ∈ K ∧ G x ≠ 0} from ⟨hxK, hG0⟩), hθx hxK, hξx]
      · have hβ0 : β x = 0 := by
          have hsr : (innerSL ℝ (‖G x‖⁻¹ • G x)).smulRight (0 : Covector (Eucl P) m) = 0 := by
            ext y; simp
          rw [hβ]
          simp only [hw0 x hxK, hsr]
          exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ)
        rw [hg, indicator_of_notMem (show x ∉ {x | x ∈ K ∧ G x ≠ 0} from fun h => hxK h.1), hβ0,
          map_zero, mul_zero]
    refine ⟨fun hG0 => by rw [hcomp]; exact part1 hG0, ?_⟩
    by_cases hG0 : G x = 0
    · have h0 : ContinuousAlternatingMap.alternatizeUncurryFin (0 : Eucl P →L[ℝ] Covector (Eucl P) m) = 0 :=
        map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ)
      simp [hG0, h0]
    · have hGν : G x = ‖G x‖ • (‖G x‖⁻¹ • G x) := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hG0), one_smul]
      have hlin : ∀ (c : ℝ) (v : Eucl P) (α : Covector (Eucl P) m),
          (innerSL ℝ (c • v)).smulRight α = c • (innerSL ℝ v).smulRight α := by
        intro c v α
        ext y; simp [smul_smul]
      have hsm : (innerSL ℝ (G x)).smulRight ((ω : EuclideanForm (Eucl P) m) x) =
          ‖G x‖ • (innerSL ℝ (‖G x‖⁻¹ • G x)).smulRight ((ω : EuclideanForm (Eucl P) m) x) := by
        rw [← hlin]
        congr 2
      have hβx : β x = ContinuousAlternatingMap.alternatizeUncurryFin
          ((innerSL ℝ (‖G x‖⁻¹ • G x)).smulRight ((ω : EuclideanForm (Eucl P) m) x)) := by rw [hβ]
      rw [hsm, ContinuousAlternatingMap.alternatizeUncurryFin_smul, map_smul, smul_eq_mul, ← hβx,
        part1 hG0]
      ring

 
private theorem signed_coarea :
    ∀ (P : ℕ) (μ ν : Measure (Eucl P)) (M : Set (Eucl P)) (f : Eucl P → ℝ) (G : Eucl P → Eucl P) (g : Eucl P → ℝ), Measurable f → Measurable G → Measurable g → Integrable (fun x => ‖G x‖ * g x) (μ.restrict M) → (∀ h : Eucl P → ℝ≥0∞, Measurable h → AEMeasurable (fun t : ℝ => ∫⁻ x in M ∩ f ⁻¹' {t}, h x ∂ν) (volume : Measure ℝ) ∧ ∫⁻ t, (∫⁻ x in M ∩ f ⁻¹' {t}, h x ∂ν) ∂(volume : Measure ℝ) = ∫⁻ x in M, ‖G x‖ₑ * h x ∂μ) → Integrable (fun t : ℝ => ∫ x in M ∩ f ⁻¹' {t}, g x ∂ν) (volume : Measure ℝ) ∧ ∀ a b : ℝ, ∫ x in M ∩ f ⁻¹' Ioo a b, ‖G x‖ * g x ∂μ = ∫ t in Ioo a b, (∫ x in M ∩ f ⁻¹' {t}, g x ∂ν) := by
  intro P μ ν M f G g hf hG hg hGg CA
  
  have hgp : Measurable (fun x => ENNReal.ofReal (g x)) := ENNReal.measurable_ofReal.comp hg
  have hgn : Measurable (fun x => ENNReal.ofReal (-g x)) := ENNReal.measurable_ofReal.comp hg.neg
  obtain ⟨hφpm, hφp⟩ := CA _ hgp
  obtain ⟨hφnm, hφn⟩ := CA _ hgn
  have hprod : ∀ x, ‖G x‖ₑ * ENNReal.ofReal (g x) = ENNReal.ofReal (‖G x‖ * g x) := by
    intro x; rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  have hprodn : ∀ x, ‖G x‖ₑ * ENNReal.ofReal (-g x) = ENNReal.ofReal (-(‖G x‖ * g x)) := by
    intro x; rw [← mul_neg, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  
  have hfinp : ∫⁻ t, (∫⁻ x in M ∩ f ⁻¹' {t}, ENNReal.ofReal (g x) ∂ν) ∂(volume : Measure ℝ) ≠ ∞ := by
    rw [hφp]; simp_rw [hprod]; exact hGg.lintegral_lt_top.ne
  have hfinn : ∫⁻ t, (∫⁻ x in M ∩ f ⁻¹' {t}, ENNReal.ofReal (-g x) ∂ν) ∂(volume : Measure ℝ) ≠ ∞ := by
    rw [hφn]; simp_rw [hprodn]; exact hGg.neg.lintegral_lt_top.ne
  have hltp := ae_lt_top' hφpm hfinp
  have hltn := ae_lt_top' hφnm hfinn
  
  have hae : (fun t : ℝ => ∫ x in M ∩ f ⁻¹' {t}, g x ∂ν) =ᵐ[volume]
      fun t => (∫⁻ x in M ∩ f ⁻¹' {t}, ENNReal.ofReal (g x) ∂ν).toReal -
        (∫⁻ x in M ∩ f ⁻¹' {t}, ENNReal.ofReal (-g x) ∂ν).toReal := by
    filter_upwards [hltp, hltn] with t htp htn
    have hint : Integrable g (ν.restrict (M ∩ f ⁻¹' {t})) := by
      refine ⟨hg.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have : (fun x => ‖g x‖ₑ) = fun x => ENNReal.ofReal (g x) + ENNReal.ofReal (-g x) := by
        funext x
        rw [Real.enorm_eq_ofReal_abs]
        rcases le_total 0 (g x) with h | h
        · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (by linarith : -g x ≤ 0), add_zero]
        · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
      rw [this, lintegral_add_left hgp]
      exact ENNReal.add_lt_top.2 ⟨htp, htn⟩
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
  have hψ : Integrable (fun t => (∫⁻ x in M ∩ f ⁻¹' {t}, ENNReal.ofReal (g x) ∂ν).toReal -
        (∫⁻ x in M ∩ f ⁻¹' {t}, ENNReal.ofReal (-g x) ∂ν).toReal) (volume : Measure ℝ) :=
    (integrable_toReal_of_lintegral_ne_top hφpm hfinp).sub
      (integrable_toReal_of_lintegral_ne_top hφnm hfinn)
  refine ⟨hψ.congr hae.symm, fun a b => ?_⟩
  have hE : MeasurableSet (f ⁻¹' Ioo a b) := hf measurableSet_Ioo
  
  have part : ∀ h : Eucl P → ℝ≥0∞, Measurable h →
      ∫⁻ x in M ∩ f ⁻¹' Ioo a b, ‖G x‖ₑ * h x ∂μ = ∫⁻ t in Ioo a b, (∫⁻ x in M ∩ f ⁻¹' {t}, h x ∂ν) := by
    intro h hh
    obtain ⟨-, hCA⟩ := CA ((f ⁻¹' Ioo a b).indicator h) (hh.indicator hE)
    have hL : ∀ t, ∫⁻ x in M ∩ f ⁻¹' {t}, (f ⁻¹' Ioo a b).indicator h x ∂ν =
        (Ioo a b).indicator (fun t => ∫⁻ x in M ∩ f ⁻¹' {t}, h x ∂ν) t := by
      intro t
      have hft : ∀ᵐ x ∂(ν.restrict (M ∩ f ⁻¹' {t})), f x = t := by
        have hmeas : MeasurableSet {a | ¬f a = t} := (hf (measurableSet_singleton t)).compl
        rw [ae_iff, Measure.restrict_apply hmeas]
        convert measure_empty (μ := ν)
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff,
          mem_empty_iff_false, iff_false, not_and]
        intro h1 _ h2
        exact h1 h2
      by_cases ht : t ∈ Ioo a b
      · rw [indicator_of_mem ht]
        apply lintegral_congr_ae
        filter_upwards [hft] with x hx
        rw [indicator_of_mem (show x ∈ f ⁻¹' Ioo a b by simp [mem_preimage, hx, ht])]
      · rw [indicator_of_notMem ht]
        rw [← lintegral_zero]
        apply lintegral_congr_ae
        filter_upwards [hft] with x hx
        rw [indicator_of_notMem (show x ∉ f ⁻¹' Ioo a b by simp [mem_preimage, hx, ht])]
    simp_rw [hL] at hCA
    rw [lintegral_indicator measurableSet_Ioo] at hCA
    rw [hCA]
    have : ∀ x, ‖G x‖ₑ * (f ⁻¹' Ioo a b).indicator h x = (f ⁻¹' Ioo a b).indicator (fun x => ‖G x‖ₑ * h x) x := by
      intro x
      by_cases hx : x ∈ f ⁻¹' Ioo a b
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx]
    simp_rw [this]
    rw [lintegral_indicator hE, Measure.restrict_restrict hE, inter_comm]
  have hpp := part _ hgp
  have hnn := part _ hgn
  have hGgE : Integrable (fun x => ‖G x‖ * g x) (μ.restrict (M ∩ f ⁻¹' Ioo a b)) :=
    hGg.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hGgE]
  simp_rw [← hprod, ← hprodn]
  rw [hpp, hnn]
  rw [integral_congr_ae (ae_restrict_of_ae hae)]
  rw [integral_sub (integrable_toReal_of_lintegral_ne_top hφpm hfinp).restrict
    (integrable_toReal_of_lintegral_ne_top hφnm hfinn).restrict]
  rw [integral_toReal hφpm.restrict (ae_restrict_of_ae hltp),
    integral_toReal hφnm.restrict (ae_restrict_of_ae hltn)]

 
private theorem slice_ae_transfer :
    ∀ (P : ℕ) (μ ν : Measure (Eucl P)) (M S : Set (Eucl P)) (f g F : Eucl P → ℝ), NullMeasurableSet M μ → MeasurableSet S → Measurable f → (∀ Z : Set (Eucl P), Z ⊆ M → μ Z = 0 → ∀ᵐ t ∂(volume : Measure ℝ), ν (Z ∩ f ⁻¹' {t}) = 0) → (∀ x, x ∉ S → g x = 0) → (∀ᵐ x ∂(μ.restrict M), x ∈ S → g x = F x) → ∀ᵐ t ∂(volume : Measure ℝ), ∫ x in M ∩ f ⁻¹' {t}, g x ∂ν = ∫ x in {x | x ∈ M ∧ f x = t ∧ x ∈ S}, F x ∂ν := by
  intro P μ ν M S f g F hM hS hf hNT hg0 hgF
  
  obtain ⟨M₁, hM₁M, hM₁m, hM₁ae⟩ := hM.exists_measurable_subset_ae_eq
  have hZ₁ : μ ({x | ¬(x ∈ S → g x = F x)} ∩ M) = 0 :=
    le_antisymm ((Measure.le_restrict_apply M _).trans (ae_iff.1 hgF).le) (zero_le)
  have hZ₂ : μ (M \ M₁) = 0 := (ae_eq_set.1 hM₁ae).2
  have hZ : μ (({x | ¬(x ∈ S → g x = F x)} ∩ M) ∪ (M \ M₁)) = 0 := measure_union_null hZ₁ hZ₂
  
  filter_upwards [hNT _ (union_subset inter_subset_right sdiff_subset) hZ] with t ht
  have hft : MeasurableSet (f ⁻¹' {t}) := hf (measurableSet_singleton t)
  
  have hA : (M ∩ f ⁻¹' {t} : Set (Eucl P)) =ᵐ[ν] (M₁ ∩ f ⁻¹' {t} : Set (Eucl P)) := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ ht
      intro x hx
      exact ⟨Or.inr ⟨hx.1.1, fun h => hx.2 ⟨h, hx.1.2⟩⟩, hx.1.2⟩
    · rw [sdiff_eq_empty.2 (inter_subset_inter_left _ hM₁M), measure_empty]
  have hB : ({x | x ∈ M ∧ f x = t ∧ x ∈ S} : Set (Eucl P)) =ᵐ[ν] (M₁ ∩ f ⁻¹' {t} ∩ S : Set (Eucl P)) := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ ht
      rintro x ⟨⟨hxM, hxt, hxS⟩, hx⟩
      refine ⟨Or.inr ⟨hxM, fun h => hx ⟨⟨h, hxt⟩, hxS⟩⟩, hxt⟩
    · have : (M₁ ∩ f ⁻¹' {t} ∩ S : Set (Eucl P)) \ {x | x ∈ M ∧ f x = t ∧ x ∈ S} = ∅ := by
        ext x
        simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact h2 (hM₁M h1.1.1) h1.1.2 h1.2
      rw [this, measure_empty]
  rw [Measure.restrict_congr_set hA, Measure.restrict_congr_set hB]
  
  have hgS : (fun x => g x) = S.indicator g := by
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hg0 x hx]
  rw [show (∫ x in M₁ ∩ f ⁻¹' {t}, g x ∂ν) = ∫ x in M₁ ∩ f ⁻¹' {t}, S.indicator g x ∂ν by
    rw [← hgS], setIntegral_indicator hS]
  
  apply setIntegral_congr_ae ((hM₁m.inter hft).inter hS)
  rw [ae_iff]
  refine measure_mono_null ?_ ht
  intro x hx
  simp only [mem_ofPred_eq, Classical.not_imp] at hx
  obtain ⟨⟨⟨hxM₁, hxt⟩, hxS⟩, hne⟩ := hx
  exact ⟨Or.inl ⟨fun h => hne (h hxS), hM₁M hxM₁⟩, hxt⟩

 
private theorem cutoff_tangential_gradient :
    ∀ (P : ℕ) (μ : Measure (Eucl P)) (Tan : Eucl P → Submodule ℝ (Eucl P) → Prop) (f : Eucl P → ℝ) (L : ℝ≥0) (G : Eucl P → Eucl P) (t ε : ℝ), 0 < ε → LipschitzWith L f → Measurable G → (∀ x, ‖G x‖ ≤ L) → (∀ᵐ x ∂μ, ∀ Q : Submodule ℝ (Eucl P), Tan x Q → G x ∈ Q ∧ ∀ u ∈ Q, HasDerivAt (fun s : ℝ => f (x + s • u)) (inner ℝ (G x) u) 0) → (∀ᵐ x ∂μ, f x = t - ε → G x = 0) → (∀ᵐ x ∂μ, f x = t → G x = 0) → ∃ K : ℝ≥0, LipschitzWith K (fun x => max 0 (min 1 ((t - f x) / ε))) ∧ Measurable ((f ⁻¹' Ioo (t - ε) t).indicator (fun y => (-ε⁻¹) • G y)) ∧ (∀ x, ‖(f ⁻¹' Ioo (t - ε) t).indicator (fun y => (-ε⁻¹) • G y) x‖ ≤ K) ∧ ∀ᵐ x ∂μ, ∀ Q : Submodule ℝ (Eucl P), Tan x Q → (f ⁻¹' Ioo (t - ε) t).indicator (fun y => (-ε⁻¹) • G y) x ∈ Q ∧ ∀ u ∈ Q, HasDerivAt (fun s : ℝ => max 0 (min 1 ((t - f (x + s • u)) / ε))) (inner ℝ ((f ⁻¹' Ioo (t - ε) t).indicator (fun y => (-ε⁻¹) • G y) x) u) 0 := by
  intro P μ Tan f L G t ε hε hf hG hGL hTG h1 h2
  set ψ : ℝ → ℝ := fun s => max 0 (min 1 ((t - s) / ε)) with hψdef
  set Kψ : ℝ≥0 := ⟨ε⁻¹, inv_nonneg.2 hε.le⟩ with hKψ
  
  have hψL : LipschitzWith Kψ ψ := by
    have hlin : LipschitzWith Kψ (fun s : ℝ => (t - s) / ε) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.dist_eq, Real.dist_eq, show (t - a) / ε - (t - b) / ε = ε⁻¹ * (b - a) by ring,
        abs_mul, abs_of_pos (inv_pos.2 hε), abs_sub_comm]
      rfl
    exact (hlin.const_min 1).const_max 0
  have hfm : Measurable f := hf.continuous.measurable
  set E : Set (Eucl P) := f ⁻¹' Ioo (t - ε) t with hEdef
  have hE : MeasurableSet E := hfm measurableSet_Ioo
  refine ⟨Kψ * L, hψL.comp hf, (hG.const_smul (-ε⁻¹)).indicator hE, fun x => ?_, ?_⟩
  · by_cases hx : x ∈ E
    · rw [indicator_of_mem hx, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hε)]
      simp only [hKψ]
      exact mul_le_mul_of_nonneg_left (hGL x) (inv_nonneg.2 hε.le)
    · rw [indicator_of_notMem hx, norm_zero]
      exact NNReal.coe_nonneg _
  · filter_upwards [hTG, h1, h2] with x hx hx1 hx2
    intro Q hQ
    obtain ⟨hGQ, hder⟩ := hx Q hQ
    constructor
    · by_cases hxE : x ∈ E
      · rw [indicator_of_mem hxE]; exact Q.smul_mem _ hGQ
      · rw [indicator_of_notMem hxE]; exact Q.zero_mem
    intro u hu
    have hd := hder u hu
    have hc : ContinuousAt (fun s : ℝ => f (x + s • u)) 0 := hd.continuousAt
    
    change HasDerivAt (fun s => ψ (f (x + s • u))) _ 0
    
    have edge : G x = 0 → HasDerivAt (fun s : ℝ => ψ (f (x + s • u))) 0 (0 : ℝ) := by
      intro hG0
      rw [hG0, inner_zero_left] at hd
      rw [hasDerivAt_iff_isLittleO] at hd ⊢
      simp only [sub_zero, smul_zero] at hd ⊢
      refine Asymptotics.IsBigO.trans_isLittleO ?_ hd
      refine Asymptotics.IsBigO.of_bound (Kψ : ℝ) (Eventually.of_forall fun s => ?_)
      have := hψL.dist_le_mul (f (x + s • u)) (f (x + (0 : ℝ) • u))
      simpa [Real.dist_eq, Real.norm_eq_abs] using this
    
    rcases lt_trichotomy (f x) (t - ε) with hlt | heq | hgt
    · have hxE : x ∉ E := fun h => by simp [hEdef] at h; linarith [h.1]
      rw [indicator_of_notMem hxE, inner_zero_left]
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), f (x + s • u) < t - ε := by
        have := hc.eventually_lt (continuousAt_const (y := t - ε)) (by simpa using hlt)
        simpa using this
      apply (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [hev] with s hs
      have : 1 ≤ (t - f (x + s • u)) / ε := by rw [le_div_iff₀ hε]; linarith
      simp only [hψdef, min_eq_left this, max_eq_right zero_le_one]
    · have hxE : x ∉ E := fun h => by simp [hEdef] at h; linarith [h.1]
      rw [indicator_of_notMem hxE, inner_zero_left]
      exact edge (hx1 heq)
    · rcases lt_trichotomy (f x) t with hlt' | heq' | hgt'
      · have hxE : x ∈ E := by rw [hEdef]; exact ⟨hgt, hlt'⟩
        rw [indicator_of_mem hxE, real_inner_smul_left]
        have hev1 : ∀ᶠ s in 𝓝 (0 : ℝ), t - ε < f (x + s • u) := by
          have := (continuousAt_const (y := t - ε)).eventually_lt hc (by simpa using hgt)
          simpa using this
        have hev2 : ∀ᶠ s in 𝓝 (0 : ℝ), f (x + s • u) < t := by
          have := hc.eventually_lt (continuousAt_const (y := t)) (by simpa using hlt')
          simpa using this
        have hlin : HasDerivAt (fun s : ℝ => (t - f (x + s • u)) / ε)
            (-ε⁻¹ * inner ℝ (G x) u) 0 := by
          have := (hd.const_sub t).div_const ε
          convert this using 1
          field_simp
        apply hlin.congr_of_eventuallyEq
        filter_upwards [hev1, hev2] with s hs1 hs2
        have ha : (t - f (x + s • u)) / ε ≤ 1 := by rw [div_le_iff₀ hε]; linarith
        have hb : 0 ≤ (t - f (x + s • u)) / ε := div_nonneg (by linarith) hε.le
        simp only [hψdef, min_eq_right ha, max_eq_right hb]
      · have hxE : x ∉ E := fun h => by simp [hEdef] at h; linarith [h.2]
        rw [indicator_of_notMem hxE, inner_zero_left]
        exact edge (hx2 heq')
      · have hxE : x ∉ E := fun h => by simp [hEdef] at h; linarith [h.2]
        rw [indicator_of_notMem hxE, inner_zero_left]
        have hev : ∀ᶠ s in 𝓝 (0 : ℝ), t < f (x + s • u) := by
          have := (continuousAt_const (y := t)).eventually_lt hc (by simpa using hgt')
          simpa using this
        apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        filter_upwards [hev] with s hs
        have : (t - f (x + s • u)) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
        simp only [hψdef, max_eq_left ((min_le_right _ _).trans this)]

 
private theorem tangent_dual_field :
    ∀ (P m : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) (m + 1)),
      IsRectifiableTriple U (m + 1) M θ ξ → ∀ ω : TestFormOn U m,
      ∃ Y : Eucl P → Eucl P, Integrable Y ((μHE[m + 1] : Measure (Eucl P)).restrict M) ∧
        (∀ (x : Eucl P) (φ : Eucl P →L[ℝ] ℝ), φ (Y x) = θ x * ξ x
          (ContinuousAlternatingMap.alternatizeUncurryFin
            (φ.smulRight ((ω : EuclideanForm (Eucl P) m) x)))) ∧
        ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∀ Q : Submodule ℝ (Eucl P),
          HasWeightedApproximateTangentSpaceAt (m + 1) M θ x Q → Y x ∈ Q := by
  intro P m U M θ ξ hT ω
  set f : EuclideanForm (Eucl P) m := (ω : EuclideanForm (Eucl P) m)
  
  let Λ : Eucl P → (Eucl P →L[ℝ] ℝ) →L[ℝ] ℝ := fun x =>
    θ x • (ξ x).comp ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).comp
      ((ContinuousLinearMap.smulRightL ℝ (Eucl P) (Covector (Eucl P) m)).flip (f x)))
  have hΛ : ∀ x φ, Λ x φ = θ x * ξ x
      (ContinuousAlternatingMap.alternatizeUncurryFin (φ.smulRight (f x))) := fun x φ => rfl
  
  let b := EuclideanSpace.basisFun (Fin P) ℝ
  let Y : Eucl P → Eucl P := fun x => ∑ i, Λ x (innerSL ℝ (b i)) • b i
  have hdual : ∀ φ : Eucl P →L[ℝ] ℝ, ∑ i, φ (b i) • innerSL ℝ (b i) = φ := by
    intro φ
    ext y
    conv_rhs => rw [← b.sum_repr' y]
    simp [map_sum, map_smul, mul_comm]
  have hY : ∀ x (φ : Eucl P →L[ℝ] ℝ), φ (Y x) = Λ x φ := by
    intro x φ
    conv_rhs => rw [← hdual φ]
    simp [Y, map_sum, map_smul, mul_comm]
  refine ⟨Y, ?_, fun x φ => (hY x φ).trans (hΛ x φ), ?_⟩
  · have hω : IsTestForm f ∧ tsupport f ⊆ U := ω.2
    have hfc : Continuous f := ContDiff.continuous hω.1.1
    have hθK : IntegrableOn θ (tsupport f ∩ M) (μHE[m + 1] : Measure (Eucl P)) := by
      rw [inter_comm]
      exact hT.integrableOn _ hω.1.2 hω.2
    
    have hξb : ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M),
        ∀ β : Covector (Eucl P) (m + 1), ‖ξ x β‖ ≤ ‖β‖ := by
      filter_upwards [hT.orients] with x hx β
      obtain ⟨τ, hτ, -, hξ⟩ := hx
      have h1 : ‖β τ‖ ≤ ‖β‖ := by
        simpa [hτ.1] using β.le_opNorm τ
      rcases hξ with h | h <;> simpa [h] using h1
    refine integrable_finsetSum _ fun i _ => Integrable.smul_const ?_ (b i)
    
    let β : Eucl P → Covector (Eucl P) (m + 1) := fun x =>
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).comp
        (ContinuousLinearMap.smulRightL ℝ (Eucl P) (Covector (Eucl P) m) (innerSL ℝ (b i)))) (f x)
    have hβc : Continuous β := (ContinuousLinearMap.continuous _).comp hfc
    have hβs : HasCompactSupport β := hω.1.2.comp_left (map_zero _)
    obtain ⟨C, hC⟩ := hβc.bounded_above_of_compact_support hβs
    have hΛβ : ∀ x, Λ x (innerSL ℝ (b i)) = θ x * ξ x (β x) := fun x => rfl
    
    have hsupp : Function.support (fun x => Λ x (innerSL ℝ (b i))) ⊆ tsupport f := by
      intro x hx
      by_contra hxK
      have h0 : β x = 0 := by
        dsimp only [β]
        rw [image_eq_zero_of_notMem_tsupport hxK, map_zero]
      have h1 : Λ x (innerSL ℝ (b i)) = 0 := by
        rw [hΛβ, h0, map_zero, mul_zero]
      exact hx h1
    rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
      Measure.restrict_restrict (isClosed_tsupport f).measurableSet]
    have hmono : (μHE[m + 1] : Measure (Eucl P)).restrict (tsupport f ∩ M) ≤
        (μHE[m + 1] : Measure (Eucl P)).restrict M :=
      Measure.restrict_mono inter_subset_right le_rfl
    have hg : AEStronglyMeasurable (fun x => ξ x (β x))
        ((μHE[m + 1] : Measure (Eucl P)).restrict M) :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hT.aestronglyMeasurable.prodMk hβc.aestronglyMeasurable)
    simp only [hΛβ]
    refine hθK.mul_bdd (hg.mono_measure hmono) (c := C) ?_
    filter_upwards [ae_mono hmono hξb] with x hx
    exact (hx (β x)).trans (hC x)
  · filter_upwards [hT.orients, ae_restrict_mem₀ hT.nullMeasurableSet] with x hx hxM
    obtain ⟨τ, -, hW, hξ⟩ := hx
    intro Q hQ
    rw [HasWeightedApproximateTangentSpaceAt.unique (hT.pos x hxM).ne' hQ hW,
      ← Submodule.orthogonal_orthogonal (Submodule.span ℝ (range τ)), Submodule.mem_orthogonal]
    intro u hu
    have hτu : ∀ i, inner ℝ u (τ i) = 0 := fun i =>
      Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (mem_range_self i)) hu
    rw [← innerSL_apply_apply, hY, hΛ]
    rcases hξ with h | h <;>
      simp [h, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hτu]

 
private theorem weighted_transfer : ∀ (X Y E : Type) [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X) (ν : Measure Y) (Φ : X → Y) (J : X → ℝ) (F : Y → E), AEMeasurable Φ μ → AEMeasurable J μ → (∀ x, 0 ≤ J x) → (∀ g : Y → ℝ≥0∞, Measurable g → ∫⁻ y, g y ∂ν = ∫⁻ x, g (Φ x) * ENNReal.ofReal (J x) ∂μ) → Integrable F ν → Integrable (fun x => J x • F (Φ x)) μ ∧ ∫ y, F y ∂ν = ∫ x, J x • F (Φ x) ∂μ := by
  intro X Y E _ _ _ _ _ μ ν Φ J F hΦ hJ hJ0 hcv hF
  
  
  have hf : AEMeasurable (fun x => (J x).toNNReal) μ := hJ.real_toNNReal
  have hΦρ : AEMeasurable Φ (μ.withDensity fun x => ((J x).toNNReal : ℝ≥0∞)) :=
    hΦ.mono_ac (withDensity_absolutelyContinuous _ _)
  
  have hmap : (μ.withDensity fun x => ((J x).toNNReal : ℝ≥0∞)).map Φ = ν := by
    refine Measure.ext fun S hS => ?_
    have hS' : NullMeasurableSet (Φ ⁻¹' S) μ := hΦ.nullMeasurableSet_preimage hS
    rw [Measure.map_apply_of_aemeasurable hΦρ hS, withDensity_apply₀ _ hS',
      ← lintegral_indicator₀ hS', ← lintegral_indicator_one (μ := ν) hS,
      hcv _ (measurable_one.indicator hS)]
    refine lintegral_congr fun x => ?_
    by_cases hx : Φ x ∈ S
    · rw [indicator_of_mem (show x ∈ Φ ⁻¹' S from hx), indicator_of_mem hx, Pi.one_apply, one_mul]
      rfl
    · rw [indicator_of_notMem (show x ∉ Φ ⁻¹' S from hx), indicator_of_notMem hx, zero_mul]
  
  have hFmap : Integrable F ((μ.withDensity fun x => ((J x).toNNReal : ℝ≥0∞)).map Φ) := by
    rw [hmap]
    exact hF
  have hFρ : Integrable (fun x => F (Φ x)) (μ.withDensity fun x => ((J x).toNNReal : ℝ≥0∞)) :=
    (integrable_map_measure hFmap.aestronglyMeasurable hΦρ).mp hFmap
  have hint : ∫ y, F y ∂ν = ∫ x, F (Φ x) ∂(μ.withDensity fun x => ((J x).toNNReal : ℝ≥0∞)) := by
    rw [← integral_map hΦρ hFmap.aestronglyMeasurable, hmap]
  
  have hcoe : ∀ x, ((J x).toNNReal : ℝ) • F (Φ x) = J x • F (Φ x) := fun x => by
    rw [Real.coe_toNNReal _ (hJ0 x)]
  refine ⟨((integrable_withDensity_iff_integrable_coe_smul₀ hf).mp hFρ).congr
    (ae_of_all _ hcoe), ?_⟩
  rw [hint, integral_withDensity_eq_integral_smul₀ hf]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [NNReal.smul_def, hcoe]

 
private theorem jacobian_measurable : ∀ (P n : ℕ) (Φ : Eucl n → Eucl P), Measurable (fun w : Eucl n => Real.sqrt (Matrix.of fun i j => inner ℝ (fderiv ℝ Φ w (EuclideanSpace.single i 1)) (fderiv ℝ Φ w (EuclideanSpace.single j 1))).det) := by
  intro P n Φ
  
  have hG : Continuous fun L : Eucl n →L[ℝ] Eucl P => Real.sqrt (Matrix.of fun i j =>
      inner ℝ (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1))).det := by
    fun_prop
  
  exact hG.measurable.comp (measurable_fderiv ℝ Φ)

 
private theorem gram_field :
    ∀ (P n : ℕ) (Φ : Eucl n → Eucl P) (Ω : Set (Eucl n)) (h : Eucl n → ℝ), IsOpen Ω → ContDiff ℝ 1 Φ → (∀ w ∈ Ω, Function.Injective (fderiv ℝ Φ w)) → ∃ γ : Eucl n → Eucl P, Measurable γ ∧ ∀ w ∈ Ω, γ w ∈ LinearMap.range (fderiv ℝ Φ w).toLinearMap ∧ ∀ u : Eucl n, inner ℝ (γ w) (fderiv ℝ Φ w u) = fderiv ℝ h w u := by
  intro P n Φ Ω h hΩ hΦ hinj
  classical
  set A : Eucl n → (Eucl n →L[ℝ] Eucl P) := fderiv ℝ Φ with hA
  have hAc : Continuous A := hΦ.continuous_fderiv one_ne_zero
  
  let G : Eucl n → (Eucl n →L[ℝ] Eucl n) := fun w => (ContinuousLinearMap.adjoint (A w)).comp (A w)
  have hGc : Continuous G := by
    have h1 : Continuous fun w => ContinuousLinearMap.adjoint (A w) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Eucl n) (F := Eucl P)).continuous.comp hAc
    exact h1.clm_comp hAc
  
  have hGunit : ∀ w ∈ Ω, IsUnit (G w) := by
    intro w hw
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hi : Function.Injective (G w) := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h1 : inner ℝ (G w u) u = ‖A w u‖ ^ 2 := by
        simp only [G, ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      rw [hu, inner_zero_left] at h1
      have h2 : A w u = 0 := by
        have h3 : ‖A w u‖ ^ 2 = 0 := h1.symm
        exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)
      exact (injective_iff_map_eq_zero _).mp (hinj w hw) u h2
    refine ⟨hi, ?_⟩
    exact (LinearMap.injective_iff_surjective
      (f := ((G w : Eucl n →L[ℝ] Eucl n) : Eucl n →ₗ[ℝ] Eucl n))).mp hi
  
  let B : Eucl n → (Eucl n →L[ℝ] Eucl P) := fun w => (A w).comp (Ring.inverse (G w))
  have hBc : ContinuousOn B Ω := by
    intro w hw
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt (fun w => Ring.inverse (G w)) w := by
      obtain ⟨U, hU⟩ := hGunit w hw
      have h2 := NormedRing.inverse_continuousAt U
      rw [hU] at h2
      exact h2.comp hGc.continuousAt
    exact hAc.continuousAt.clm_comp h1
  
  let a : Eucl n → Eucl n := fun w => (InnerProductSpace.toDual ℝ (Eucl n)).symm (fderiv ℝ h w)
  have ham : Measurable a :=
    (InnerProductSpace.toDual ℝ (Eucl n)).symm.continuous.measurable.comp (measurable_fderiv ℝ h)
  
  let Bt : Eucl n → (Eucl n →L[ℝ] Eucl P) := Ω.piecewise B 0
  have hBtm : Measurable Bt :=
    ContinuousOn.measurable_piecewise hBc continuousOn_const hΩ.measurableSet
  refine ⟨fun w => Bt w (a w), ?_, ?_⟩
  · exact isBoundedBilinearMap_apply.continuous.measurable2 hBtm ham
  · intro w hw
    have hBt : Bt w = B w := Set.piecewise_eq_of_mem _ _ _ hw
    simp only [hBt]
    refine ⟨LinearMap.mem_range.mpr ⟨Ring.inverse (G w) (a w), rfl⟩, ?_⟩
    intro u
    
    obtain ⟨U, hU⟩ := hGunit w hw
    have hGR : G w (Ring.inverse (G w) (a w)) = a w := by
      rw [← hU, Ring.inverse_unit]
      change ((U : Eucl n →L[ℝ] Eucl n) * ((U⁻¹ : (Eucl n →L[ℝ] Eucl n)ˣ) : Eucl n →L[ℝ] Eucl n)) (a w)
        = a w
      rw [Units.mul_inv]
      rfl
    calc inner ℝ (B w (a w)) (A w u)
        = inner ℝ ((ContinuousLinearMap.adjoint (A w)) (A w (Ring.inverse (G w) (a w)))) u := by
          rw [ContinuousLinearMap.adjoint_inner_left]; rfl
      _ = inner ℝ (G w (Ring.inverse (G w) (a w))) u := rfl
      _ = inner ℝ (a w) u := by rw [hGR]
      _ = fderiv ℝ h w u := InnerProductSpace.toDual_symm_apply

 
private theorem gram_borel_transfer :
    ∀ (n P Q : ℕ) (Φ : Eucl n → Eucl P) (D : Set (Eucl n)) (γ : Eucl n → Eucl Q), MeasurableSet D → ContinuousOn Φ D → InjOn Φ D → Measurable γ → ∃ g : Eucl P → Eucl Q, Measurable g ∧ (∀ w ∈ D, g (Φ w) = γ w) ∧ ∀ y, y ∉ Φ '' D → g y = 0 := by
  intro n P Q Φ D γ hD hc hi hγ
  
  have hE := hc.measurableEmbedding hD hi
  
  refine ⟨Function.extend (D.domRestrict Φ) (D.domRestrict γ) 0,
    hE.measurable_extend (hγ.comp measurable_subtype_coe) measurable_const, ?_, ?_⟩
  
  · intro w hw
    exact hE.injective.extend_apply (D.domRestrict γ) 0 ⟨w, hw⟩
  
  · intro y hy
    rw [Function.extend_apply']
    · rfl
    rintro ⟨⟨w, hw⟩, hwy⟩
    exact hy ⟨w, hw, hwy⟩

 
private theorem line_deriv_of_comp : ∀ (n P : ℕ) (f : Eucl P → ℝ) (L : ℝ≥0) (Φ : Eucl n → Eucl P) (w : Eucl n), LipschitzWith L f → DifferentiableAt ℝ Φ w → DifferentiableAt ℝ (f ∘ Φ) w → ∀ u : Eucl n, HasDerivAt (fun s : ℝ => f (Φ w + s • fderiv ℝ Φ w u)) (fderiv ℝ (f ∘ Φ) w u) 0 := by
  intro n P f L Φ w hf hΦ hfΦ u
  
  have hℓ : HasDerivAt (fun s : ℝ => w + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
  have hℓ0 : w = w + (0 : ℝ) • u := by simp
  
  
  have hφ : HasDerivAt (fun s : ℝ => Φ (w + s • u)) (fderiv ℝ Φ w u) 0 :=
    hΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hℓ hℓ0
  have hγ₁ : HasDerivAt (fun s : ℝ => f (Φ (w + s • u))) (fderiv ℝ (f ∘ Φ) w u) 0 :=
    hfΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hℓ hℓ0
  
  have hrem : (fun s : ℝ => Φ (w + s • u) - Φ w - s • fderiv ℝ Φ w u) =o[𝓝 0]
      fun s : ℝ => s := by
    simpa using hφ.isLittleO
  
  have hO : (fun s : ℝ => f (Φ w + s • fderiv ℝ Φ w u) - f (Φ (w + s • u))) =O[𝓝 0]
      fun s : ℝ => Φ (w + s • u) - Φ w - s • fderiv ℝ Φ w u := by
    refine Asymptotics.IsBigO.of_bound L ?_
    filter_upwards with s
    have hL := hf.dist_le_mul (Φ w + s • fderiv ℝ Φ w u) (Φ (w + s • u))
    rw [dist_eq_norm, dist_eq_norm] at hL
    rw [sub_sub, norm_sub_rev (Φ (w + s • u))]
    exact hL
  
  have hh : HasDerivAt (fun s : ℝ => f (Φ w + s • fderiv ℝ Φ w u) - f (Φ (w + s • u))) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simpa using hO.trans_isLittleO hrem
  
  have hsum := hγ₁.add hh
  rw [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp

 
private theorem chart_gradient : ∀ (P n : ℕ) (Φ : Eucl n → Eucl P) (Ω : Set (Eucl n)) (f : Eucl P → ℝ) (L : ℝ≥0), IsOpen Ω → ContDiff ℝ 1 Φ → (∃ K : ℝ≥0, LipschitzOnWith K Φ Ω) → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → LipschitzWith L f → ∃ g : Eucl P → Eucl P, Measurable g ∧ (∀ x, ‖g x‖ ≤ L) ∧ ∀ᵐ y ∂((μHE[n] : Measure (Eucl P)).restrict (Φ '' Ω)), ∀ w ∈ Ω, Φ w = y → g y ∈ LinearMap.range (fderiv ℝ Φ w).toLinearMap ∧ ∀ v ∈ LinearMap.range (fderiv ℝ Φ w).toLinearMap, HasDerivAt (fun s : ℝ => f (y + s • v)) (inner ℝ (g y) v) 0 := by
  rintro P n Φ Ω f L hΩ hΦ ⟨K, hK⟩ ⟨c, hc, hanti⟩ hf
  have hdiff : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  
  have hinj : ∀ w ∈ Ω, Function.Injective (fderiv ℝ Φ w) := by
    intro w hw
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h1 := DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.chart_fderiv_lower_bound P n Φ Ω c w hΩ hw (hdiff w) hanti u
    rw [hu, norm_zero] at h1
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg u])
  have hΦinj : InjOn Φ Ω := by
    intro w hw w' hw' hww'
    have h1 := hanti w hw w' hw'
    rw [hww', sub_self, norm_zero] at h1
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (w - w')]))
  
  obtain ⟨γ, hγm, hγ⟩ := gram_field P n Φ Ω (f ∘ Φ) hΩ hΦ hinj
  
  set D : Set (Eucl n) := Ω ∩ {w | DifferentiableAt ℝ (f ∘ Φ) w}
  have hDm : MeasurableSet D :=
    hΩ.measurableSet.inter (measurableSet_of_differentiableAt ℝ (f ∘ Φ))
  
  obtain ⟨g, hgm, hgD, hg0⟩ := gram_borel_transfer n P P Φ D γ hDm
    hdiff.continuous.continuousOn (hΦinj.mono inter_subset_left) hγm
  
  have hkey : ∀ w ∈ D, g (Φ w) ∈ LinearMap.range (fderiv ℝ Φ w).toLinearMap ∧
      ∀ v ∈ LinearMap.range (fderiv ℝ Φ w).toLinearMap,
        HasDerivAt (fun s : ℝ => f (Φ w + s • v)) (inner ℝ (g (Φ w)) v) 0 := by
    intro w hw
    rw [hgD w hw]
    refine ⟨(hγ w hw.1).1, fun v hv => ?_⟩
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hv
    have h1 := line_deriv_of_comp n P f L Φ w hf (hdiff w) hw.2 u
    rw [← (hγ w hw.1).2 u] at h1
    exact h1
  
  have hbound : ∀ x, ‖g x‖ ≤ L := by
    intro x
    by_cases hx : x ∈ Φ '' D
    · obtain ⟨w, hw, rfl⟩ := hx
      obtain ⟨hr, hd⟩ := hkey w hw
      have h1 : HasLineDerivAt ℝ f (inner ℝ (g (Φ w)) (g (Φ w))) (Φ w) (g (Φ w)) := hd _ hr
      have h2 := h1.le_of_lipschitz hf
      rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), sq] at h2
      rcases (norm_nonneg (g (Φ w))).eq_or_lt with h0 | h0
      · rw [← h0]
        exact L.coe_nonneg
      · exact le_of_mul_le_mul_right h2 h0
    · rw [hg0 x hx, norm_zero]
      exact L.coe_nonneg
  refine ⟨g, hgm, hbound, ae_restrict_of_ae ?_⟩
  
  
  let e : ℝ ≃L[ℝ] Eucl 1 :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm
  have hef : LocallyLipschitzOn univ (e ∘ f) :=
    locallyLipschitzOn_univ.mpr (e.lipschitzWith.comp hf).locallyLipschitz
  have hnull := chart_nondiff_image_null P 1 n univ (e ∘ f) Φ Ω K isOpen_univ
    hef hΩ hK
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) hnull
  rw [mem_ofPred_eq] at hy
  by_contra hy'
  refine hy fun w hw hwy => ?_
  subst hwy
  refine hkey w ⟨hw, ?_⟩
  by_contra hnd
  exact hy' ⟨w, ⟨hw, mem_univ _, fun hd =>
    hnd ((e.comp_differentiableAt_iff (f := f ∘ Φ) (x := w)).mp hd)⟩, rfl⟩

 
private theorem tangential_gradient :
    ∀ (P m : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) (m + 1))
      (f : Eucl P → ℝ) (L : ℝ≥0), IsOpen U → IsRectifiableTriple U (m + 1) M θ ξ →
      LipschitzWith L f → ∃ G : Eucl P → Eucl P, Measurable G ∧ (∀ x, ‖G x‖ ≤ L) ∧
        ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∀ Q : Submodule ℝ (Eucl P),
          HasWeightedApproximateTangentSpaceAt (m + 1) M θ x Q → G x ∈ Q ∧
            ∀ u ∈ Q, HasDerivAt (fun s : ℝ => f (x + s • u)) (inner ℝ (G x) u) 0 := by
  intro P m U M θ ξ f L hU hT hf
  classical
  
  obtain ⟨Φ, Ω, hΩ, hΦ, hΦlip, hΦanti, hcov⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.countably_rectifiable_c1_cover P (m + 1) M hT.countablyRectifiable
  
  have hSm : ∀ j, MeasurableSet (Φ j '' Ω j) := by
    intro j
    obtain ⟨c, hc, hcΦ⟩ := hΦanti j
    refine (hΩ j).measurableSet.image_of_continuousOn_injOn (hΦ j).continuous.continuousOn ?_
    intro w hw w' hw' hww'
    have h := hcΦ w hw w' hw'
    rw [hww', sub_self, norm_zero, ← mul_zero c] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_mul_le_mul_left h hc))
  
  choose g hgm hgL hg using fun j =>
    chart_gradient P (m + 1) (Φ j) (Ω j) f L (hΩ j) (hΦ j) (hΦlip j)
      (hΦanti j) hf
  
  obtain ⟨G, hGm, hG⟩ : ∃ G : Eucl P → Eucl P, Measurable G ∧ ∀ x,
      (x ∉ ⋃ j, Φ j '' Ω j ∧ G x = 0) ∨ ∃ j, x ∈ Φ j '' Ω j ∧ G x = g j x := by
    
    let t : ℕ → Set (Eucl P) := fun
      | 0 => (⋃ j, Φ j '' Ω j)ᶜ
      | j + 1 => Φ j '' Ω j
    let g' : ℕ → Eucl P → Eucl P := fun
      | 0 => 0
      | j + 1 => g j
    have ht : ∀ x, ∃ k, x ∈ t k := by
      intro x
      by_cases hx : x ∈ ⋃ j, Φ j '' Ω j
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact ⟨j + 1, hj⟩
      · exact ⟨0, hx⟩
    refine ⟨fun x => g' (Nat.find (ht x)) x, Measurable.find (fun k => ?_) (fun k => ?_) ht,
      fun x => ?_⟩
    · cases k with
      | zero => exact measurable_const
      | succ j => exact hgm j
    · cases k with
      | zero => exact (MeasurableSet.iUnion hSm).compl
      | succ j => exact hSm j
    · have hx := Nat.find_spec (ht x)
      beta_reduce
      generalize Nat.find (ht x) = k at hx ⊢
      cases k with
      | zero => exact Or.inl ⟨hx, rfl⟩
      | succ j => exact Or.inr ⟨j, hx, rfl⟩
  refine ⟨G, hGm, fun x => ?_, ?_⟩
  · rcases hG x with ⟨-, hx⟩ | ⟨j, -, hx⟩
    · rw [hx, norm_zero]
      exact L.coe_nonneg
    · rw [hx]
      exact hgL j x
  
  have hcovae : ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), x ∈ ⋃ j, Φ j '' Ω j := by
    rw [ae_restrict_iff'₀ hT.nullMeasurableSet, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hcov
    simp only [mem_ofPred_eq, not_imp] at hx
    exact hx
  
  have hgae : ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∀ j, x ∈ Φ j '' Ω j →
      ∀ w ∈ Ω j, Φ j w = x → g j x ∈ LinearMap.range (fderiv ℝ (Φ j) w).toLinearMap ∧
        ∀ v ∈ LinearMap.range (fderiv ℝ (Φ j) w).toLinearMap,
          HasDerivAt (fun s : ℝ => f (x + s • v)) (inner ℝ (g j x) v) 0 :=
    ae_all_iff.mpr fun j => ae_restrict_of_ae ((ae_restrict_iff' (hSm j)).mp (hg j))
  
  have htae : ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∀ j, x ∈ Φ j '' Ω j →
      ∀ w ∈ Ω j, Φ j w = x → HasWeightedApproximateTangentSpaceAt (m + 1) M θ x
        (LinearMap.range (fderiv ℝ (Φ j) w).toLinearMap) := by
    refine ae_all_iff.mpr fun j => (ae_restrict_iff' (hSm j)).mp ?_
    rw [Measure.restrict_restrict (hSm j), inter_comm]
    exact DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.weighted_tangent_on_c1_chart P (m + 1) U M θ (Φ j) (Ω j) hU
      hT.subset hT.nullMeasurableSet hT.pos hT.integrableOn (hΩ j) (hΦ j) (hΦanti j)
  filter_upwards [ae_restrict_mem₀ hT.nullMeasurableSet, hcovae, hgae, htae] with
    x hxM hxS hgx htx Q hQ
  rcases hG x with ⟨hx, -⟩ | ⟨j, hxj, hGx⟩
  · exact absurd hxS hx
  have hgrad := hgx j hxj
  have htan := htx j hxj
  obtain ⟨w, hw, hwx⟩ := hxj
  
  obtain rfl : LinearMap.range (fderiv ℝ (Φ j) w).toLinearMap = Q :=
    HasWeightedApproximateTangentSpaceAt.unique
      (hT.pos x hxM).ne' (htan w hw hwx) hQ
  rw [hGx]
  exact hgrad w hw hwx

 
private theorem partition_tendsto :
    ∀ (X : Type) [MeasurableSpace X] (ν : Measure X) (V : ℕ → Set X) (b : X → ℝ)
      (F : ℕ → X → ℝ) (Flim : X → ℝ), (∀ j, MeasurableSet (V j)) →
      Pairwise (Function.onFun Disjoint V) → ν (⋃ j, V j)ᶜ = 0 → Integrable b ν →
      (∀ k, Integrable (F k) ν) → (∀ k, ∀ᵐ x ∂ν, ‖F k x‖ ≤ b x) → Integrable Flim ν →
      (∀ j, Tendsto (fun k => ∫ x in V j, F k x ∂ν) atTop (𝓝 (∫ x in V j, Flim x ∂ν))) →
      Tendsto (fun k => ∫ x, F k x ∂ν) atTop (𝓝 (∫ x, Flim x ∂ν)) := by
  intro X _ ν V b F Flim hVm hVd hVc hb hF hFb hFlim hlim
  
  have hν : ν.restrict (⋃ j, V j) = ν := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hVc)
  have hsum : ∀ H : X → ℝ, Integrable H ν →
      HasSum (fun j => ∫ x in V j, H x ∂ν) (∫ x, H x ∂ν) := fun H hH => by
    simpa only [hν] using hasSum_integral_iUnion hVm hVd hH.integrableOn
  
  have hbound : ∀ k j, ‖∫ x in V j, F k x ∂ν‖ ≤ ∫ x in V j, b x ∂ν := fun k j =>
    norm_integral_le_of_norm_le hb.integrableOn (ae_restrict_of_ae (hFb k))
  
  have tannery : ∀ (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (bound : ℕ → ℝ), Summable bound →
      (∀ j, Tendsto (f · j) atTop (𝓝 (g j))) → (∀ᶠ n in atTop, ∀ j, ‖f n j‖ ≤ bound j) →
      Tendsto (fun n => ∑' j, f n j) atTop (𝓝 (∑' j, g j)) := by
    intro f g bound h_sum hab h_bound
    have h_g_le (k : ℕ) : ‖g k‖ ≤ bound k :=
      le_of_tendsto (tendsto_norm.comp (hab k)) <| h_bound.mono (fun n h => h k)
    have h_sumg : Summable (‖g ·‖) :=
      h_sum.of_norm_bounded (fun k ↦ (norm_norm (g k)).symm ▸ h_g_le k)
    have h_suma : ∀ᶠ n in atTop, Summable (‖f n ·‖) := by
      filter_upwards [h_bound] with n h
      exact h_sum.of_norm_bounded <| by simpa only [norm_norm] using h
    rw [Metric.tendsto_nhds]
    intro ε hε
    let ⟨S, hS⟩ := h_sum
    obtain ⟨T, hT⟩ : ∃ (T : Finset ℕ), dist (∑ i ∈ T, bound i) S < ε / 3 := by
      rw [HasSum, Metric.tendsto_nhds] at hS
      exact Eventually.exists <| hS _ (by positivity)
    have h1 : ∑' (k : (Tᶜ : Set ℕ)), bound k < ε / 3 := by
      calc _ ≤ ‖∑' (k : (Tᶜ : Set ℕ)), bound k‖ := Real.le_norm_self _
           _ = ‖S - ∑ i ∈ T, bound i‖ := congrArg _ ?_
           _ < ε / 3 := by rwa [dist_eq_norm, norm_sub_rev] at hT
      simpa only [h_sum.sum_add_tsum_compl, eq_sub_iff_add_eq'] using hS.tsum_eq
    have h2 : Tendsto (∑ k ∈ T, f · k) atTop (𝓝 (T.sum g)) :=
      tendsto_finsetSum _ (fun i _ ↦ hab i)
    rw [Metric.tendsto_nhds] at h2
    filter_upwards [h2 (ε / 3) (by positivity), h_suma, h_bound] with n hn h_suma h_bound
    rw [dist_eq_norm, ← h_suma.of_norm.tsum_sub h_sumg.of_norm,
      ← (h_suma.of_norm.sub h_sumg.of_norm).sum_add_tsum_compl (s := T),
      (by ring : ε = ε / 3 + (ε / 3 + ε / 3))]
    refine (norm_add_le _ _).trans_lt (add_lt_add ?_ ?_)
    · simpa only [dist_eq_norm, Finset.sum_sub_distrib] using hn
    · rw [(h_suma.subtype _).of_norm.tsum_sub (h_sumg.subtype _).of_norm]
      refine (norm_sub_le _ _).trans_lt (add_lt_add ?_ ?_)
      · refine ((norm_tsum_le_tsum_norm (h_suma.subtype _)).trans ?_).trans_lt h1
        exact (h_suma.subtype _).tsum_le_tsum (h_bound ·) (h_sum.subtype _)
      · refine ((norm_tsum_le_tsum_norm <| h_sumg.subtype _).trans ?_).trans_lt h1
        exact (h_sumg.subtype _).tsum_le_tsum (h_g_le ·) (h_sum.subtype _)
  
  have hlim' := tannery (fun k j => ∫ x in V j, F k x ∂ν) (fun j => ∫ x in V j, Flim x ∂ν)
    (fun j => ∫ x in V j, b x ∂ν) (hsum b hb).summable hlim (Eventually.of_forall hbound)
  rw [← (hsum Flim hFlim).tsum_eq]
  exact hlim'.congr fun k => (hsum (F k) (hF k)).tsum_eq

 
private theorem chart_integral_eq : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (P n : ℕ) (Φ : Eucl n → Eucl P) (Ω : Set (Eucl n)) (A : Set (Eucl P)) (F : Eucl P → E), IsOpen Ω → (∃ K : ℝ≥0, LipschitzOnWith K Φ Ω) → (∃ κ : ℝ, 0 < κ ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, κ * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → A ⊆ Φ '' Ω → NullMeasurableSet A (μHE[n] : Measure (Eucl P)) → IntegrableOn F A (μHE[n] : Measure (Eucl P)) → NullMeasurableSet (Ω ∩ Φ ⁻¹' A) (volume : Measure (Eucl n)) ∧ IntegrableOn (fun w => Real.sqrt (Matrix.of fun i j => inner ℝ (fderiv ℝ Φ w (EuclideanSpace.single i 1)) (fderiv ℝ Φ w (EuclideanSpace.single j 1))).det • F (Φ w)) (Ω ∩ Φ ⁻¹' A) (volume : Measure (Eucl n)) ∧ ∫ x in A, F x ∂(μHE[n] : Measure (Eucl P)) = ∫ w in Ω ∩ Φ ⁻¹' A, Real.sqrt (Matrix.of fun i j => inner ℝ (fderiv ℝ Φ w (EuclideanSpace.single i 1)) (fderiv ℝ Φ w (EuclideanSpace.single j 1))).det • F (Φ w) ∂(volume : Measure (Eucl n)) := by
  intro E _ _ _ P n Φ Ω A F hΩ hLip hanti hAΩ hA hF
  
  have hD : NullMeasurableSet (Ω ∩ Φ ⁻¹' A) (volume : Measure (Eucl n)) :=
    (DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.chart_change_of_variables P n Φ Ω A (fun _ => 0) hΩ hLip hanti hAΩ hA
      aemeasurable_const).1
  
  obtain ⟨K, hK⟩ := hLip
  have hΦ : AEMeasurable Φ ((volume : Measure (Eucl n)).restrict (Ω ∩ Φ ⁻¹' A)) :=
    (hK.continuousOn.aemeasurable hΩ.measurableSet).mono_set inter_subset_left
  
  
  exact ⟨hD, weighted_transfer (Eucl n) (Eucl P) E
    ((volume : Measure (Eucl n)).restrict (Ω ∩ Φ ⁻¹' A)) ((μHE[n] : Measure (Eucl P)).restrict A)
    Φ (fun w => Real.sqrt (Matrix.of fun i j => inner ℝ (fderiv ℝ Φ w (EuclideanSpace.single i 1))
      (fderiv ℝ Φ w (EuclideanSpace.single j 1))).det) F hΦ
    (jacobian_measurable P n Φ).aemeasurable
    (fun _ => Real.sqrt_nonneg _)
    (fun g hg => (DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.chart_change_of_variables P n Φ Ω A g hΩ ⟨K, hK⟩ hanti hAΩ
      hA hg.aemeasurable).2.2) hF⟩

 
private theorem coefficient_field : ∀ (P n : ℕ) (Φ : Eucl n → Eucl P) (Ω : Set (Eucl n)) (A : Set (Eucl P)) (Y : Eucl P → Eucl P), IsOpen Ω → ContDiff ℝ 1 Φ → (∃ K : ℝ≥0, LipschitzOnWith K Φ Ω) → (∃ κ : ℝ, 0 < κ ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, κ * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → A ⊆ Φ '' Ω → NullMeasurableSet A (μHE[n] : Measure (Eucl P)) → IntegrableOn Y A (μHE[n] : Measure (Eucl P)) → (∀ᵐ x ∂((μHE[n] : Measure (Eucl P)).restrict A), ∀ w ∈ Ω, Φ w = x → Y x ∈ LinearMap.range (fderiv ℝ Φ w).toLinearMap) → ∃ c : Eucl n → Eucl n, IntegrableOn c Ω (volume : Measure (Eucl n)) ∧ (∀ w, w ∉ Ω ∩ Φ ⁻¹' A → c w = 0) ∧ ∀ᵐ w ∂((volume : Measure (Eucl n)).restrict (Ω ∩ Φ ⁻¹' A)), fderiv ℝ Φ w (c w) = Real.sqrt (Matrix.of fun i j => inner ℝ (fderiv ℝ Φ w (EuclideanSpace.single i 1)) (fderiv ℝ Φ w (EuclideanSpace.single j 1))).det • Y (Φ w) := by
  intro P n Φ Ω A Y hΩ hΦ hlip hanti hAΩ hA hY htan
  obtain ⟨κ, hκ, hκanti⟩ := hanti
  
  obtain ⟨Λ, hΛcont, hΛ⟩ := continuous_left_inverse n P
  
  have hlow : ∀ w ∈ Ω, ∀ s, κ * ‖s‖ ≤ ‖fderiv ℝ Φ w s‖ := fun w hw =>
    DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.chart_fderiv_lower_bound P n Φ Ω κ w hΩ hw
      (hΦ.differentiable one_ne_zero w) hκanti
  have hinj : ∀ w ∈ Ω, Function.Injective (fderiv ℝ Φ w) := by
    intro w hw s s' h
    have h1 := hlow w hw (s - s')
    rw [map_sub, h, sub_self, norm_zero] at h1
    have h2 : ‖s - s'‖ ≤ 0 := by
      by_contra h3
      exact absurd h1 (not_le.mpr (mul_pos hκ (lt_of_not_ge h3)))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  have hΛle : ∀ w ∈ Ω, ∀ v, ‖Λ (fderiv ℝ Φ w) v‖ ≤ κ⁻¹ * ‖v‖ := fun w hw v =>
    (le_inv_mul_iff₀ hκ).2
      ((hlow w hw (Λ (fderiv ℝ Φ w) v)).trans ((hΛ _ (hinj w hw)).2 v))
  
  have hΛm : AEStronglyMeasurable (fun w => Λ (fderiv ℝ Φ w))
      ((volume : Measure (Eucl n)).restrict (Ω ∩ Φ ⁻¹' A)) :=
    ((hΛcont.comp (hΦ.continuous_fderiv one_ne_zero).continuousOn fun w hw =>
      hinj w hw).aestronglyMeasurable hΩ.measurableSet).mono_set inter_subset_left
  
  obtain ⟨hDm, hpull⟩ := ae_pullback P n A Φ Ω
    (fun x => ∀ w ∈ Ω, Φ w = x → Y x ∈ LinearMap.range (fderiv ℝ Φ w).toLinearMap)
    hΩ.measurableSet hΦ.continuous.measurable ⟨κ, hκ, hκanti⟩ hA
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left htan)
  
  have key : ∀ Z : Eucl n → Eucl P, IntegrableOn Z (Ω ∩ Φ ⁻¹' A) (volume : Measure (Eucl n)) →
      (∀ᵐ w ∂((volume : Measure (Eucl n)).restrict (Ω ∩ Φ ⁻¹' A)),
        Z w ∈ LinearMap.range (fderiv ℝ Φ w).toLinearMap) →
      ∃ c : Eucl n → Eucl n, IntegrableOn c Ω (volume : Measure (Eucl n)) ∧
        (∀ w, w ∉ Ω ∩ Φ ⁻¹' A → c w = 0) ∧
        ∀ᵐ w ∂((volume : Measure (Eucl n)).restrict (Ω ∩ Φ ⁻¹' A)),
          fderiv ℝ Φ w (c w) = Z w := by
    intro Z hZ hZr
    
    have hf : IntegrableOn (fun w => Λ (fderiv ℝ Φ w) (Z w)) (Ω ∩ Φ ⁻¹' A)
        (volume : Measure (Eucl n)) := by
      refine Integrable.mono' ((Integrable.norm hZ).const_mul κ⁻¹)
        ((ContinuousLinearMap.id ℝ (Eucl P →L[ℝ] Eucl n)).aestronglyMeasurable_comp₂ hΛm
          hZ.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem₀ hDm] with w hw
      exact hΛle w hw.1 (Z w)
    refine ⟨(Ω ∩ Φ ⁻¹' A).indicator fun w => Λ (fderiv ℝ Φ w) (Z w),
      (hf.integrable_indicator₀ hDm).integrableOn, fun w hw => indicator_of_notMem hw _, ?_⟩
    
    filter_upwards [hZr, ae_restrict_mem₀ hDm] with w hw hwD
    obtain ⟨t, ht⟩ := LinearMap.mem_range.1 hw
    have ht' : fderiv ℝ Φ w t = Z w := ht
    rw [indicator_of_mem hwD]
    change fderiv ℝ Φ w (Λ (fderiv ℝ Φ w) (Z w)) = Z w
    rw [← ht', ← ContinuousLinearMap.comp_apply (Λ (fderiv ℝ Φ w)) (fderiv ℝ Φ w),
      (hΛ _ (hinj w hwD.1)).1, ContinuousLinearMap.id_apply]
  
  obtain ⟨-, hZ, -⟩ := chart_integral_eq (Eucl P) P n Φ Ω A Y hΩ
    hlip ⟨κ, hκ, hκanti⟩ hAΩ hA hY
  refine key _ hZ ?_
  filter_upwards [hpull, ae_restrict_mem₀ hDm] with w hw hwD
  exact Submodule.smul_mem _ _ (hw w hwD.1 rfl)

 
private theorem chart_hasFDerivAt : ∀ (P n : ℕ) (Φ : Eucl n → Eucl P) (Ω : Set (Eucl n)) (A : Set (Eucl P)) (h : Eucl P → ℝ) (L : ℝ≥0) (G : Eucl P → Eucl P), IsOpen Ω → ContDiff ℝ 1 Φ → (∃ K : ℝ≥0, LipschitzOnWith K Φ Ω) → (∃ κ : ℝ, 0 < κ ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, κ * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → NullMeasurableSet A (μHE[n] : Measure (Eucl P)) → LipschitzWith L h → (∀ᵐ x ∂((μHE[n] : Measure (Eucl P)).restrict A), ∀ w ∈ Ω, Φ w = x → ∀ u ∈ LinearMap.range (fderiv ℝ Φ w).toLinearMap, HasDerivAt (fun s : ℝ => h (x + s • u)) (inner ℝ (G x) u) 0) → ∀ᵐ w ∂((volume : Measure (Eucl n)).restrict (Ω ∩ Φ ⁻¹' A)), HasFDerivAt (h ∘ Φ) ((innerSL ℝ (G (Φ w))).comp (fderiv ℝ Φ w)) w := by
  intro P n Φ Ω A h L G hΩ hΦ ⟨K, hK⟩ hanti hA hh hG
  
  obtain ⟨hD, hpull⟩ := ae_pullback P n A Φ Ω
    (fun x => ∀ w ∈ Ω, Φ w = x → ∀ u ∈ LinearMap.range (fderiv ℝ Φ w).toLinearMap,
      HasDerivAt (fun s : ℝ => h (x + s • u)) (inner ℝ (G x) u) 0)
    hΩ.measurableSet hΦ.continuous.measurable hanti hA
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left hG)
  
  have hrad : ∀ᵐ w ∂(volume : Measure (Eucl n)), w ∈ Ω → DifferentiableWithinAt ℝ (h ∘ Φ) Ω w :=
    (hh.comp_lipschitzOnWith hK).ae_differentiableWithinAt_of_mem
  filter_upwards [hpull, ae_restrict_of_ae hrad, ae_restrict_mem₀ hD] with w hpw hdw hwD
  have hdiff : DifferentiableAt ℝ (h ∘ Φ) w := (hdw hwD.1).differentiableAt (hΩ.mem_nhds hwD.1)
  
  have key : fderiv ℝ (h ∘ Φ) w = (innerSL ℝ (G (Φ w))).comp (fderiv ℝ Φ w) := by
    refine ContinuousLinearMap.ext fun s => ?_
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hline : HasDerivAt (fun t : ℝ => w + t • s) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add w
    have hΦline : HasDerivAt (fun t : ℝ => Φ (w + t • s)) (fderiv ℝ Φ w s) 0 :=
      ((hΦ.differentiable one_ne_zero) w).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
        (by simp)
    have hφ₁ : HasDerivAt (fun t : ℝ => h (Φ (w + t • s))) (fderiv ℝ (h ∘ Φ) w s) 0 :=
      hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    
    have h₁ : HasDerivAt (fun t : ℝ => h (Φ w + t • fderiv ℝ Φ w s))
        (inner ℝ (G (Φ w)) (fderiv ℝ Φ w s)) 0 :=
      hpw w hwD.1 rfl _ ⟨s, rfl⟩
    
    have h₂ : HasDerivAt (fun t : ℝ => h (Φ w + t • fderiv ℝ Φ w s)) (fderiv ℝ (h ∘ Φ) w s) 0 := by
      rw [hasDerivAt_iff_isLittleO] at hΦline hφ₁ ⊢
      have hO : (fun t : ℝ => h (Φ w + t • fderiv ℝ Φ w s) - h (Φ (w + t • s))) =O[𝓝 0]
          (fun t : ℝ => Φ (w + t • s) - Φ (w + (0 : ℝ) • s) - (t - 0) • fderiv ℝ Φ w s) := by
        refine Asymptotics.IsBigO.of_bound (L : ℝ) (Eventually.of_forall fun t => ?_)
        refine (hh.norm_sub_le _ _).trans_eq ?_
        rw [← norm_neg (Φ w + t • fderiv ℝ Φ w s - Φ (w + t • s))]
        congr 2
        simp only [zero_smul, add_zero, sub_zero]
        abel
      refine (hφ₁.add (hO.trans_isLittleO hΦline)).congr_left fun t => ?_
      simp only [zero_smul, add_zero, sub_zero]
      abel
    exact h₂.unique h₁
  rw [← key]
  exact hdiff.hasFDerivAt

 
private theorem chart_representation : ∀ (P n : ℕ) (Φ : Eucl n → Eucl P) (Ω : Set (Eucl n)) (A : Set (Eucl P)) (h : Eucl P → ℝ) (L : ℝ≥0) (G Y : Eucl P → Eucl P), IsOpen Ω → ContDiff ℝ 1 Φ → (∃ K : ℝ≥0, LipschitzOnWith K Φ Ω) → (∃ κ : ℝ, 0 < κ ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, κ * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → A ⊆ Φ '' Ω → NullMeasurableSet A (μHE[n] : Measure (Eucl P)) → LipschitzWith L h → Measurable G → (∀ x, ‖G x‖ ≤ L) → IntegrableOn Y A (μHE[n] : Measure (Eucl P)) → (∀ᵐ x ∂((μHE[n] : Measure (Eucl P)).restrict A), ∀ w ∈ Ω, Φ w = x → Y x ∈ LinearMap.range (fderiv ℝ Φ w).toLinearMap ∧ ∀ u ∈ LinearMap.range (fderiv ℝ Φ w).toLinearMap, HasDerivAt (fun s : ℝ => h (x + s • u)) (inner ℝ (G x) u) 0) → ∃ c : Eucl n → Eucl n, IntegrableOn c Ω (volume : Measure (Eucl n)) ∧ (∀ (f : Eucl P → ℝ) (K : ℝ≥0), Differentiable ℝ f → LipschitzWith K f → ∫ x in A, fderiv ℝ f x (Y x) ∂(μHE[n] : Measure (Eucl P)) = ∫ w in Ω, fderiv ℝ (f ∘ Φ) w (c w)) ∧ ∫ x in A, inner ℝ (G x) (Y x) ∂(μHE[n] : Measure (Eucl P)) = ∫ w in Ω, fderiv ℝ (h ∘ Φ) w (c w) := by
  intro P n Φ Ω A h L G Y hΩ hΦ hLip hanti hAΦ hA hh hGm hGL hY hae
  
  obtain ⟨c, hc, hc0, hcD⟩ := coefficient_field P n Φ Ω A Y hΩ hΦ
    hLip hanti hAΦ hA hY (hae.mono fun x hx w hw hwx => (hx w hw hwx).1)
  
  have hhD := chart_hasFDerivAt P n Φ Ω A h L G hΩ hΦ hLip hanti hA
    hh (hae.mono fun x hx w hw hwx => (hx w hw hwx).2)
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  have hY' : Integrable Y ((μHE[n] : Measure (Eucl P)).restrict A) := hY
  
  have hred : ∀ g : Eucl n → (Eucl n →L[ℝ] ℝ),
      ∫ w in Ω, g w (c w) = ∫ w in Ω ∩ Φ ⁻¹' A, g w (c w) := fun g =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet inter_subset_left
      fun w hw => by rw [hc0 w hw.2, map_zero]
  refine ⟨c, hc, fun f K hf hfK => ?_, ?_⟩
  · have hF : IntegrableOn (fun x => fderiv ℝ f x (Y x)) A (μHE[n] : Measure (Eucl P)) := by
      refine Integrable.mono' (hY'.norm.const_mul (K : ℝ))
        ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
          (measurable_fderiv ℝ f).aestronglyMeasurable hY'.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      calc ‖fderiv ℝ f x (Y x)‖ ≤ ‖fderiv ℝ f x‖ * ‖Y x‖ := (fderiv ℝ f x).le_opNorm (Y x)
        _ ≤ K * ‖Y x‖ :=
          mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hfK) (norm_nonneg _)
    rw [(chart_integral_eq ℝ P n Φ Ω A _ hΩ hLip hanti hAΦ hA
      hF).2.2, hred (fderiv ℝ (f ∘ Φ))]
    refine integral_congr_ae ?_
    filter_upwards [hcD] with w hw
    rw [fderiv_comp w (hf (Φ w)) (hΦd w), ContinuousLinearMap.comp_apply, hw, map_smul]
  · have hF : IntegrableOn (fun x => inner ℝ (G x) (Y x)) A (μHE[n] : Measure (Eucl P)) := by
      refine Integrable.mono' (hY'.norm.const_mul (L : ℝ))
        (continuous_inner.comp_aestronglyMeasurable₂ hGm.aestronglyMeasurable
          hY'.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      calc ‖inner ℝ (G x) (Y x)‖ ≤ ‖G x‖ * ‖Y x‖ := norm_inner_le_norm _ _
        _ ≤ L * ‖Y x‖ := mul_le_mul_of_nonneg_right (hGL x) (norm_nonneg _)
    rw [(chart_integral_eq ℝ P n Φ Ω A _ hΩ hLip hanti hAΦ hA
      hF).2.2, hred (fderiv ℝ (h ∘ Φ))]
    refine integral_congr_ae ?_
    filter_upwards [hcD, hhD] with w hw hw'
    rw [hw'.fderiv, ContinuousLinearMap.comp_apply, hw, innerSL_apply_apply,
      real_inner_smul_right, smul_eq_mul]

 
private theorem pairing_bound :
    ∀ (n : ℕ) (Ω : Set (Eucl n)) (C : ℝ≥0) (f : Eucl n → ℝ), IsOpen Ω → LipschitzOnWith C f Ω →
      ∀ b b' : Eucl n → Eucl n, IntegrableOn b Ω (volume : Measure (Eucl n)) →
        IntegrableOn b' Ω (volume : Measure (Eucl n)) →
        |(∫ w in Ω, fderiv ℝ f w (b w)) - ∫ w in Ω, fderiv ℝ f w (b' w)| ≤
          C * ∫ w in Ω, ‖b w - b' w‖ := by
  intro n Ω C f hΩ hf b b' hb hb'
  
  have hD : ∀ w ∈ Ω, ‖fderiv ℝ f w‖ ≤ C := fun w hw =>
    norm_fderiv_le_of_lipschitzOn ℝ (hΩ.mem_nhds hw) hf
  
  have hle : ∀ v : Eucl n → Eucl n,
      ∀ᵐ w ∂(volume : Measure (Eucl n)).restrict Ω, ‖fderiv ℝ f w (v w)‖ ≤ C * ‖v w‖ := by
    intro v
    refine (ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun w hw => ?_)
    exact (fderiv ℝ f w).le_of_opNorm_le (hD w hw) (v w)
  
  
  have hint : ∀ v : Eucl n → Eucl n, IntegrableOn v Ω volume →
      IntegrableOn (fun w => fderiv ℝ f w (v w)) Ω volume := fun v hv =>
    (hv.norm.const_mul C).mono' ((ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂
      hv.aestronglyMeasurable (measurable_fderiv ℝ f).aestronglyMeasurable) (hle v)
  
  rw [← integral_sub (hint b hb) (hint b' hb')]
  simp_rw [← map_sub]
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((hb.sub hb').norm.const_mul C) (hle (b - b'))

 
private theorem lipschitz_ibp :
    ∀ (n : ℕ) (Ω : Set (Eucl n)) (b : Eucl n → Eucl n), IsOpen Ω → ContDiff ℝ 1 b →
      HasCompactSupport b → tsupport b ⊆ Ω → ∃ g : Eucl n → ℝ,
        Integrable g (volume : Measure (Eucl n)) ∧
        ∀ (L : ℝ≥0) (f : Eucl n → ℝ), LipschitzOnWith L f Ω →
          IntegrableOn (fun w => f w * g w) Ω (volume : Measure (Eucl n)) ∧
          ∫ w in Ω, fderiv ℝ f w (b w) = -∫ w in Ω, f w * g w := by
  intro n Ω b hΩ hb hbc hbΩ
  classical
  
  
  let e : Fin n → Eucl n := fun i => EuclideanSpace.single i 1
  let bi : Fin n → Eucl n → ℝ := fun i x => EuclideanSpace.proj i (b x)
  have hbi_cd : ∀ i, ContDiff ℝ 1 (bi i) := fun i =>
    (EuclideanSpace.proj i : StrongDual ℝ (Eucl n)).contDiff.comp hb
  have hbi_cs : ∀ i, HasCompactSupport (bi i) := fun i =>
    hbc.comp_left (g := fun y => EuclideanSpace.proj i y) (map_zero _)
  have hbi_ts : ∀ i, tsupport (bi i) ⊆ tsupport b := fun i =>
    tsupport_comp_subset (g := fun y => EuclideanSpace.proj i y) (map_zero _) b
  have hbi_lip : ∀ i, ∃ D, LipschitzWith D (bi i) := fun i =>
    ContDiff.lipschitzWith_of_hasCompactSupport (hbi_cs i) (hbi_cd i) one_ne_zero
  have hbi_diff : ∀ i, Differentiable ℝ (bi i) := fun i => (hbi_cd i).differentiable one_ne_zero
  have hbi_cfd : ∀ i, Continuous (fderiv ℝ (bi i)) := fun i =>
    (hbi_cd i).continuous_fderiv one_ne_zero
  have hDbi_zero : ∀ i w, w ∉ tsupport b → fderiv ℝ (bi i) w = 0 := fun i w hw =>
    image_eq_zero_of_notMem_tsupport fun h => hw (hbi_ts i (tsupport_fderiv_subset ℝ h))
  
  
  let g : Eucl n → ℝ := fun w => ∑ i, fderiv ℝ (bi i) w (e i)
  have hg_cont : Continuous g :=
    continuous_finsetSum _ fun i _ => (hbi_cfd i).clm_apply continuous_const
  have hg_zero : ∀ w, w ∉ tsupport b → g w = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => by simp [hDbi_zero i w hw]
  have hg_cs : HasCompactSupport g := HasCompactSupport.intro hbc hg_zero
  refine ⟨g, hg_cont.integrable_of_hasCompactSupport hg_cs, fun L f hf => ?_⟩
  
  obtain ⟨F, hF, hfF⟩ := hf.extend_real
  have hDf : ∀ w ∈ Ω, fderiv ℝ f w = fderiv ℝ F w := fun w hw =>
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) hfF)
  
  have hFg_int : Integrable (fun w => F w * g w) volume :=
    (hF.continuous.mul hg_cont).integrable_of_hasCompactSupport (hg_cs.mul_left (f := F))
  refine ⟨hFg_int.integrableOn.congr_fun (fun w hw => by simp [hfF hw]) hΩ.measurableSet, ?_⟩
  
  have h1 : ∫ w in Ω, fderiv ℝ f w (b w) = ∫ w, fderiv ℝ F w (b w) := by
    rw [setIntegral_congr_fun hΩ.measurableSet (g := fun w => fderiv ℝ F w (b w))
      (fun w hw => by simp only [hDf w hw])]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
    simp [image_eq_zero_of_notMem_tsupport fun h => hw (hbΩ h)]
  have h2 : ∫ w in Ω, f w * g w = ∫ w, F w * g w := by
    rw [setIntegral_congr_fun hΩ.measurableSet (g := fun w => F w * g w)
      (fun w hw => by simp only [hfF hw])]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
    simp [hg_zero w fun h => hw (hbΩ h)]
  rw [h1, h2]
  
  
  have hexp : ∀ w, fderiv ℝ F w (b w) = ∑ i, fderiv ℝ F w (e i) * bi i w := by
    intro w
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (b w)]
    simp [map_sum, map_smul, EuclideanSpace.basisFun_apply, mul_comm, e, bi]
  have hterm_int : ∀ i, Integrable (fun w => fderiv ℝ F w (e i) * bi i w) volume := by
    intro i
    refine Integrable.bdd_mul (c := L * ‖e i‖)
      ((hbi_cd i).continuous.integrable_of_hasCompactSupport (hbi_cs i))
      (measurable_fderiv_apply_const ℝ F (e i)).aestronglyMeasurable ?_
    filter_upwards with w
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hF) (norm_nonneg _))
  
  have hibp : ∀ i, ∫ w, fderiv ℝ F w (e i) * bi i w
      = -∫ w, fderiv ℝ (bi i) w (e i) * F w := by
    intro i
    obtain ⟨D, hD⟩ := hbi_lip i
    have hae : (fun w => fderiv ℝ F w (e i) * bi i w)
        =ᵐ[volume] (fun w => lineDeriv ℝ F w (e i) * bi i w) := by
      filter_upwards [hF.ae_differentiableAt (μ := volume)] with w hw
      rw [hw.lineDeriv_eq_fderiv]
    rw [integral_congr_ae hae, hF.integral_lineDeriv_mul_eq hD (hbi_cs i) (e i), ← integral_neg]
    congr 1
    ext w
    rw [((hbi_diff i) w).lineDeriv_eq_fderiv]
    simp
  
  have hterm2_int : ∀ i, Integrable (fun w => fderiv ℝ (bi i) w (e i) * F w) volume := by
    intro i
    refine (((hbi_cfd i).clm_apply continuous_const).mul
      hF.continuous).integrable_of_hasCompactSupport (HasCompactSupport.intro hbc fun w hw => ?_)
    simp [hDbi_zero i w hw]
  calc ∫ w, fderiv ℝ F w (b w) = ∫ w, ∑ i, fderiv ℝ F w (e i) * bi i w := by
        simp_rw [hexp]
    _ = ∑ i, ∫ w, fderiv ℝ F w (e i) * bi i w :=
        integral_finsetSum _ fun i _ => hterm_int i
    _ = ∑ i, -∫ w, fderiv ℝ (bi i) w (e i) * F w :=
        Finset.sum_congr rfl fun i _ => hibp i
    _ = -∫ w, ∑ i, fderiv ℝ (bi i) w (e i) * F w := by
        rw [integral_finsetSum _ fun i _ => hterm2_int i, Finset.sum_neg_distrib]
    _ = -∫ w, F w * g w := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp [g, Finset.mul_sum, mul_comm]

 
private theorem smooth_tendsto : ∀ (n : ℕ) (Ω : Set (Eucl n)) (C : ℝ≥0) (u : Eucl n → ℝ) (ug : ℕ → Eucl n → ℝ), IsOpen Ω → LipschitzOnWith C u Ω → (∀ k, LipschitzOnWith C (ug k) Ω) → TendstoUniformlyOn ug u atTop Ω → ∀ b : Eucl n → Eucl n, ContDiff ℝ 1 b → HasCompactSupport b → tsupport b ⊆ Ω → Tendsto (fun k => ∫ w in Ω, fderiv ℝ (ug k) w (b w)) atTop (𝓝 (∫ w in Ω, fderiv ℝ u w (b w))) := by
  intro n Ω C u ug hΩ hu hug hconv b hb hbc hbΩ
  
  
  obtain ⟨g, hg, hgf⟩ := lipschitz_ibp n Ω b hΩ hb hbc hbΩ
  obtain ⟨hu_int, hu_eq⟩ := hgf C u hu
  
  have hdiff : ∀ k, (∫ w in Ω, fderiv ℝ (ug k) w (b w)) - ∫ w in Ω, fderiv ℝ u w (b w) =
      ∫ w in Ω, (u w - ug k w) * g w := fun k => by
    obtain ⟨hk_int, hk_eq⟩ := hgf C (ug k) (hug k)
    simp only [sub_mul]
    rw [hk_eq, hu_eq, integral_sub hu_int hk_int]
    ring
  
  
  obtain ⟨A, hA⟩ : ∃ A, ∫ w in Ω, |g w| = A := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [← hA]
    exact integral_nonneg fun w => abs_nonneg (g w)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hA1 : 0 < 2 * (A + 1) := by linarith
  have hη : 0 < ε / (2 * (A + 1)) := div_pos hε hA1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hconv _ hη)
  refine ⟨N, fun k hk => ?_⟩
  
  have hbound : ∀ w ∈ Ω, ‖(u w - ug k w) * g w‖ ≤ ε / (2 * (A + 1)) * |g w| := fun w hw => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_right (hN k hk w hw).le (abs_nonneg (g w))
  have hest : ‖∫ w in Ω, (u w - ug k w) * g w‖ ≤ ∫ w in Ω, ε / (2 * (A + 1)) * |g w| :=
    norm_integral_le_of_norm_le (hg.integrableOn.abs.const_mul _)
      (ae_restrict_of_forall_mem hΩ.measurableSet hbound)
  rw [integral_const_mul, hA] at hest
  
  rw [Real.dist_eq, hdiff k, ← Real.norm_eq_abs]
  calc ‖∫ w in Ω, (u w - ug k w) * g w‖ ≤ ε / (2 * (A + 1)) * A := hest
    _ < ε / (2 * (A + 1)) * (2 * (A + 1)) := mul_lt_mul_of_pos_left (by linarith) hη
    _ = ε := div_mul_cancel₀ ε hA1.ne'

 
private theorem gradient_weak_star :
    ∀ (n : ℕ) (Ω : Set (Eucl n)) (C : ℝ≥0) (u : Eucl n → ℝ) (ug : ℕ → Eucl n → ℝ), IsOpen Ω →
      LipschitzOnWith C u Ω → (∀ k, LipschitzOnWith C (ug k) Ω) →
      TendstoUniformlyOn ug u atTop Ω → ∀ c : Eucl n → Eucl n,
      IntegrableOn c Ω (volume : Measure (Eucl n)) →
      Tendsto (fun k => ∫ w in Ω, fderiv ℝ (ug k) w (c w)) atTop
        (𝓝 (∫ w in Ω, fderiv ℝ u w (c w))) := by
  intro n Ω C u ug hΩ hu hug hconv c hc
  rw [Metric.tendsto_atTop]
  intro ε hε
  
  
  obtain ⟨b, hb, hbc, hbΩ, hcb⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_contDiff_compactSupport_integral_sub_lt n Ω c hΩ hc
    (ε / (3 * (C + 1))) (by positivity)
  have hCcb : (C : ℝ) * ∫ w in Ω, ‖c w - b w‖ < ε / 3 := by
    calc (C : ℝ) * ∫ w in Ω, ‖c w - b w‖ ≤ C * (ε / (3 * (C + 1))) :=
          mul_le_mul_of_nonneg_left hcb.le C.coe_nonneg
      _ < ε / 3 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hbi : IntegrableOn b Ω (volume : Measure (Eucl n)) :=
    (hb.continuous.integrable_of_hasCompactSupport hbc).integrableOn
  
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.1
    (smooth_tendsto n Ω C u ug hΩ hu hug hconv b
      (hb.of_le (by exact_mod_cast le_top)) hbc hbΩ) (ε / 3) (by positivity)
  refine ⟨k₀, fun k hk => ?_⟩
  
  
  have h₁ := pairing_bound n Ω C (ug k) hΩ (hug k) c b hc hbi
  have h₂ := pairing_bound n Ω C u hΩ hu c b hc hbi
  have h₃ := hk₀ k hk
  rw [Real.dist_eq] at h₃ ⊢
  have h₄ := abs_sub_le (∫ w in Ω, fderiv ℝ (ug k) w (c w)) (∫ w in Ω, fderiv ℝ (ug k) w (b w))
    (∫ w in Ω, fderiv ℝ u w (c w))
  have h₅ := abs_sub_le (∫ w in Ω, fderiv ℝ (ug k) w (b w)) (∫ w in Ω, fderiv ℝ u w (b w))
    (∫ w in Ω, fderiv ℝ u w (c w))
  rw [abs_sub_comm (∫ w in Ω, fderiv ℝ u w (b w))] at h₅
  linarith

 
private theorem tangential_weak_limit : ∀ (P n : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) n), IsOpen U → IsRectifiableTriple U n M θ ξ → ∀ (h : Eucl P → ℝ) (L : ℝ≥0) (G : Eucl P → Eucl P), LipschitzWith L h → Measurable G → (∀ x, ‖G x‖ ≤ L) → (∀ᵐ x ∂((μHE[n] : Measure (Eucl P)).restrict M), ∀ Q : Submodule ℝ (Eucl P), HasWeightedApproximateTangentSpaceAt n M θ x Q → G x ∈ Q ∧ ∀ u ∈ Q, HasDerivAt (fun s : ℝ => h (x + s • u)) (inner ℝ (G x) u) 0) → ∀ Y : Eucl P → Eucl P, Integrable Y ((μHE[n] : Measure (Eucl P)).restrict M) → (∀ᵐ x ∂((μHE[n] : Measure (Eucl P)).restrict M), ∀ Q : Submodule ℝ (Eucl P), HasWeightedApproximateTangentSpaceAt n M θ x Q → Y x ∈ Q) → ∀ g : ℕ → Eucl P → ℝ, (∀ k, Differentiable ℝ (g k)) → (∀ k, LipschitzWith L (g k)) → TendstoUniformly g h atTop → Tendsto (fun k => ∫ x in M, fderiv ℝ (g k) x (Y x) ∂(μHE[n] : Measure (Eucl P))) atTop (𝓝 (∫ x in M, inner ℝ (G x) (Y x) ∂(μHE[n] : Measure (Eucl P)))) := by
  intro P n U M θ ξ hU hT h L G hh hG hGL hTG Y hY hYtan g hgd hgL hgu
  
  
  obtain ⟨Φ, Ω, hΩ, hΦ, hLip, hanti, hcover⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.countably_rectifiable_c1_cover P n M hT.countablyRectifiable
  
  have himg : ∀ j, MeasurableSet (Φ j '' Ω j) := by
    intro j
    obtain ⟨κ, hκ, hκΦ⟩ := hanti j
    refine (hΩ j).measurableSet.image_of_continuousOn_injOn (hΦ j).continuous.continuousOn
      fun w hw w' hw' hww' => ?_
    have h₁ := hκΦ w hw w' hw'
    rw [hww', sub_self, norm_zero] at h₁
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h₁ hκ))
  
  set V : ℕ → Set (Eucl P) := disjointed fun j => Φ j '' Ω j with hV
  have hVm : ∀ j, MeasurableSet (V j) := MeasurableSet.disjointed himg
  have hnull : ((μHE[n] : Measure (Eucl P)).restrict M) (⋃ j, V j)ᶜ = 0 := by
    rw [Measure.restrict_apply (MeasurableSet.iUnion hVm).compl, hV, iUnion_disjointed,
      inter_comm, ← sdiff_eq]
    exact hcover
  
  have hb : Integrable (fun x => (L : ℝ) * ‖Y x‖) ((μHE[n] : Measure (Eucl P)).restrict M) :=
    hY.norm.const_mul _
  have hFb : ∀ k x, ‖fderiv ℝ (g k) x (Y x)‖ ≤ (L : ℝ) * ‖Y x‖ := fun k x =>
    ((fderiv ℝ (g k) x).le_opNorm (Y x)).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (hgL k)) (norm_nonneg _))
  have hF : ∀ k, Integrable (fun x => fderiv ℝ (g k) x (Y x))
      ((μHE[n] : Measure (Eucl P)).restrict M) := fun k =>
    hb.mono' ((ContinuousLinearMap.id ℝ (Eucl P →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
      (measurable_fderiv ℝ (g k)).aestronglyMeasurable hY.aestronglyMeasurable)
      (ae_of_all _ (hFb k))
  have hFlim : Integrable (fun x => inner ℝ (G x) (Y x))
      ((μHE[n] : Measure (Eucl P)).restrict M) :=
    hb.mono' (continuous_inner.comp_aestronglyMeasurable₂ (g := fun a b => inner ℝ a b)
      hG.aestronglyMeasurable hY.aestronglyMeasurable) (ae_of_all _ fun x =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hGL x) (norm_nonneg _)))
  
  refine partition_tendsto (Eucl P)
    ((μHE[n] : Measure (Eucl P)).restrict M) V (fun x => (L : ℝ) * ‖Y x‖)
    (fun k x => fderiv ℝ (g k) x (Y x)) (fun x => inner ℝ (G x) (Y x)) hVm
    (disjoint_disjointed _) hnull hb hF (fun k => ae_of_all _ (hFb k)) hFlim fun j => ?_
  
  rw [Measure.restrict_restrict (hVm j)]
  have hAΦ : V j ∩ M ⊆ Φ j '' Ω j := inter_subset_left.trans (disjointed_subset _ j)
  
  
  have hwtA := ae_restrict_of_ae_restrict_of_subset (subset_inter inter_subset_right hAΦ)
    (DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.weighted_tangent_on_c1_chart P n U M θ (Φ j) (Ω j) hU hT.subset
      hT.nullMeasurableSet hT.pos hT.integrableOn (hΩ j) (hΦ j) (hanti j))
  
  obtain ⟨c, hc, hcf, hch⟩ := chart_representation P n (Φ j) (Ω j)
    (V j ∩ M) h L G Y (hΩ j) (hΦ j) (hLip j) (hanti j) hAΦ
    ((hVm j).nullMeasurableSet.inter hT.nullMeasurableSet) hh hG hGL
    ((show IntegrableOn Y M (μHE[n] : Measure (Eucl P)) from hY).mono_set inter_subset_right) (by
      filter_upwards [hwtA, ae_restrict_of_ae_restrict_of_subset inter_subset_right hTG,
        ae_restrict_of_ae_restrict_of_subset inter_subset_right hYtan] with x h₁ h₂ h₃ w hw hwx
      exact ⟨h₃ _ (h₁ w hw hwx), (h₂ _ (h₁ w hw hwx)).2⟩)
  
  
  obtain ⟨K, hK⟩ := hLip j
  rw [hch]
  exact (gradient_weak_star n (Ω j) (L * K) (h ∘ Φ j)
    (fun k => g k ∘ Φ j) (hΩ j) (hh.comp_lipschitzOnWith hK)
    (fun k => (hgL k).comp_lipschitzOnWith hK) (hgu.comp (Φ j)).tendstoUniformlyOn c hc).congr
    fun k => (hcf (g k) L (hgd k) (hgL k)).symm

 
private theorem lipschitz_leibniz :
    ∀ (P m : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) (m + 1)) (T : CurrentOn U (m + 1)), IsOpen U → IsRectifiableTriple U (m + 1) M θ ξ → (∀ η : TestFormOn U (m + 1), T η = rectifiableCurrentIntegral (m + 1) M θ ξ η) → ∀ (μ : Measure (Eucl P)) (v : Eucl P → NVector (Eucl P) (m + 1)) (μ' : Measure (Eucl P)) (v' : Eucl P → NVector (Eucl P) m), IsMeasureRepresentation T μ v → IsMeasureRepresentation T.boundary μ' v' → ∀ (h : Eucl P → ℝ) (Lh : ℝ≥0) (Gh : Eucl P → Eucl P), LipschitzWith Lh h → Measurable Gh → (∀ x, ‖Gh x‖ ≤ Lh) → (∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∀ Q : Submodule ℝ (Eucl P), HasWeightedApproximateTangentSpaceAt (m + 1) M θ x Q → Gh x ∈ Q ∧ ∀ u ∈ Q, HasDerivAt (fun s : ℝ => h (x + s • u)) (inner ℝ (Gh x) u) 0) → ∀ ω : TestFormOn U m, (∫ x, h x * v' x ((ω : EuclideanForm (Eucl P) m) x) ∂μ') - (∫ x, h x * v x (extDeriv (ω : EuclideanForm (Eucl P) m) x) ∂μ) = ∫ x in M, θ x * ξ x (ContinuousAlternatingMap.alternatizeUncurryFin ((innerSL ℝ (Gh x)).smulRight ((ω : EuclideanForm (Eucl P) m) x))) ∂(μHE[m + 1] : Measure (Eucl P)) := by
  intro P m U M θ ξ T hU hMθξ hT μ v μ' v' hrep hrep' h Lh Gh hh hGm hGb hTG ω
  obtain ⟨⟨hωs, hωc⟩, -⟩ := ω.2
  
  obtain ⟨g, hg, hgL, hgh⟩ := mollify P h Lh hh
  obtain ⟨Y, hY, hYφ, hYT⟩ := tangent_dual_field P m U M θ ξ hMθξ ω
  
  have hk : ∀ k, ∫ x in M, fderiv ℝ (g k) x (Y x) ∂(μHE[m + 1] : Measure (Eucl P)) =
      (∫ x, g k x * v' x ((ω : EuclideanForm (Eucl P) m) x) ∂μ') -
        ∫ x, g k x * v x (extDeriv (ω : EuclideanForm (Eucl P) m) x) ∂μ := by
    intro k
    rw [← smooth_leibniz P m U M θ ξ T hT μ v μ' v' hrep hrep' ω (g k)
      (hg k)]
    exact integral_congr_ae (Eventually.of_forall fun x => hYφ x _)
  
  
  have hrhs := (multiplier_tendsto P μ'
      (fun x => v' x ((ω : EuclideanForm (Eucl P) m) x))
      (tsupport (ω : EuclideanForm (Eucl P) m)) h g (hrep' ω).1 hωc
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) hh.continuous
      (fun k => (hg k).continuous) hgh).sub
    (multiplier_tendsto P μ
      (fun x => v x (extDeriv (ω : EuclideanForm (Eucl P) m) x))
      (tsupport (extDeriv (ω : EuclideanForm (Eucl P) m))) h g
      (hrep (extDerivTestOn U m ω)).1 (extDeriv_isTestForm ⟨hωs, hωc⟩).2
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) hh.continuous
      (fun k => (hg k).continuous) hgh)
  
  have hlhs := tangential_weak_limit P (m + 1) U M θ ξ hU hMθξ h Lh Gh
    hh hGm hGb hTG Y hY hYT g (fun k => (hg k).differentiable (by simp)) hgL hgh
  have hlim : ∫ x in M, inner ℝ (Gh x) (Y x) ∂(μHE[m + 1] : Measure (Eucl P)) =
      (∫ x, h x * v' x ((ω : EuclideanForm (Eucl P) m) x) ∂μ') -
        ∫ x, h x * v x (extDeriv (ω : EuclideanForm (Eucl P) m) x) ∂μ :=
    tendsto_nhds_unique hlhs (hrhs.congr fun k => (hk k).symm)
  
  rw [← hlim]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only
    rw [← hYφ x (innerSL ℝ (Gh x)), innerSL_apply_apply])

 
private theorem slice_identity : ∀ (P m : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) (m + 1)) (T : CurrentOn U (m + 1)) (f : Eucl P → ℝ) (L : ℝ≥0) (G : Eucl P → Eucl P), IsOpen U → IsRectifiableTriple U (m + 1) M θ ξ → (∀ η : TestFormOn U (m + 1), T η = rectifiableCurrentIntegral (m + 1) M θ ξ η) → LipschitzWith L f → Measurable G → (∀ x, ‖G x‖ ≤ L) → (∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M), ∀ Q : Submodule ℝ (Eucl P), HasWeightedApproximateTangentSpaceAt (m + 1) M θ x Q → G x ∈ Q ∧ ∀ u ∈ Q, HasDerivAt (fun s : ℝ => f (x + s • u)) (inner ℝ (G x) u) 0) → ∀ ω : TestFormOn U m, ∀ᵐ t ∂(volume : Measure ℝ), ∀ S : CurrentOn U m, IsSlice T f t S → S ω = rectifiableCurrentIntegral m {x | x ∈ M ∧ f x = t ∧ G x ≠ 0} θ (fun x => (ξ x).comp ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).comp (ContinuousLinearMap.smulRightL ℝ (Eucl P) (Covector (Eucl P) m) (innerSL ℝ (‖G x‖⁻¹ • G x))))) ω := by
  intro P m U M θ ξ T f L G hU hM hT hf hGm hGL hTG ω
  have hfm : Measurable f := hf.continuous.measurable
  
  have hCA := coarea P m U M θ ξ f L G hU hM hf hGm hGL hTG
  
  obtain ⟨hlev, hNT⟩ := coarea_null_sets P
    (μHE[m + 1] : Measure (Eucl P)) (μHE[m] : Measure (Eucl P)) M f G hfm hGm hCA
  
  obtain ⟨g, hgm, hgi, hg0, hgae⟩ :=
    borel_density P m U M θ ξ G ω hM hGm
  have hGg : Integrable (fun x => ‖G x‖ * g x) ((μHE[m + 1] : Measure (Eucl P)).restrict M) :=
    hgi.bdd_mul (c := (L : ℝ)) hGm.norm.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [norm_norm]; exact hGL x)
  
  obtain ⟨hφi, hφab⟩ := signed_coarea P
    (μHE[m + 1] : Measure (Eucl P)) (μHE[m] : Measure (Eucl P)) M f G g hfm hGm hgm hGg hCA
  
  have htr := slice_ae_transfer P (μHE[m + 1] : Measure (Eucl P))
    (μHE[m] : Measure (Eucl P)) M {x | G x ≠ 0} f g
    (fun x => θ x *
      (ξ x).comp ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl P) ℝ).comp
        (ContinuousLinearMap.smulRightL ℝ (Eucl P) (Covector (Eucl P) m)
          (innerSL ℝ (‖G x‖⁻¹ • G x)))) ((ω : EuclideanForm (Eucl P) m) x))
    hM.nullMeasurableSet (hGm (measurableSet_singleton 0).compl) hfm hNT
    (fun x hx => hg0 x (not_not.mp hx)) (hgae.mono fun x hx hxS => hx.1 hxS)
  
  have left_lebesgue_point :
      ∀ φ : ℝ → ℝ, LocallyIntegrable φ (volume : Measure ℝ) → ∀ᵐ t ∂(volume : Measure ℝ), Tendsto (fun ε : ℝ => ε⁻¹ * ∫ r in Ioo (t - ε) t, φ r) (𝓝[>] 0) (𝓝 (φ t)) := by
    intro φ hφ
  
    filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average hφ]
      with t ht
    have hleft := ht.comp (Real.tendsto_Icc_vitaliFamily_left t)
  
    have hsub : Tendsto (fun ε : ℝ => t - ε) (𝓝[>] 0) (𝓝[<] t) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun ε : ℝ => t - ε) (𝓝 0) (𝓝 (t - 0)) := tendsto_const_nhds.sub tendsto_id
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        simp only [mem_Iio]; linarith
  
    refine (hleft.comp hsub).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply, average, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Icc]
    rw [integral_smul_measure, integral_Icc_eq_integral_Ioo, show t - (t - ε) = ε by ring,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hε.le, smul_eq_mul]
  have hleb := left_lebesgue_point
    (fun r => ∫ x in M ∩ f ⁻¹' {r}, g x ∂(μHE[m] : Measure (Eucl P))) hφi.locallyIntegrable
  
  filter_upwards [htr, hleb] with t ht ht'
  intro S hS
  obtain ⟨A, B, ⟨-, μ₁, v₁, hrep₁, hA⟩, ⟨-, μ₂, v₂, hrep₂, hB⟩, hSAB⟩ := hS
  
  have hsmul : ∀ (c : ℝ) (w : Eucl P) (α : Covector (Eucl P) m),
      ContinuousAlternatingMap.alternatizeUncurryFin ((innerSL ℝ (c • w)).smulRight α) =
        c • ContinuousAlternatingMap.alternatizeUncurryFin ((innerSL ℝ w).smulRight α) := by
    intro c w α
    rw [← ContinuousAlternatingMap.alternatizeUncurryFin_smul]
    congr 1
    ext v u
    simp [mul_assoc]
  
  
  have hkey : ∀ ε : ℝ, 0 < ε →
      (∫ x, max 0 (min 1 ((t - f x) / ε)) * v₂ x ((ω : EuclideanForm (Eucl P) m) x) ∂μ₂) -
          (∫ x, max 0 (min 1 ((t - f x) / ε)) *
            v₁ x (extDeriv (ω : EuclideanForm (Eucl P) m) x) ∂μ₁) =
        -(ε⁻¹ * ∫ r in Ioo (t - ε) t, ∫ x in M ∩ f ⁻¹' {r}, g x ∂(μHE[m] : Measure (Eucl P))) := by
    intro ε hε
    obtain ⟨K, hKlip, hGεm, hGεK, hGεTG⟩ := cutoff_tangential_gradient P
      ((μHE[m + 1] : Measure (Eucl P)).restrict M)
      (HasWeightedApproximateTangentSpaceAt (m + 1) M θ) f L G t ε hε hf hGm hGL hTG
      (hlev (t - ε)) (hlev t)
    rw [lipschitz_leibniz P m U M θ ξ T hU hM hT μ₁ v₁ μ₂ v₂ hrep₁ hrep₂
      (fun x => max 0 (min 1 ((t - f x) / ε))) K
      ((f ⁻¹' Ioo (t - ε) t).indicator (fun y => (-ε⁻¹) • G y)) hKlip hGεm hGεK hGεTG ω]
    
    have hpt : ∀ᵐ x ∂((μHE[m + 1] : Measure (Eucl P)).restrict M),
        θ x * ξ x (ContinuousAlternatingMap.alternatizeUncurryFin ((innerSL ℝ
          ((f ⁻¹' Ioo (t - ε) t).indicator (fun y => (-ε⁻¹) • G y) x)).smulRight
            ((ω : EuclideanForm (Eucl P) m) x))) =
          (f ⁻¹' Ioo (t - ε) t).indicator (fun y => -ε⁻¹ * (‖G y‖ * g y)) x := by
      filter_upwards [hgae] with x hx
      by_cases hxs : x ∈ f ⁻¹' Ioo (t - ε) t
      · rw [indicator_of_mem hxs, indicator_of_mem hxs, hsmul, ← hx.2, map_smul, smul_eq_mul]
        ring
      · have h0 := hsmul 0 0 ((ω : EuclideanForm (Eucl P) m) x)
        rw [zero_smul, zero_smul] at h0
        rw [indicator_of_notMem hxs, indicator_of_notMem hxs, h0, map_zero, mul_zero]
    rw [integral_congr_ae hpt, setIntegral_indicator (hfm measurableSet_Ioo), integral_const_mul,
      hφab]
    ring
  
  have hχm : ∀ ε : ℝ, 0 < ε → Measurable fun s : ℝ => max 0 (min 1 ((t - s) / ε)) :=
    fun ε _ => by fun_prop
  have hχb : ∀ ε s : ℝ, 0 < ε → |max 0 (min 1 ((t - s) / ε))| ≤ 1 := by
    intro ε s _
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hχ1 : ∀ ε s : ℝ, 0 < ε → s ≤ t - ε → max 0 (min 1 ((t - s) / ε)) = 1 := by
    intro ε s hε hs
    rw [min_eq_left ((one_le_div hε).mpr (by linarith)), max_eq_right zero_le_one]
  have hχ0 : ∀ ε s : ℝ, 0 < ε → t ≤ s → max 0 (min 1 ((t - s) / ε)) = 0 := fun ε s hε hs =>
    max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))
  
  have hlim₂ := DifferentialGeometry.Analysis.GeometricMeasure.Slicing.pointwise_cutoff_tendsto P U hU f L hf.lipschitzOnWith μ₂
    (fun x => v₂ x ((ω : EuclideanForm (Eucl P) m) x)) (hrep₂ ω).1
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport fun h => hx (ω.property.2 h)])
    t (fun ε s => max 0 (min 1 ((t - s) / ε))) hχm hχb hχ1 hχ0
  have hlim₁ := DifferentialGeometry.Analysis.GeometricMeasure.Slicing.pointwise_cutoff_tendsto P U hU f L hf.lipschitzOnWith μ₁
    (fun x => v₁ x (extDeriv (ω : EuclideanForm (Eucl P) m) x))
    (hrep₁ (extDerivTestOn U m ω)).1
    (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport fun h =>
        hx (ω.property.2 (tsupport_extDeriv_subset _ h))])
    t (fun ε s => max 0 (min 1 ((t - s) / ε))) hχm hχb hχ1 hχ0
  
  have hBA := tendsto_nhds_unique
    ((hlim₂.sub hlim₁).congr' (eventually_nhdsWithin_of_forall (s := Ioi 0) fun ε hε => hkey ε hε))
    ht'.neg
  have hAω : A.boundary ω = ∫ x in {x | x ∈ U ∧ f x < t},
      v₁ x (extDeriv (ω : EuclideanForm (Eucl P) m) x) ∂μ₁ :=
    hA (extDerivTestOn U m ω)
  have hφt : A.boundary ω - B ω = ∫ x in M ∩ f ⁻¹' {t}, g x ∂(μHE[m] : Measure (Eucl P)) := by
    rw [hAω, hB ω]
    beta_reduce at hBA
    linarith
  rw [hSAB ω, hφt, ht]
  rfl

 
private theorem countable_seq_dense : ∀ (P k : ℕ) (U K : Set (Eucl P)), IsCompact K → K ⊆ U → ∃ E : Set (TestFormOn U k), E.Countable ∧ ∀ ω : TestFormOn U k, tsupport (ω : EuclideanForm (Eucl P) k) ⊆ K → ∃ e : ℕ → TestFormOn U k, (∀ l, e l ∈ E) ∧ TestFormOnConverges e ω := by
  intro P k U K hK hKU
  
  have hgen : ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [SecondCountableTopology G]
      (i : ℕ), SecondCountableTopology (ContinuousMultilinearMap ℝ (fun _ : Fin i => Eucl P) G) := by
    intro G _ _ _ i
    induction i with
    | zero =>
      exact (continuousMultilinearCurryFin0 ℝ (Eucl P) G).toHomeomorph.secondCountableTopology
    | succ n ih =>
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Eucl P)
        G).toHomeomorph.secondCountableTopology
  have hCov : SecondCountableTopology (Covector (Eucl P) k) := by
    have := hgen ℝ k
    exact ContinuousAlternatingMap.isEmbedding_toContinuousMultilinearMap.isInducing.secondCountableTopology
  have hSC : ∀ i : ℕ, SecondCountableTopology
      (ContinuousMultilinearMap ℝ (fun _ : Fin i => Eucl P) (Covector (Eucl P) k)) :=
    fun i => hgen _ i
  
  let J : (m : ℕ) → TestFormOn U k → Eucl P → ((i : Fin (m + 1)) →
      ContinuousMultilinearMap ℝ (fun _ : Fin i => Eucl P) (Covector (Eucl P) k)) :=
    fun m ω x i => iteratedFDeriv ℝ i (ω : EuclideanForm (Eucl P) k) x
  have hJcont : ∀ m (ω : TestFormOn U k), Continuous (J m ω) := fun m ω =>
    continuous_pi fun i => ω.2.1.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  let D : Set (TestFormOn U k) := {ω | tsupport (ω : EuclideanForm (Eucl P) k) ⊆ K}
  
  have hnet : ∀ j : ℕ, ∃ t : Finset (Eucl P), (↑t : Set (Eucl P)) ⊆ K ∧
      K ⊆ ⋃ y ∈ t, Metric.ball y (1 / ((j : ℝ) + 1)) := by
    intro j
    obtain ⟨t, htK, ht, hcov⟩ := hK.finite_cover_balls (e := 1 / ((j : ℝ) + 1)) (by positivity)
    exact ⟨ht.toFinset, by simpa using htK, by simpa using hcov⟩
  choose net hnetK hnet using hnet
  
  
  have key : ∀ m j : ℕ, ∃ E' : Set (TestFormOn U k), E'.Countable ∧ E' ⊆ D ∧
      ∀ ω ∈ D, (∀ x ∈ K, ∀ y ∈ K, dist x y < 1 / ((j : ℝ) + 1) →
          dist (J m ω x) (J m ω y) < 1 / ((m : ℝ) + 1)) →
        ∃ η ∈ E', ∀ x ∈ K, dist (J m ω x) (J m η x) < 3 / ((m : ℝ) + 1) := by
    intro m j
    set r : ℝ := 1 / ((m : ℝ) + 1) with hr_def
    have hr : 0 < r := by positivity
    let Dj : Set (TestFormOn U k) := {ω | ω ∈ D ∧ ∀ x ∈ K, ∀ y ∈ K,
      dist x y < 1 / ((j : ℝ) + 1) → dist (J m ω x) (J m ω y) < r}
    let g : TestFormOn U k → (net j → ((i : Fin (m + 1)) →
        ContinuousMultilinearMap ℝ (fun _ : Fin i => Eucl P) (Covector (Eucl P) k))) :=
      fun ω y => J m ω y
    obtain ⟨S, hSA, hSc, hAS⟩ :=
      (TopologicalSpace.IsSeparable.of_separableSpace (g '' Dj)).exists_countable_dense_subset
    have hpre : ∀ s : S, ∃ ω ∈ Dj, g ω = s := fun s => hSA s.2
    choose pick hpickD hpickg using hpre
    have : Countable S := hSc.to_subtype
    refine ⟨Set.range pick, Set.countable_range pick, ?_, ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact (hpickD s).1
    · intro ω hωD hωmod
      obtain ⟨s, hsS, hdist⟩ := (Metric.mem_closure_iff (α := net j → (i : Fin (m + 1)) →
          ContinuousMultilinearMap ℝ (fun _ : Fin i => Eucl P) (Covector (Eucl P) k))).mp
        (hAS ⟨ω, ⟨hωD, hωmod⟩, rfl⟩) r hr
      have hηD : pick ⟨s, hsS⟩ ∈ Dj := hpickD ⟨s, hsS⟩
      have hgη : g (pick ⟨s, hsS⟩) = s := hpickg ⟨s, hsS⟩
      refine ⟨pick ⟨s, hsS⟩, ⟨⟨s, hsS⟩, rfl⟩, fun x hx => ?_⟩
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hnet j hx)
      have hyK : y ∈ K := hnetK j hy
      have hxy' : dist x y < 1 / ((j : ℝ) + 1) := Metric.mem_ball.mp hxy
      rw [← hgη] at hdist
      have h1 : dist (J m ω x) (J m ω y) < r := hωmod x hx y hyK hxy'
      have h2 : dist (J m ω y) (J m (pick ⟨s, hsS⟩) y) < r :=
        (dist_le_pi_dist (g ω) (g (pick ⟨s, hsS⟩)) ⟨y, hy⟩).trans_lt hdist
      have h3 : dist (J m (pick ⟨s, hsS⟩) y) (J m (pick ⟨s, hsS⟩) x) < r :=
        hηD.2 y hyK x hx (by rwa [dist_comm])
      have h4 := dist_triangle4 (J m ω x) (J m ω y) (J m (pick ⟨s, hsS⟩) y)
        (J m (pick ⟨s, hsS⟩) x)
      rw [show 3 / ((m : ℝ) + 1) = r + r + r by rw [hr_def]; ring]
      linarith
  choose E' hE'c hE'D hE' using key
  refine ⟨⋃ m, ⋃ j, E' m j,
    Set.countable_iUnion fun m => Set.countable_iUnion fun j => hE'c m j, ?_⟩
  intro ω hω
  
  have hlevel : ∀ m : ℕ, ∃ η ∈ ⋃ m', ⋃ j, E' m' j, η ∈ D ∧
      ∀ x ∈ K, dist (J m ω x) (J m η x) < 3 / ((m : ℝ) + 1) := by
    intro m
    have huc : UniformContinuousOn (J m ω) K :=
      hK.uniformContinuousOn_of_continuous (hJcont m ω).continuousOn
    obtain ⟨δ, hδ, hδ'⟩ := (Metric.uniformContinuousOn_iff (α := Eucl P) (β := (i : Fin (m + 1)) →
        ContinuousMultilinearMap ℝ (fun _ : Fin i => Eucl P) (Covector (Eucl P) k))).mp huc
      (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    obtain ⟨η, hηE, hη⟩ := hE' m j ω hω fun x hx y hy hxy => hδ' x hx y hy (hxy.trans hj)
    exact ⟨η, Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨j, hηE⟩⟩, hE'D m j hηE, hη⟩
  choose e heE heD he using hlevel
  
  refine ⟨e, heE, K, hK, hKU, heD, hω, fun i => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (3 / ε)
  filter_upwards [eventually_ge_atTop (max i m₀)] with m hm x hx
  have him : i < m + 1 := Nat.lt_succ_of_le ((le_max_left i m₀).trans hm)
  have h3 : 3 / ((m : ℝ) + 1) < ε := by
    have hm' : (m₀ : ℝ) ≤ m := by exact_mod_cast (le_max_right i m₀).trans hm
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hm₀
    nlinarith
  exact (dist_le_pi_dist (J m ω x) (J m (e m) x) ⟨i, him⟩).trans_lt ((he m x hx).trans h3)

 
private theorem current_tendsto :
    ∀ (P k : ℕ) (U : Set (Eucl P)) (S : CurrentOn U k) (e : ℕ → TestFormOn U k)
      (ω : TestFormOn U k), TestFormOnConverges e ω →
        Tendsto (fun l => S (e l)) atTop (𝓝 (S ω)) := by
  intro P k U S e ω ⟨K, hK, hKU, he, hω, hd⟩
  
  have hconv : TestFormOnConverges (fun l => e l - ω) 0 := by
    refine ⟨K, hK, hKU, fun l => (tsupport_sub _ _).trans (union_subset (he l) hω), by simp,
      fun i => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
    
    have hsub : ∀ l x, iteratedFDeriv ℝ i
        ((e l : EuclideanForm (Eucl P) k) - (ω : EuclideanForm (Eucl P) k)) x =
          iteratedFDeriv ℝ i (e l : EuclideanForm (Eucl P) k) x -
            iteratedFDeriv ℝ i (ω : EuclideanForm (Eucl P) k) x := fun l x =>
      iteratedFDeriv_sub_apply ((e l).property.1.1.of_le (by exact_mod_cast le_top)).contDiffAt
        (ω.property.1.1.of_le (by exact_mod_cast le_top)).contDiffAt
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hd i) ε hε] with l hl x hx
    simpa [hsub, dist_eq_norm, norm_sub_rev] using hl x hx
  
  have hlim := (S.continuous' _ hconv).add_const (S ω)
  rw [zero_add] at hlim
  refine hlim.congr fun l => ?_
  rw [S.toAlgebraicCurrent.map_sub (e l) ω, sub_add_cancel]

 
private theorem testform_determining :
    ∀ (P k : ℕ) (U : Set (Eucl P)), IsOpen U → ∃ E : Set (TestFormOn U k), E.Countable ∧
      ∀ S R : CurrentOn U k, (∀ e ∈ E, S e = R e) → S = R := by
  intro P k U hU
  
  
  obtain ⟨W, hW, hWK⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compactlyContainedOpen_exhaustion P U hU
  choose E hE hEω using fun i => countable_seq_dense P k U
    (closure (W i)) (hW i).2.1 (hW i).2.2
  refine ⟨⋃ i, E i, countable_iUnion hE, fun S R hSR => CurrentOn.ext fun ω => ?_⟩
  
  obtain ⟨i, hi⟩ := hWK _ ω.2.1.2 ω.2.2
  obtain ⟨e, heE, he⟩ := hEω i ω (hi.trans subset_closure)
  
  refine tendsto_nhds_unique (current_tendsto P k U S e ω he) ?_
  exact (current_tendsto P k U R e ω he).congr fun l =>
    (hSR (e l) (mem_iUnion.2 ⟨i, heE l⟩)).symm

 
private theorem tau_current : ∀ (P k : ℕ) (U M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) k), IsRectifiableTriple U k M θ ξ → ∃ R : CurrentOn U k, ∀ ω : TestFormOn U k, R ω = rectifiableCurrentIntegral k M θ ξ ω := by
  intro P k U M θ ξ hT
  
  have hI : ∀ ω : TestFormOn U k, IntegrableOn
      (fun x => θ x * ξ x ((ω : EuclideanForm (Eucl P) k) x)) M (μHE[k] : Measure (Eucl P)) :=
    fun ω => (DifferentialGeometry.Analysis.GeometricMeasure.Currents.integrableOn_rectifiableCurrentIntegral P k U M θ ξ hT).2 _
      (ContDiff.continuous ω.property.1.1) ω.property.1.2 ω.property.2
  
  have hunit : ∀ᵐ x ∂((μHE[k] : Measure (Eucl P)).restrict M),
      ∀ α : Covector (Eucl P) k, |ξ x α| ≤ ‖α‖ := by
    filter_upwards [hT.orients] with x hx α
    obtain ⟨τ, hτ, -, hξ⟩ := hx
    have h1 : |simpleNVector τ α| ≤ ‖α‖ := by
      rw [simpleNVector_apply, ← Real.norm_eq_abs]
      calc ‖α τ‖ ≤ ‖α‖ * ∏ i, ‖τ i‖ := α.le_opNorm τ
        _ = ‖α‖ := by simp [hτ.1]
    rcases hξ with h | h
    · rw [h]; exact h1
    · rw [h]; simpa [abs_neg] using h1
  refine ⟨⟨{ toFun := fun ω => rectifiableCurrentIntegral k M θ ξ ω
             map_add' := fun ω η => ?_
             map_smul' := fun c ω => ?_ }, fun ωs hconv => ?_⟩, fun ω => rfl⟩
  · simp only [rectifiableCurrentIntegral, Submodule.coe_add, Pi.add_apply, map_add, mul_add]
    exact integral_add (hI ω) (hI η)
  · simp only [rectifiableCurrentIntegral, Submodule.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul,
      RingHom.id_apply]
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  · change Tendsto (fun j => rectifiableCurrentIntegral k M θ ξ (ωs j)) atTop (𝓝 0)
    obtain ⟨K, hKc, hKU, hsupp, -, hderiv⟩ := hconv
    have hKm : MeasurableSet K := hKc.isClosed.measurableSet
    
    have hsmall : ∀ ε > 0, ∀ᶠ j in atTop, ∀ x, ‖(ωs j : EuclideanForm (Eucl P) k) x‖ < ε := by
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hderiv 0) ε hε] with j hj x
      by_cases hx : x ∈ K
      · simpa using hj x hx
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp j h)), norm_zero]
        exact hε
    
    have key := tendsto_integral_filter_of_dominated_convergence
      (μ := (μHE[k] : Measure (Eucl P)).restrict M) (l := atTop)
      (F := fun j x => θ x * ξ x ((ωs j : EuclideanForm (Eucl P) k) x))
      (f := fun _ => (0 : ℝ)) (K.indicator fun x => |θ x|)
      (Eventually.of_forall fun j => (hI (ωs j)).aestronglyMeasurable)
      ?_ ?_ ?_
    · simp only [integral_zero] at key
      exact key
    · filter_upwards [hsmall 1 one_pos] with j hj
      filter_upwards [hunit] with x hx
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |θ x| * |ξ x ((ωs j : EuclideanForm (Eucl P) k) x)| ≤ |θ x| * 1 :=
              mul_le_mul_of_nonneg_left ((hx _).trans (hj x).le) (abs_nonneg _)
          _ = |θ x| := mul_one _
      · rw [indicator_of_notMem hxK, image_eq_zero_of_notMem_tsupport (fun h => hxK (hsupp j h)),
          map_zero, mul_zero, norm_zero]
    · rw [integrable_indicator_iff hKm, IntegrableOn, Measure.restrict_restrict hKm, inter_comm]
      exact (hT.integrableOn K hKc hKU).abs
    · refine Eventually.of_forall fun x => ?_
      have h0 : Tendsto (fun j => (ωs j : EuclideanForm (Eucl P) k) x) atTop (𝓝 0) :=
        Metric.tendsto_nhds.mpr fun ε hε => (hsmall ε hε).mono fun j hj => by
          rw [dist_zero_right]; exact hj x
      have h1 := ((ξ x).continuous.tendsto 0).comp h0
      rw [map_zero] at h1
      simpa using (tendsto_const_nhds (x := θ x)).mul h1

 
theorem integer_multiplicity_ae : ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ T : CurrentOn U (m + 1), (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ ∧ T.boundary.massOn W < ∞) → ∀ (f : Eucl P → ℝ) (L : ℝ≥0), LipschitzOnWith L f U → IsIntegerMultiplicity T → ∀ᵐ t ∂(volume : Measure ℝ), ∀ S : CurrentOn U m, IsSlice T f t S → IsIntegerMultiplicity S := by
  intro P m U hU T _hmass f L hf hT
  obtain ⟨M, θ, ξ, hMθξ, hθ, hTM⟩ := hT
  
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  have hslice : ∀ t (S : CurrentOn U m), IsSlice T f t S → IsSlice T g t S := by
    intro t S hS
    have hA : {x | x ∈ U ∧ f x < t} = {x | x ∈ U ∧ g x < t} :=
      Set.ext fun x => and_congr_right fun hx => by rw [hfg hx]
    unfold IsSlice at hS ⊢
    rwa [← hA]
  
  obtain ⟨G, hGm, hGL, hG⟩ := tangential_gradient P m U M θ ξ g L hU hMθξ hg
  obtain ⟨E, hEc, hE⟩ := testform_determining P m U hU
  
  
  filter_upwards [slice_triple P m U M θ ξ g L G hU hMθξ hg hGm hGL hG,
    (ae_ball_iff hEc).2 fun e (_ : e ∈ E) =>
      slice_identity P m U M θ ξ T g L G hU hMθξ hTM hg hGm hGL hG e]
    with t ht hSE
  intro S hS
  
  obtain ⟨R, hR⟩ := tau_current P m U _ θ _ ht
  have hSR : S = R := hE S R fun e he => (hSE e he S (hslice t S hS)).trans (hR e).symm
  refine ⟨_, θ, _, ht, fun x hx => hθ x hx.1, fun ω => ?_⟩
  rw [hSR, hR]

end DifferentialGeometry.Analysis.GeometricMeasure.Slicing
