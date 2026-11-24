/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.TiltExcessDecayAtOrigin
public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.LocalMultiplicityOne
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.Rescaling

@[expose] public section

section RegularPointsDense

open MeasureTheory Metric Set Filter Topology EuclideanSpace
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
open DifferentialGeometry.Analysis.GeometricMeasure.Submanifold
open DifferentialGeometry.Analysis.GeometricMeasure.Allard
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

namespace Varifold

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E}

theorem translate_weight (V : Varifold n U) (c : E) :
    (V.translate c).weight = V.weight.map (fun y => y + c) := by
  have htp : Measurable (translatePointMap (n := n) c) :=
    (measurable_fst.add_const c).prodMk measurable_snd
  change (V.toMeasure.map (translatePointMap c)).map Prod.fst =
    (V.toMeasure.map Prod.fst).map (fun y => y + c)
  rw [Measure.map_map measurable_fst htp,
    Measure.map_map (measurable_add_const c) measurable_fst]
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem support_map_add_right (μ : Measure E) (c : E) :
    (μ.map (fun y => y + c)).support = (fun y => y + c) '' μ.support := by
  have he : MeasurableEmbedding (fun y : E => y + c) := measurableEmbedding_addRight c
  ext x
  rw [image_add_right, mem_preimage, Measure.mem_support_iff_forall,
    Measure.mem_support_iff_forall]
  constructor
  · intro h N hN
    have h' := h _ (((continuous_id.add continuous_const : Continuous fun y : E => y + -c)
      ).continuousAt.preimage_mem_nhds hN)
    rw [he.map_apply] at h'
    convert h' using 2
    ext z
    simp
  · intro h N hN
    rw [he.map_apply]
    exact h _ (((continuous_id.add continuous_const : Continuous fun y : E => y + c)
      ).continuousAt.preimage_mem_nhds (by simpa using hN))

theorem translate_supportInDomain (V : Varifold n U) (c : E) :
    (V.translate c).supportInDomain = (fun y => y + c) '' V.supportInDomain := by
  simp only [supportInDomain]
  rw [translate_weight, support_map_add_right, image_inter (add_left_injective c)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem withDensity_restrict_preimage_add (M : Set E) (θ : E → ℝ) (x₀ : E) :
    ((μHE[n] : Measure E).restrict ((fun y => y + x₀) ⁻¹' M)).withDensity
        (fun y => ENNReal.ofReal (θ (y + x₀))) =
      (((μHE[n] : Measure E).restrict M).withDensity
        (fun y => ENNReal.ofReal (θ y))).map (fun y => y - x₀) := by
  have hτ : MeasurePreserving (fun y : E => y + x₀) μHE[n] μHE[n] :=
    (IsometryEquiv.addRight x₀).measurePreserving_euclideanHausdorffMeasure n
  have hτe : MeasurableEmbedding (fun y : E => y + x₀) := measurableEmbedding_addRight x₀
  have hσ : Measurable (fun y : E => y - x₀) := measurable_sub_const x₀
  ext A hA
  have hset : (fun y => y + x₀) ⁻¹' ((fun y => y - x₀) ⁻¹' A ∩ M) =
      A ∩ (fun y => y + x₀) ⁻¹' M := by
    ext y
    simp
  have key := hτ.setLIntegral_comp_preimage_emb hτe (fun x => ENNReal.ofReal (θ x))
    ((fun y => y - x₀) ⁻¹' A ∩ M)
  rw [hset] at key
  rw [Measure.map_apply hσ hA, withDensity_apply _ hA, withDensity_apply _ (hσ hA),
    Measure.restrict_restrict hA, Measure.restrict_restrict (hσ hA), ← key]

theorem isVarifoldOf.translate {V : Varifold n U} {M : Set E} {θ : E → ℝ}
    (hV : V.isVarifoldOf M θ) (c : E) :
    (V.translate c).isVarifoldOf ((fun y => y + c) '' M) (fun y => θ (y - c)) := by
  obtain ⟨hMr, hθl, P, hPm, hPt, hVP⟩ := hV
  have hsub : ∀ y : E, y - c = y + -c := fun y => sub_eq_add_neg y c
  have hwd : ((μHE[n] : Measure E).restrict ((fun y => y + c) '' M)).withDensity
      (fun y => ENNReal.ofReal (θ (y - c))) =
      (((μHE[n] : Measure E).restrict M).withDensity
        (fun y => ENNReal.ofReal (θ y))).map (fun y => y + c) := by
    have h := withDensity_restrict_preimage_add (n := n) M θ (-c)
    simp only [sub_neg_eq_add] at h
    rw [image_add_right]
    simp only [hsub]
    exact h
  have hP' : AEMeasurable (fun y => P (y - c))
      ((((μHE[n] : Measure E).restrict M).withDensity
        (fun y => ENNReal.ofReal (θ y))).map (fun y => y + c)) :=
    (measurableEmbedding_addRight c).aemeasurable_map_iff.2 (by
      simpa only [Function.comp_def, add_sub_cancel_right] using hPm)
  refine ⟨?_, ?_, fun y => P (y - c), ?_, ?_, ?_⟩
  · rw [image_add_right]
    exact hMr.preimage_add (-c)
  · have h := hθl.preimage_add (-c)
    rw [image_add_right, image_add_right]
    simpa only [hsub] using h
  · rw [hwd]
    exact hP'
  · have hτ : MeasurePreserving (fun y : E => y + -c) μHE[n] μHE[n] :=
      (IsometryEquiv.addRight (-c)).measurePreserving_euclideanHausdorffMeasure n
    have hτe : MeasurableEmbedding (fun y : E => y + -c) := measurableEmbedding_addRight (-c)
    rw [← (hτ.restrict_preimage_emb hτe M).map_eq, hτe.ae_map_iff] at hPt
    rw [image_add_right]
    simp only [hsub]
    filter_upwards [hPt] with x hx using hasWeightedApproximateTangentSpaceAt_preimage_add_iff.2 hx
  · have htp : Measurable (translatePointMap (n := n) c) :=
      (measurable_fst.add_const c).prodMk measurable_snd
    have hg : AEMeasurable (fun x => (x, P x))
        (((μHE[n] : Measure E).restrict M).withDensity (fun x => ENNReal.ofReal (θ x))) :=
      measurable_id.aemeasurable.prodMk hPm
    have hg' : AEMeasurable (fun x => (x, P (x - c)))
        ((((μHE[n] : Measure E).restrict M).withDensity
          (fun y => ENNReal.ofReal (θ y))).map (fun y => y + c)) :=
      measurable_id.aemeasurable.prodMk hP'
    change V.toMeasure.map (translatePointMap c) = _
    rw [hVP, hwd, AEMeasurable.map_map_of_aemeasurable htp.aemeasurable hg,
      AEMeasurable.map_map_of_aemeasurable hg' (measurable_add_const c).aemeasurable]
    congr 1
    funext x
    simp [translatePointMap]

theorem hasMeanCurvature.translate {V : Varifold n U} {H : E → E} (hH : V.hasMeanCurvature H)
    (c : E) : (V.translate c).hasMeanCurvature (fun y => H (y - c)) := by
  obtain ⟨hHloc, hHfv⟩ := hH
  have he : MeasurableEmbedding (fun y : E => y + c) := measurableEmbedding_addRight c
  refine ⟨fun y hy => ?_, fun X => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨G, hG, hGi⟩ := hHloc x hx
    refine ⟨(fun z => z - c) ⁻¹' G, ?_, ?_⟩
    · have hmaps : MapsTo (fun z => z - c) ((fun y => y + c) '' U) U := by
        rintro _ ⟨z, hz, rfl⟩
        simpa using hz
      have h := ((continuous_sub_right c).continuousWithinAt (s := (fun y => y + c) '' U)
        (x := x + c)).tendsto_nhdsWithin hmaps
      rw [add_sub_cancel_right] at h
      exact h hG
    · have h1 : (fun y => y + c) ⁻¹' ((fun z => z - c) ⁻¹' G) = G := by
        ext z
        simp
      rw [translate_weight, he.integrableOn_map_iff, h1]
      simpa only [Function.comp_def, add_sub_cancel_right] using hGi
  · let Y : TestVectorField (E := E) U :=
      { toFun := fun x => X (x + c)
        contDiff := X.contDiff.comp (contDiff_id.add contDiff_const)
        compactSupport := X.compactSupport.comp_homeomorph (Homeomorph.addRight c)
        support_subset := fun x hx => by
          obtain ⟨z, hz, hzx⟩ := X.support_subset
            (tsupport_comp_subset_preimage X.toFun (continuous_add_const c) hx)
          rw [add_left_injective c hzx] at hz
          exact hz }
    have key : ∫ z, tangentialDivergence (fun x => X (x + c)) z.1 z.2 ∂V.toMeasure =
        -∫ x, inner ℝ (X (x + c)) (H x) ∂V.weight := hHfv Y
    have hdiv : ∀ z : E × Grassmannian n E, tangentialDivergence X (z.1 + c) z.2 =
        tangentialDivergence (fun x => X (x + c)) z.1 z.2 := fun z => by
      simp only [tangentialDivergence, fderiv_comp_add_right]
    change ∫ z, tangentialDivergence X z.1 z.2 ∂(V.toMeasure.map (translatePointMap c)) =
      -∫ x, inner ℝ (X x) (H (x - c)) ∂(V.translate c).weight
    have htp : Measurable (translatePointMap (n := n) c) :=
      (measurable_fst.add_const c).prodMk measurable_snd
    rw [integral_map htp.aemeasurable
      (continuous_tangentialDivergence X.contDiff).aestronglyMeasurable, translate_weight,
      he.integral_map]
    simp only [translatePointMap, hdiv, add_sub_cancel_right]
    exact key

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasWeightedApproximateTangentSpaceAt_inter_smul_iff [MeasurableSpace E]
    [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M B : Set E} {θ : E → ℝ}
    (hB : IsOpen B) {c : ℝ} (hc : 0 < c) {x : E} (hx : x ∈ B) {P : Submodule ℝ E} :
    HasWeightedApproximateTangentSpaceAt n (M ∩ B) (fun y => c * θ y) x P ↔
      HasWeightedApproximateTangentSpaceAt n M θ x P := by
  obtain ⟨d, hd, hdB⟩ := Metric.isOpen_iff.1 hB x hx
  refine and_congr_right fun _ => forall_congr' fun f => ?_
  obtain ⟨R, hR, hfR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall_lt 0 0
  have hev : (fun r : ℝ => ∫ y in blowUp x r '' (M ∩ B), f y * (c * θ (x + r • y)) ∂μHE[n])
      =ᶠ[𝓝[>] 0] fun r => c * ∫ y in blowUp x r '' M, f y * θ (x + r • y) ∂μHE[n] := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hd hR)] with r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have himg : ∀ S : Set E, blowUp x r '' S = (fun y => x + r • y) ⁻¹' S :=
      fun S => congrFun (image_eq_preimage_of_inverse
        (fun y => by simp [blowUp, smul_smul, hr0])
        fun y => by simp [blowUp, hr0]) S
    have hBr : MeasurableSet ((fun y : E => x + r • y) ⁻¹' B) :=
      (hB.preimage (by fun_prop)).measurableSet
    have hvan : ∀ y ∉ (fun y : E => x + r • y) ⁻¹' B, f y * (c * θ (x + r • y)) = 0 := by
      intro y hy
      by_cases hfy : f y = 0
      · rw [hfy, zero_mul]
      · refine absurd ?_ hy
        have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 (hfR (subset_tsupport f hfy))
        apply hdB
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1.le]
        calc r * ‖y‖ ≤ r * R := mul_le_mul_of_nonneg_left hyR hr.1.le
          _ < d := (lt_div_iff₀ hR).1 hr.2
    rw [himg, himg, preimage_inter, inter_comm, ← Measure.restrict_restrict hBr,
      setIntegral_eq_integral_of_forall_compl_eq_zero hvan, ← integral_const_mul]
    congr 1
    funext y
    ring
  constructor
  · intro h
    simpa only [mul_assoc, inv_mul_cancel_left₀ hc.ne'] using (h.congr' hev).const_mul c⁻¹
  · intro h
    simpa only [mul_assoc] using (h.const_mul c).congr' hev.symm

private theorem exists_restrict_smul {V : Varifold n U} {M : Set E} {θ : E → ℝ}
    (hV : V.isVarifoldOf M θ) {B : Set E} (hB : IsOpen B) (hBU : B ⊆ U) {c : ℝ} (hc : 0 < c) :
    ∃ W : Varifold n B, W.isVarifoldOf (M ∩ B) (fun x => c * θ x) ∧
      W.weight = ENNReal.ofReal c • V.weight.restrict B ∧
      W.supportInDomain = B ∩ V.supportInDomain ∧
      ∀ H : E → E, V.hasMeanCurvature H → W.hasMeanCurvature H := by
  have hBm : MeasurableSet B := hB.measurableSet
  let W : Varifold n B :=
    { isOpen_domain := hB
      toMeasure := ENNReal.ofReal c • V.toMeasure.restrict (B ×ˢ univ)
      supported := by
        rw [Measure.smul_apply, Measure.restrict_apply (hBm.compl.prod MeasurableSet.univ)]
        have hdisj : (Bᶜ ×ˢ (univ : Set (Grassmannian n E))) ∩ (B ×ˢ univ) = ∅ := by
          ext z
          simp
        rw [hdisj, measure_empty, smul_zero]
      finite_on_compact := fun K hK hKB => by
        rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
          (V.finite_on_compact K hK (hKB.trans hBU)) (Measure.restrict_le_self _)) }
  have hweight : W.weight = ENNReal.ofReal c • V.weight.restrict B := by
    change (ENNReal.ofReal c • V.toMeasure.restrict (B ×ˢ univ)).map Prod.fst = _
    rw [Measure.map_smul _ measurable_fst.aemeasurable, prod_univ,
      ← Measure.restrict_map measurable_fst hBm]
    rfl
  have hsupp : W.supportInDomain = B ∩ V.supportInDomain := by
    have hsmul : (ENNReal.ofReal c • V.weight.restrict B).support =
        (V.weight.restrict B).support :=
      Subset.antisymm Measure.smul_absolutelyContinuous.support_mono
        (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.2 hc).ne').support_mono
    simp only [supportInDomain]
    rw [hweight, hsmul, ← inter_assoc, inter_eq_left.2 hBU]
    refine Subset.antisymm (fun x hx => ⟨hx.1, Measure.support_mono Measure.restrict_le_self hx.2⟩)
      fun x hx => ⟨hx.1, Measure.interior_inter_support ⟨by rw [hB.interior_eq]; exact hx.1, hx.2⟩⟩
  obtain ⟨hMr, hθl, P, hPm, hPt, hVP⟩ := hV
  obtain ⟨hMU, hMn, hpos, hθm, hint⟩ := hθl
  have hwd : ((μHE[n] : Measure E).restrict (M ∩ B)).withDensity
      (fun x => ENNReal.ofReal (c * θ x)) = ENNReal.ofReal c •
        ((((μHE[n] : Measure E).restrict M).withDensity
          (fun x => ENNReal.ofReal (θ x))).restrict B) := by
    rw [restrict_withDensity hBm, Measure.restrict_restrict hBm, inter_comm B,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext x
    exact ENNReal.ofReal_mul hc.le
  have hg : AEMeasurable (fun x => (x, P x))
      (((μHE[n] : Measure E).restrict M).withDensity (fun x => ENNReal.ofReal (θ x))) :=
    measurable_id.aemeasurable.prodMk hPm
  have hpre : (fun x => (x, P x)) ⁻¹' (B ×ˢ (univ : Set (Grassmannian n E))) = B := by
    ext x
    simp
  refine ⟨W, ⟨hMr.mono inter_subset_left, ⟨inter_subset_right, hMn.inter hBm.nullMeasurableSet,
    fun x hx => mul_pos hc (hpos x hx.1),
    (hθm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).const_mul c,
    fun K hK hKB => ((hint K hK (hKB.trans hBU)).mono_set fun x hx => ⟨hx.1.1, hx.2⟩).const_mul c⟩,
    P, ?_, ?_, ?_⟩, hweight, hsupp, fun H hH => ⟨fun x hx => ?_, fun X => ?_⟩⟩
  · rw [hwd]
    exact (hPm.mono_measure Measure.restrict_le_self).smul_measure _
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hPt,
      ae_restrict_mem₀ (hMn.inter hBm.nullMeasurableSet)] with x hx hxMB
    exact (hasWeightedApproximateTangentSpaceAt_inter_smul_iff hB hc hxMB.2).2 hx
  · change ENNReal.ofReal c • V.toMeasure.restrict (B ×ˢ univ) = _
    rw [hwd, hVP, Measure.restrict_map_of_aemeasurable hg (hBm.prod MeasurableSet.univ), hpre,
      Measure.map_smul _ (hg.mono_measure Measure.restrict_le_self)]
  · obtain ⟨G, hG, hHG⟩ := hH.1 x (hBU hx)
    refine ⟨G, nhdsWithin_mono x hBU hG, ?_⟩
    rw [hweight, IntegrableOn, Measure.restrict_smul]
    exact Integrable.smul_measure (hHG.mono_measure Measure.restrict_le_self) ENNReal.ofReal_ne_top
  · let Y : TestVectorField (E := E) U :=
      ⟨X.toFun, X.contDiff, X.compactSupport, X.support_subset.trans hBU⟩
    have key : ∫ z, tangentialDivergence X z.1 z.2 ∂V.toMeasure =
        -∫ x, inner ℝ (X x) (H x) ∂V.weight := hH.2 Y
    have hvan : ∀ z ∉ B ×ˢ (univ : Set (Grassmannian n E)), tangentialDivergence X z.1 z.2 = 0 :=
      fun z hz => Function.notMem_support.1 fun h =>
        hz ⟨X.support_subset (support_tangentialDivergence_subset X h).1, mem_univ _⟩
    have hvan' : ∀ x ∉ B, inner ℝ (X x) (H x) = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (X.support_subset h), inner_zero_left]
    change ∫ z, tangentialDivergence X z.1 z.2
        ∂(ENNReal.ofReal c • V.toMeasure.restrict (B ×ˢ univ)) =
      -∫ x, inner ℝ (X x) (H x) ∂W.weight
    rw [hweight, integral_smul_measure, integral_smul_measure,
      setIntegral_eq_integral_of_forall_compl_eq_zero hvan,
      setIntegral_eq_integral_of_forall_compl_eq_zero hvan', key, smul_neg]

private theorem exists_least_nat_density_point {V : Varifold n U} {θ : E → ℝ}
    (hdens : ∀ᵐ x ∂V.weight, HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ)
      (Nat.cast_nonneg n) univ x (ENNReal.ofReal (θ x)))
    (hint : ∀ᵐ x ∂V.weight, ∃ k : ℕ, 1 ≤ k ∧ θ x = k) {ξ : E} (hξ : ξ ∈ V.supportInDomain)
    {r : ℝ} (hr : 0 < r) :
    ∃ (N : ℕ) (x₀ : E), 1 ≤ N ∧ x₀ ∈ ball ξ r ∧
      HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x₀
        (ENNReal.ofReal (N : ℝ)) ∧
      ∀ᵐ x ∂V.weight, x ∈ ball ξ r → (N : ℝ) ≤ θ x := by
  classical
  have hpos : 0 < V.weight (ball ξ r) :=
    (Measure.mem_support_iff_forall ξ).1 hξ.2 _ (ball_mem_nhds ξ hr)
  have hJ : ∃ k : ℕ, 1 ≤ k ∧ ∃ x ∈ ball ξ r, HasDimensionalDensityAt V.weight.toOuterMeasure
      (n : ℝ) (Nat.cast_nonneg n) univ x (ENNReal.ofReal (k : ℝ)) := by
    by_contra hJ
    refine hpos.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hdens, hint] with x hx ⟨k, hk, hxk⟩ hxB
    exact hJ ⟨k, hk, x, hxB, hxk ▸ hx⟩
  obtain ⟨hN, x₀, hx₀, hx₀N⟩ := Nat.find_spec hJ
  refine ⟨Nat.find hJ, x₀, hN, hx₀, hx₀N, ?_⟩
  filter_upwards [hdens, hint] with x hx ⟨k, hk, hxk⟩ hxB
  rw [hxk]
  exact Nat.cast_le.2 (Nat.find_min' hJ ⟨hk, x, hxB, hxk ▸ hx⟩)

end Varifold

namespace Submanifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsEuclideanSubmanifold.isOpen_inter {r : ℕ∞} {S B : Set F}
    (hS : IsEuclideanSubmanifold (E := E) r S) (hB : IsOpen B) :
    IsEuclideanSubmanifold (E := E) r (B ∩ S) := by
  obtain ⟨hr, hS⟩ := hS
  refine ⟨hr, fun y hy => ?_⟩
  obtain ⟨V, W, φ, hyW, hV, hW, hφ, hinj, himg, hprop, hder⟩ := hS y hy.2
  refine ⟨V ∩ φ ⁻¹' B, W ∩ B, φ, ⟨hyW, hy.1⟩, hφ.continuousOn.isOpen_inter_preimage hV hB,
    hW.inter hB, hφ.mono inter_subset_left, hinj.mono inter_subset_left, ?_, ?_,
    fun x hx => hder x hx.1⟩
  · rw [image_inter_preimage, himg]
    ext z
    simp only [mem_inter_iff]
    tauto
  · intro K hK hKWB
    have hKV : V ∩ φ ⁻¹' B ∩ φ ⁻¹' K = V ∩ φ ⁻¹' K := by
      ext x
      simp only [mem_inter_iff, mem_preimage]
      exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, (hKWB hx.2).2⟩, hx.2⟩⟩
    rw [hKV]
    exact hprop K hK fun z hz => (hKWB hz).1

end Submanifold

namespace Allard

variable {n ℓ : ℕ}

private theorem graphChart_injective_contDiffOn_fderiv_injective
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (x₀ : EuclideanSpace ℝ (Fin (n + ℓ)))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω) :
    Function.Injective (fun x => q (finAddEquivProd.symm (x, u x)) + x₀) ∧
      ContDiffOn ℝ 1 (fun x => q (finAddEquivProd.symm (x, u x)) + x₀) Ω ∧
      ∀ x ∈ Ω,
        Function.Injective (fderiv ℝ (fun x => q (finAddEquivProd.symm (x, u x)) + x₀) x) := by
  let A : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ
      (Fin (n + ℓ)) :=
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))).comp
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := ℓ)).symm.toContinuousLinearMap
  have hA : Function.Injective A := q.injective.comp finAddEquivProd.symm.injective
  have hφ : (fun x => q (finAddEquivProd.symm (x, u x)) + x₀) = fun x => A (x, u x) + x₀ := rfl
  rw [hφ]
  refine ⟨fun x x' h => (Prod.ext_iff.mp (hA (add_right_cancel h))).1,
    (A.contDiff.comp_contDiffOn (contDiffOn_id.prodMk hu)).add contDiffOn_const, fun x hx => ?_⟩
  have hux : HasFDerivAt u (fderiv ℝ u x) x :=
    ((hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hφx : HasFDerivAt (fun x => A (x, u x) + x₀)
      (A.comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod (fderiv ℝ u x))) x :=
    (A.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hux)).add_const x₀
  rw [hφx.fderiv]
  exact fun v w h => (Prod.ext_iff.mp (hA h)).1

theorem isEuclideanSubmanifold_ball_inter_of_eq_graphOver
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} (x₀ : EuclideanSpace ℝ (Fin (n + ℓ)))
    {s : ℝ} {S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (hu : ContDiffOn ℝ 1 u (closedBall 0 s))
    (hS : (fun y => y + x₀) ⁻¹' S ∩ closedBall 0 s =
      q '' graphOver u (closedBall 0 s) ∩ closedBall 0 s) :
    IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 1 (ball x₀ s ∩ S) := by
  set φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ)) :=
    fun x => q (finAddEquivProd.symm (x, u x)) + x₀
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x‖ ≤ ‖(finAddEquivProd.symm (x, u x) : EuclideanSpace ℝ (Fin (n + ℓ)))‖ := fun x =>
    norm_le_norm_finAddEquivProd_symm x (u x)
  have hdist : ∀ x : EuclideanSpace ℝ (Fin n),
      dist (φ x) x₀ = ‖(finAddEquivProd.symm (x, u x) : EuclideanSpace ℝ (Fin (n + ℓ)))‖ :=
    fun x => by
      rw [dist_eq_norm]
      change ‖q (finAddEquivProd.symm (x, u x)) + x₀ - x₀‖ = _
      rw [add_sub_cancel_right, q.norm_map]
  have hball : ∀ x : EuclideanSpace ℝ (Fin n), φ x ∈ ball x₀ s →
      x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) s := fun x hx =>
    mem_ball_zero_iff.2 ((hnorm x).trans_lt ((hdist x).symm.trans_lt (mem_ball.1 hx)))
  have hH : ∀ z : EuclideanSpace ℝ (Fin (n + ℓ)), ‖z‖ ≤ s →
      (z + x₀ ∈ S ↔ ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) s,
        q (finAddEquivProd.symm (x, u x)) = z) := by
    intro z hz
    have hz' : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) s := mem_closedBall_zero_iff.2 hz
    constructor
    · intro hzS
      have hzq : z ∈ q '' graphOver u (closedBall 0 s) ∩ closedBall 0 s := by
        rw [← hS]
        exact ⟨hzS, hz'⟩
      obtain ⟨⟨w, ⟨x, hx, rfl⟩, rfl⟩, -⟩ := hzq
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hzS : q (finAddEquivProd.symm (x, u x)) ∈
          (fun y => y + x₀) ⁻¹' S ∩ closedBall 0 s := by
        rw [hS]
        exact ⟨⟨finAddEquivProd.symm (x, u x), ⟨x, hx, rfl⟩, rfl⟩, hz'⟩
      exact hzS.1
  obtain ⟨hinj, hC1, hder⟩ := graphChart_injective_contDiffOn_fderiv_injective
    q u x₀ isOpen_ball (hu.mono ball_subset_closedBall)
  have hcont : ContinuousOn φ (closedBall 0 s) :=
    (q.continuous.comp_continuousOn (finAddEquivProd.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk hu.continuousOn))).add continuousOn_const
  refine ⟨le_rfl, fun y hy => ⟨ball 0 s ∩ φ ⁻¹' ball x₀ s, ball x₀ s, φ, hy.1,
    (hcont.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_ball,
    isOpen_ball, hC1.mono inter_subset_left, hinj.injOn, ?_, ?_, fun x hx => hder x hx.1⟩⟩
  · ext y'
    constructor
    · rintro ⟨x, ⟨hx, hφx⟩, rfl⟩
      refine ⟨hφx, hφx, (hH (q (finAddEquivProd.symm (x, u x))) ?_).2
        ⟨x, ball_subset_closedBall hx, rfl⟩⟩
      rw [q.norm_map, ← hdist]
      exact (mem_ball.1 hφx).le
    · rintro ⟨-, hy', hy'S⟩
      obtain ⟨x, -, hx⟩ := (hH (y' - x₀) (mem_ball_iff_norm.1 hy').le).1
        (by rwa [sub_add_cancel])
      have hφx : φ x = y' := by
        change q (finAddEquivProd.symm (x, u x)) + x₀ = y'
        rw [hx, sub_add_cancel]
      have hφx' : φ x ∈ ball x₀ s := by
        rw [hφx]
        exact hy'
      exact ⟨x, ⟨hball x hφx', hφx'⟩, hφx⟩
  · intro K hK hKW
    have hset : ball 0 s ∩ φ ⁻¹' ball x₀ s ∩ φ ⁻¹' K = closedBall 0 s ∩ φ ⁻¹' K := by
      ext x
      exact ⟨fun hx => ⟨ball_subset_closedBall hx.1.1, hx.2⟩,
        fun hx => ⟨⟨hball x (hKW hx.2), hKW hx.2⟩, hx.2⟩⟩
    rw [hset]
    exact (isCompact_closedBall 0 s).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_closedBall hK.isClosed) inter_subset_left

private theorem exists_allardHypotheses_of_density_one {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {V : Varifold n U} {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ} (hV : V.isVarifoldOf M θ)
    {H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))}
    (hH : V.hasMeanCurvature H) {p : ℝ} (hp : (n : ℝ) < p)
    (hLp : ∀ K, IsCompact K → K ⊆ U → ∫⁻ x in K, ‖H x‖ₑ ^ p ∂V.weight < ⊤)
    (hθ : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M, 1 ≤ θ x)
    (h0U : (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ∈ U)
    (hdens : HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ 0 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ : ℝ, V.allardHypotheses H p δ ρ := by
  have hω := euclideanUnitBallVolume_pos n
  have hpos : ∀ r : ℝ, 0 < r → ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n) ≠ 0 :=
    fun r hr => (ENNReal.ofReal_pos.2 (mul_pos hω (pow_pos hr n))).ne'
  have hdens' := tendsto_measure_closedBall_div_of_hasDimensionalDensityAt hdens
  have hsupp : (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ∈ V.weight.support := by
    by_contra h
    obtain ⟨G, hG, hG0⟩ := Measure.notMem_support_iff_exists.1 h
    obtain ⟨ε, hε, hεG⟩ := nhds_basis_closedBall.mem_iff.1 hG
    have h0 : Tendsto (fun r : ℝ => V.weight (closedBall 0 r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT hε] with r hr
      rw [measure_mono_null ((closedBall_subset_closedBall hr.2).trans hεG) hG0, ENNReal.zero_div]
    exact zero_ne_one (tendsto_nhds_unique h0 hdens')
  obtain ⟨ρ₁, hρ₁, hρ₁U⟩ := nhds_basis_closedBall.mem_iff.1 (V.isOpen_domain.mem_nhds h0U)
  have hA := hLp _ (isCompact_closedBall 0 ρ₁) hρ₁U
  have hmass : ∀ᶠ r in 𝓝[>] (0 : ℝ), V.weight (closedBall 0 r) ≤
      ENNReal.ofReal ((1 + δ) * (euclideanUnitBallVolume n * r ^ n)) := by
    have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal (1 + δ) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      linarith
    filter_upwards [hdens'.eventually_lt_const h1, self_mem_nhdsWithin] with r hr hr0
    rw [ENNReal.ofReal_mul (by linarith)]
    exact (ENNReal.div_le_iff (hpos r hr0) ENNReal.ofReal_ne_top).1 hr.le
  have hlp : ∀ᶠ r in 𝓝[>] (0 : ℝ), V.scaledLpNorm H p 0 r ≤ ENNReal.ofReal δ := by
    have hpn : 0 < p - n := sub_pos.2 hp
    have hp0 : 0 < 1 / p := one_div_pos.2 ((Nat.cast_nonneg n).trans_lt hp)
    have h1 : Tendsto (fun r : ℝ => r ^ (p - n)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (p - n) (Or.inr hpn.le)).tendsto
      rw [Real.zero_rpow hpn.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hA.ne)
    rw [ENNReal.ofReal_zero, zero_mul] at h2
    have h3 : Tendsto (fun r : ℝ => (ENNReal.ofReal (r ^ (p - n)) *
        ∫⁻ x in closedBall 0 ρ₁, ‖H x‖ₑ ^ p ∂V.weight) ^ (1 / p)) (𝓝[>] 0) (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp h2
      rwa [ENNReal.zero_rpow_of_pos hp0] at this
    filter_upwards [h3.eventually_lt_const (ENNReal.ofReal_pos.2 hδ), Ioc_mem_nhdsGT hρ₁]
      with r hr hrρ
    refine le_trans ?_ hr.le
    rw [Varifold.scaledLpNorm, ENNReal.ofReal_rpow_of_pos hrρ.1]
    gcongr
    exact hrρ.2
  obtain ⟨ρ, ⟨hρmass, hρlp⟩, hρ0, hρρ₁⟩ := ((hmass.and hlp).and (Ioc_mem_nhdsGT hρ₁)).exists
  exact ⟨ρ, hρ0, hH, ⟨M, θ, hV, hθ⟩, ⟨h0U, hsupp⟩,
    (closedBall_subset_closedBall hρρ₁).trans hρ₁U, hρmass, hρlp⟩

theorem mem_regularSet_of_density_one_of_allard {p : ℝ} (hp : (n : ℝ) < p)
    (hAllard : ∃ δ₀ γ : ℝ, 0 < δ₀ ∧ 0 < γ ∧
      ∀ (U' : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (W : Varifold n U')
        (H' : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (ρ : ℝ),
        W.allardHypotheses H' p δ₀ ρ →
        ∃ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
          (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)),
          ContDiffOn ℝ 1 u (closedBall 0 (γ * ρ)) ∧
          W.supportInDomain ∩ closedBall 0 (γ * ρ) =
            q '' graphOver u (closedBall 0 (γ * ρ)) ∩ closedBall 0 (γ * ρ))
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {V : Varifold n U}
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hV : V.isVarifoldOf M θ)
    {H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))}
    (hH : V.hasMeanCurvature H)
    (hLp : ∀ K, IsCompact K → K ⊆ U → ∫⁻ x in K, ‖H x‖ₑ ^ p ∂V.weight < ⊤)
    (hθ : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M, 1 ≤ θ x)
    {x₀ : EuclideanSpace ℝ (Fin (n + ℓ))} (hx₀ : x₀ ∈ U)
    (hdens : HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ
      x₀ 1) :
    x₀ ∈ V.regularSet := by
  obtain ⟨δ₀, γ, hδ₀, hγ, hallard⟩ := hAllard
  have hW := hV.translate (-x₀)
  have hWH := hH.translate (-x₀)
  have he : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin (n + ℓ)) => y + -x₀) :=
    measurableEmbedding_addRight (-x₀)
  have hWLp : ∀ K, IsCompact K → K ⊆ (fun y => y + -x₀) '' U →
      ∫⁻ x in K, ‖H (x - -x₀)‖ₑ ^ p ∂(V.translate (-x₀)).weight < ⊤ := by
    intro K hK hKU
    rw [translate_weight, he.restrict_map, he.lintegral_map]
    simp only [add_sub_cancel_right]
    refine hLp _ ((Homeomorph.addRight (-x₀)).isCompact_preimage.2 hK) fun y hy => ?_
    obtain ⟨z, hz, hzy⟩ := hKU hy
    rwa [add_left_injective (-x₀) hzy] at hz
  have hWθ : ∀ᵐ y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
      ((fun y => y + -x₀) '' M), 1 ≤ θ (y - -x₀) := by
    have hτ : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin (n + ℓ)) => y + x₀) μHE[n] μHE[n] :=
      (IsometryEquiv.addRight x₀).measurePreserving_euclideanHausdorffMeasure n
    have hτe : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin (n + ℓ)) => y + x₀) :=
      measurableEmbedding_addRight x₀
    rw [image_add_right, neg_neg]
    rw [← (hτ.restrict_preimage_emb hτe M).map_eq, hτe.ae_map_iff] at hθ
    filter_upwards [hθ] with y hy
    rwa [sub_neg_eq_add]
  have h0U' : (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ∈ (fun y => y + -x₀) '' U :=
    ⟨x₀, hx₀, add_neg_cancel x₀⟩
  have hball : ∀ r : ℝ,
      (V.translate (-x₀)).weight (closedBall 0 r) = V.weight (closedBall x₀ r) := by
    intro r
    rw [translate_weight, he.map_apply]
    congr 1
    ext y
    simp [dist_eq_norm, ← sub_eq_add_neg]
  have hWdens : HasDimensionalDensityAt (V.translate (-x₀)).weight.toOuterMeasure (n : ℝ)
      (Nat.cast_nonneg n) univ 0 1 := by
    refine hasDimensionalDensityAt_of_tendsto_measure_closedBall_div ?_
    simpa only [hball] using tendsto_measure_closedBall_div_of_hasDimensionalDensityAt hdens
  obtain ⟨ρ, hρ⟩ := exists_allardHypotheses_of_density_one hW hWH hp hWLp hWθ h0U' hWdens hδ₀
  obtain ⟨q, u, hu, hgraph⟩ := hallard _ _ _ ρ hρ
  have hρ0 : 0 < ρ := hρ.1
  have h0W : (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ∈ (V.translate (-x₀)).supportInDomain :=
    hρ.2.2.2.1
  rw [translate_supportInDomain] at hgraph h0W
  obtain ⟨y, hy, hy0⟩ := h0W
  have hyx : y = x₀ := by
    rw [← sub_eq_zero, sub_eq_add_neg]
    exact hy0
  subst hyx
  refine ⟨hy, γ * ρ, mul_pos hγ hρ0, ?_⟩
  rw [image_add_right, neg_neg] at hgraph
  exact isEuclideanSubmanifold_ball_inter_of_eq_graphOver q _ hu hgraph

theorem regularSet_inter_ball_nonempty_of_allard (hn : 1 ≤ n) {p : ℝ} (hp : (n : ℝ) < p)
    (hAllard : ∃ δ₀ γ : ℝ, 0 < δ₀ ∧ 0 < γ ∧
      ∀ (U' : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (W : Varifold n U')
        (H' : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (ρ : ℝ),
        W.allardHypotheses H' p δ₀ ρ →
        ∃ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
          (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)),
          ContDiffOn ℝ 1 u (closedBall 0 (γ * ρ)) ∧
          W.supportInDomain ∩ closedBall 0 (γ * ρ) =
            q '' graphOver u (closedBall 0 (γ * ρ)) ∩ closedBall 0 (γ * ρ))
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {V : Varifold n U}
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hV : V.isVarifoldOf M θ)
    {H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))}
    (hH : V.hasMeanCurvature H)
    (hLp : ∀ K, IsCompact K → K ⊆ U → ∫⁻ x in K, ‖H x‖ₑ ^ p ∂V.weight < ⊤)
    (hint : ∀ᵐ x ∂V.weight, x ∈ V.supportInDomain → ∃ k : ℕ, 1 ≤ k ∧ θ x = k)
    {ξ : EuclideanSpace ℝ (Fin (n + ℓ))} (hξ : ξ ∈ V.supportInDomain) {r : ℝ} (hr : 0 < r) :
    (V.regularSet ∩ ball ξ r).Nonempty := by
  have hM_ae : ∀ᵐ x ∂V.weight, x ∈ M := hV.ae_of_ae_restrict (ae_restrict_mem₀ hV.2.1.2.1)
  have hspt_ae : ∀ᵐ x ∂V.weight, x ∈ V.supportInDomain := by
    filter_upwards [hM_ae, Measure.support_mem_ae (μ := V.weight)] with x hxM hx
    exact ⟨hV.2.1.1 hxM, hx⟩
  have hI : ∀ᵐ x ∂V.weight, ∃ k : ℕ, 1 ≤ k ∧ θ x = k := by
    filter_upwards [hint, hspt_ae] with x hx hxV using hx hxV
  have hdens : ∀ᵐ x ∂V.weight, HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ)
      (Nat.cast_nonneg n) univ x (ENNReal.ofReal (θ x)) :=
    hV.ae_of_ae_restrict (hV.ae_hasDimensionalDensityAt (by omega))
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.1 V.isOpen_domain ξ hξ.1
  obtain ⟨r', hr', hr'r, hBU⟩ : ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ ball ξ r' ⊆ U :=
    ⟨min r r₀, lt_min hr hr₀, min_le_left _ _, (ball_subset_ball (min_le_right _ _)).trans hr₀U⟩
  obtain ⟨N, x₀, hN, hx₀, hx₀N, hNθ⟩ := exists_least_nat_density_point hdens hI hξ hr'
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨W, hWV, hWweight, hWsupp, hWH⟩ :=
    exists_restrict_smul hV isOpen_ball hBU (one_div_pos.2 hN₀)
  have hWθ : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ ball ξ r'),
      1 ≤ 1 / (N : ℝ) * θ x := by
    have hac : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M ≪ V.weight := by
      rw [hV.weight_eq]
      exact withDensity_absolutelyContinuous' hV.2.1.2.2.2.1.ennreal_ofReal
        ((ae_restrict_mem₀ hV.2.1.2.1).mono fun x hx =>
          (ENNReal.ofReal_pos.mpr (hV.2.1.2.2.1 x hx)).ne')
    have h : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
        (M ∩ ball ξ r'), x ∈ ball ξ r' → (N : ℝ) ≤ θ x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hac.ae_le hNθ)
    filter_upwards [h, ae_restrict_mem₀ (hV.2.1.2.1.inter measurableSet_ball.nullMeasurableSet)]
      with x hx hxB
    rw [one_div_mul_eq_div, one_le_div₀ hN₀]
    exact hx hxB.2
  have hWLp : ∀ K, IsCompact K → K ⊆ ball ξ r' → ∫⁻ x in K, ‖H x‖ₑ ^ p ∂W.weight < ⊤ := by
    intro K hK hKB
    rw [hWweight, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt
      (lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self) le_rfl)
      (hLp K hK (hKB.trans hBU)))
  obtain ⟨d, hd, hdB⟩ := Metric.isOpen_iff.1 isOpen_ball x₀ hx₀
  have hWdens : HasDimensionalDensityAt W.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ
      x₀ 1 := by
    have hc : ENNReal.ofReal (1 / (N : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hlim := ENNReal.Tendsto.const_mul
      (tendsto_measure_closedBall_div_of_hasDimensionalDensityAt hx₀N) (Or.inr hc)
    rw [← ENNReal.ofReal_mul (one_div_pos.2 hN₀).le, one_div_mul_cancel hN₀.ne',
      ENNReal.ofReal_one] at hlim
    refine hasDimensionalDensityAt_of_tendsto_measure_closedBall_div (hlim.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hd] with s hs
    rw [hWweight, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_closedBall,
      inter_eq_left.2 ((closedBall_subset_ball hs.2).trans hdB), mul_div_assoc]
  obtain ⟨hx₀W, ρ, hρ, hC1⟩ :=
    mem_regularSet_of_density_one_of_allard hp hAllard hWV (hWH H hH) hWLp hWθ hx₀ hWdens
  rw [hWsupp] at hx₀W hC1
  refine ⟨x₀, ⟨hx₀W.2, min ρ d, lt_min hρ hd, ?_⟩, ball_subset_ball hr'r hx₀⟩
  have hball : ball x₀ (min ρ d) ∩ V.supportInDomain =
      ball x₀ (min ρ d) ∩ (ball x₀ ρ ∩ (ball ξ r' ∩ V.supportInDomain)) := by
    ext y
    constructor
    · rintro ⟨hy, hyV⟩
      exact ⟨hy, ball_subset_ball (min_le_left _ _) hy,
        hdB (ball_subset_ball (min_le_right _ _) hy), hyV⟩
    · rintro ⟨hy, -, -, hyV⟩
      exact ⟨hy, hyV⟩
  rw [hball]
  exact hC1.isOpen_inter isOpen_ball

end Allard

end DifferentialGeometry.Analysis.GeometricMeasure

end RegularPointsDense

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Allard

open Varifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

private theorem setLIntegral_map_embedding {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (e : α → β) (he : MeasurableEmbedding e) (μ : Measure α)
    (s : Set β) (hs : MeasurableSet s) (F : β → ℝ≥0∞) :
    ∫⁻ y in s, F y ∂(μ.map e) = ∫⁻ x in e ⁻¹' s, F (e x) ∂μ := by
  rw [show ∫⁻ y in s, F y ∂(μ.map e) = ∫⁻ y, F y ∂((μ.map e).restrict s) from rfl]
  rw [Measure.restrict_map he.measurable hs]
  exact he.lintegral_map F

theorem translate_tiltExcess_and_scaledLpNorm {n ℓ : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (V : Varifold n U) (ξ : EuclideanSpace ℝ (Fin (n + ℓ))) :
    (V.translate (-ξ)).weight = V.weight.map (fun y => y + -ξ) ∧
    (V.translate (-ξ)).supportInDomain = (fun y => y + -ξ) '' V.supportInDomain ∧
    (∀ H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)),
      V.hasMeanCurvature H →
        (V.translate (-ξ)).hasMeanCurvature (fun y => H (y + ξ))) ∧
    (∀ (z : EuclideanSpace ℝ (Fin (n + ℓ))) (s : ℝ)
      (T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))),
      (V.translate (-ξ)).tiltExcess z s T = V.tiltExcess (z + ξ) s T) ∧
    (∀ (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
      (p : ℝ) (z : EuclideanSpace ℝ (Fin (n + ℓ))) (s : ℝ),
      (V.translate (-ξ)).scaledLpNorm (fun y => H (y + ξ)) p z s =
        V.scaledLpNorm H p (z + ξ) s) := by
  refine ⟨translate_weight V (-ξ), translate_supportInDomain V (-ξ), ?_, ?_, ?_⟩
  · intro H hH
    simpa only [sub_neg_eq_add, add_comm] using hH.translate (-ξ)
  · intro z s T
    unfold Varifold.tiltExcess
    rw [show (V.translate (-ξ)).toMeasure =
        V.toMeasure.map (translatePointMap (n := n) (-ξ)) from rfl]
    let F : EuclideanSpace ℝ (Fin (n + ℓ)) ×
        Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))) → ℝ≥0∞ := fun w =>
      ENNReal.ofReal ((w.2.starProjection - T.starProjection).hilbertSchmidtInner
        (w.2.starProjection - T.starProjection))
    let g := translatePointMap (n := n) (-ξ)
    have he : MeasurableEmbedding g :=
      (measurableEmbedding_addRight (-ξ)).prodMap MeasurableEmbedding.id
    have hpre : g ⁻¹' (closedBall z s ×ˢ (univ : Set (Grassmannian n
        (EuclideanSpace ℝ (Fin (n + ℓ)))))) =
        closedBall (z + ξ) s ×ˢ (univ : Set (Grassmannian n
          (EuclideanSpace ℝ (Fin (n + ℓ))))) := by
      ext y
      simp only [g, translatePointMap, mem_preimage, mem_prod, mem_univ, and_true]
      rw [mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm]
      abel_nf
    have hInt := setLIntegral_map_embedding g he V.toMeasure
      (closedBall z s ×ˢ (univ : Set (Grassmannian n
        (EuclideanSpace ℝ (Fin (n + ℓ)))))) (measurableSet_closedBall.prod MeasurableSet.univ) F
    rw [hInt, hpre]
    congr 1
  · intro H p z s
    unfold Varifold.scaledLpNorm
    rw [translate_weight V (-ξ)]
    let F : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞ := fun x => ‖H x‖ₑ ^ p
    let g : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)) :=
      fun y => y + -ξ
    have he : MeasurableEmbedding g := measurableEmbedding_addRight (-ξ)
    have hpre : g ⁻¹' closedBall z s = closedBall (z + ξ) s := by
      ext y
      simp only [g, mem_preimage, mem_closedBall, dist_eq_norm]
      abel_nf
    have hInt := setLIntegral_map_embedding g he V.weight (closedBall z s)
      measurableSet_closedBall (fun x => ‖(fun y => H (y + ξ)) x‖ₑ ^ p)
    rw [hInt, hpre]
    congr 2
    exact setLIntegral_congr_fun (μ := V.weight) measurableSet_closedBall fun x _ => by
      simp only [g]
      have hx : x + -ξ + ξ = x := by abel_nf
      rw [hx]

private theorem scaledLpNorm_le_of_subset {n ℓ : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (V : Varifold n U)
    (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) {p : ℝ}
    {z w : EuclideanSpace ℝ (Fin (n + ℓ))} {s t : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hst : s ≤ t) (hsub : closedBall z s ⊆ closedBall w t) :
    V.scaledLpNorm H p z s ≤
      ENNReal.ofReal ((s / t) ^ ((p - n) / p)) * V.scaledLpNorm H p w t := by
  have ht : 0 < t := hs.trans_le hst
  have hst' : 0 ≤ s / t := (div_pos hs ht).le
  have hI : ∫⁻ x in closedBall z s, ‖H x‖ₑ ^ p ∂V.weight
      ≤ ∫⁻ x in closedBall w t, ‖H x‖ₑ ^ p ∂V.weight :=
    lintegral_mono_set hsub
  have hsplit : ENNReal.ofReal (s ^ (p - n))
      = ENNReal.ofReal ((s / t) ^ (p - n)) * ENNReal.ofReal (t ^ (p - n)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hst' _), Real.div_rpow hs.le ht.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne']
  have hp' : 0 ≤ 1 / p := (one_div_pos.mpr hp).le
  unfold Varifold.scaledLpNorm
  rw [ENNReal.ofReal_rpow_of_pos hs, ENNReal.ofReal_rpow_of_pos ht]
  calc (ENNReal.ofReal (s ^ (p - n)) * ∫⁻ x in closedBall z s, ‖H x‖ₑ ^ p ∂V.weight) ^ (1 / p)
      ≤ (ENNReal.ofReal ((s / t) ^ (p - n)) * (ENNReal.ofReal (t ^ (p - n))
          * ∫⁻ x in closedBall w t, ‖H x‖ₑ ^ p ∂V.weight)) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow ?_ hp'
        rw [hsplit, mul_assoc]
        gcongr
    _ = ENNReal.ofReal ((s / t) ^ (p - n)) ^ (1 / p) * (ENNReal.ofReal (t ^ (p - n))
          * ∫⁻ x in closedBall w t, ‖H x‖ₑ ^ p ∂V.weight) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ hp'
    _ = ENNReal.ofReal ((s / t) ^ ((p - n) / p)) * (ENNReal.ofReal (t ^ (p - n))
          * ∫⁻ x in closedBall w t, ‖H x‖ₑ ^ p ∂V.weight) ^ (1 / p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hst' _) hp', ← Real.rpow_mul hst',
          mul_one_div]

theorem tilt_excess_decay {n ℓ : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ η δ₀ : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
      ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (_hU : IsOpen U)
        (V : Varifold n U)
        (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
        (δ ρ : ℝ), 0 < δ → δ ≤ δ₀ → V.allardHypotheses H p δ ρ →
        ∀ σ : ℝ, 0 < σ → σ ≤ δ * ρ / 2 →
        ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ * ρ),
        ∀ T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
        ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
          V.tiltExcessStar H p δ ξ (η * σ) S ≤
            ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) *
              V.tiltExcessStar H p δ ξ σ T := by
  have hp0 : 0 < p := (Nat.cast_nonneg n).trans_lt hp
  have hp1 : (0 : ℝ) ≤ 1 / p := one_div_nonneg.2 hp0.le
  obtain ⟨C, hC, hdecay⟩ := tiltExcess_decay_at_origin (ℓ := ℓ) hn hp
  obtain ⟨C₀, δP, hC₀, hδP, hδP8, hC₀δP, hdens⟩ :=
    density_and_multiplicity_bounds_of_allardHypotheses ℓ hn hp
  let CP : ℝ := max C₀ 1
  have hCP1 : 1 ≤ CP := le_max_right _ _
  have hCPC : C₀ ≤ CP := le_max_left _ _
  have hCP0 : 0 < CP := one_pos.trans_le hCP1
  have hCPδP : CP * δP ≤ 1 / 2 := by
    rw [show CP * δP = max (C₀ * δP) δP by
      dsimp [CP]
      rw [max_mul_of_nonneg _ _ hδP.le, one_mul]]
    exact max_le hC₀δP (by linarith)
  set e : ℝ := 2 * ((n : ℝ) / p) with he_def
  have he : 0 < e := mul_pos two_pos (div_pos (Nat.cast_pos.2 hn) hp0)
  set η : ℝ := min (1 / 128) (C⁻¹ ^ e⁻¹) with hη_def
  have hη0 : 0 < η := lt_min (by norm_num) (Real.rpow_pos_of_pos (inv_pos.2 hC) _)
  have hη128 : η ≤ 1 / 128 := min_le_left _ _
  have hη1 : η ≤ 1 := hη128.trans (by norm_num)
  have hCη : C * η ^ 2 ≤ η ^ (2 * (1 - (n : ℝ) / p)) := by
    have hηe : η ^ e ≤ C⁻¹ :=
      (Real.rpow_le_rpow hη0.le (min_le_right _ _) he.le).trans_eq
        (Real.rpow_inv_rpow (inv_nonneg.2 hC.le) he.ne')
    have hsplit : η ^ (2 * (1 - (n : ℝ) / p)) = η ^ 2 / η ^ e := by
      rw [show 2 * (1 - (n : ℝ) / p) = 2 - e by rw [he_def]; ring, Real.rpow_sub hη0,
        Real.rpow_two]
    rw [hsplit, le_div_iff₀ (Real.rpow_pos_of_pos hη0 e)]
    calc C * η ^ 2 * η ^ e = η ^ 2 * (C * η ^ e) := by ring
      _ ≤ η ^ 2 * (C * C⁻¹) := by gcongr
      _ = η ^ 2 := by rw [mul_inv_cancel₀ hC.ne', mul_one]
  obtain ⟨δ₁, hδ₁, hdec₁⟩ := hdecay η hη0 hη128
  refine ⟨η, min δP (δ₁ / CP), hη0, hη128.trans (by norm_num), lt_min hδP (div_pos hδ₁ hCP0),
    (min_le_left _ _).trans (hδP8.trans (by norm_num)), ?_⟩
  intro U hU V H δ ρ hδ hδδ₀ hA σ hσ hσδρ ξ hξ T
  obtain ⟨hρ, hGMC, ⟨M, θ, hVM, hθ1M⟩, h0spt, hballU, -, hLpV⟩ := id hA
  have hδP' : δ ≤ δP := hδδ₀.trans (min_le_left _ _)
  have hδ'' : CP * δ ≤ δ₁ := (le_div_iff₀' hCP0).1 (hδδ₀.trans (min_le_right _ _))
  have hδle : δ ≤ CP * δ := le_mul_of_one_le_left hδ.le hCP1
  have hδρ : 0 ≤ δ * ρ := mul_nonneg hδ.le hρ.le
  have hξn : ‖ξ‖ ≤ δ * ρ := mem_closedBall_zero_iff.1 hξ.2
  have hδρ8 : δ * ρ ≤ ρ / 8 := by
    have := mul_le_mul_of_nonneg_right (hδP'.trans hδP8) hρ.le
    linarith
  obtain ⟨ρ'', hρ''0, hρ''2, hσ''⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ρ / 2 ∧ CP * δ * r = σ := by
    have hCPδ : 0 < CP * δ := mul_pos hCP0 hδ
    refine ⟨σ / (CP * δ), div_pos hσ hCPδ, ?_, mul_div_cancel₀ σ hCPδ.ne'⟩
    rw [div_le_iff₀ hCPδ]
    nlinarith [mul_nonneg (sub_nonneg.2 hCP1) hδρ]
  let W : Varifold n ((fun y => y + -ξ) '' U) := V.translate (-ξ)
  let HW : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)) :=
    fun y => H (y + ξ)
  obtain ⟨hWtr, hSupptr, hMeantr, hTilttr, hLptr⟩ :=
    translate_tiltExcess_and_scaledLpNorm V ξ
  have hWH : W.hasMeanCurvature HW := by
    change (V.translate (-ξ)).hasMeanCurvature (fun y => H (y + ξ))
    simpa only [sub_neg_eq_add, add_comm] using hGMC.translate (-ξ)
  have hVW : W.isVarifoldOf ((fun y => y + -ξ) '' M) (fun y => θ (y + ξ)) := by
    change (V.translate (-ξ)).isVarifoldOf ((fun y => y + -ξ) '' M) (fun y => θ (y + ξ))
    simpa only [sub_neg_eq_add] using hVM.translate (-ξ)
  have hθ1V : ∀ᵐ x ∂V.weight, 1 ≤ θ x := hVM.ae_of_ae_restrict hθ1M
  have hθ1W : ∀ᵐ y ∂W.weight, 1 ≤ θ (y + ξ) := by
    rw [show W.weight = V.weight.map (fun y => y + -ξ) from translate_weight V (-ξ)]
    refine (measurableEmbedding_addRight (-ξ)).ae_map_iff.2 ?_
    filter_upwards [hθ1V] with x hx
    have hx' : x + -ξ + ξ = x := by abel_nf
    simpa [hx'] using hx
  have hθ1M' : ∀ᵐ y ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
      ((fun y => y + -ξ) '' M)), 1 ≤ θ (y + ξ) := by
    have hq := hθ1W
    rw [hVW.weight_eq] at hq
    have hd : AEMeasurable (fun y => ENNReal.ofReal (θ (y + ξ)))
        ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
          ((fun y => y + -ξ) '' M)) :=
      hVW.2.1.2.2.2.1.ennreal_ofReal
    have hne : ∀ᵐ y ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
        ((fun y => y + -ξ) '' M)), ENNReal.ofReal (θ (y + ξ)) ≠ 0 := by
      filter_upwards [ae_restrict_mem₀ hVW.2.1.2.1] with y hy
      exact ENNReal.ofReal_ne_zero_iff.mpr (hVW.2.1.2.2.1 y hy)
    exact (withDensity_absolutelyContinuous' hd hne).ae_le hq
  have h0W : (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ∈ W.supportInDomain := by
    rw [show W.supportInDomain = (fun y => y + -ξ) '' V.supportInDomain from
      translate_supportInDomain V (-ξ)]
    exact ⟨ξ, hξ.1, by simp⟩
  have hUW : closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ρ'' ⊆
      (fun y => y + -ξ) '' U := by
    intro y hy
    refine ⟨y + ξ, hballU (mem_closedBall_zero_iff.2 ?_), by abel_nf⟩
    calc ‖y + ξ‖ ≤ ‖y‖ + ‖ξ‖ := norm_add_le _ _
      _ ≤ ρ'' + δ * ρ := add_le_add (mem_closedBall_zero_iff.1 hy) hξn
      _ ≤ ρ := by
        have hξ8 : ‖ξ‖ ≤ ρ / 8 := hξn.trans hδρ8
        linarith
  have hmassW : W.weight (closedBall 0 ρ'') ≤
      ENNReal.ofReal ((1 + CP * δ) * (euclideanUnitBallVolume n * ρ'' ^ n)) := by
    rw [show W.weight = V.weight.map (fun y => y + -ξ) from translate_weight V (-ξ)]
    rw [show (V.weight.map (fun y => y + -ξ)) (closedBall 0 ρ'') =
      V.weight ((fun y => y + -ξ) ⁻¹' closedBall 0 ρ'') from
        Measure.map_apply (measurable_add_const (-ξ)) measurableSet_closedBall]
    have hpre : (fun y : EuclideanSpace ℝ (Fin (n + ℓ)) => y + -ξ) ⁻¹' closedBall 0 ρ'' =
        closedBall ξ ρ'' := by
      ext y
      simp only [mem_preimage, mem_closedBall, dist_eq_norm, sub_eq_add_neg]
      abel_nf
    rw [hpre]
    refine (hdens U V H δ ρ hδ hδP' hA).1 ξ (by linarith) ρ'' hρ''0 hρ''2 |>.trans ?_
    gcongr
    exact mul_nonneg (euclideanUnitBallVolume_pos n).le (pow_nonneg hρ''0.le _)
  have hLpW : W.scaledLpNorm HW p 0 ρ'' ≤ ENNReal.ofReal (CP * δ) := by
    have htrans : W.scaledLpNorm HW p 0 ρ'' = V.scaledLpNorm H p ξ ρ'' := by
      change (V.translate (-ξ)).scaledLpNorm (fun y => H (y + ξ)) p 0 ρ'' =
        V.scaledLpNorm H p ξ ρ''
      simpa using (translate_tiltExcess_and_scaledLpNorm V ξ).2.2.2.2 H p 0 ρ''
    rw [htrans]
    have hmono : V.scaledLpNorm H p ξ ρ'' ≤ V.scaledLpNorm H p 0 ρ := by
      have hρ''ρ : ρ'' ≤ ρ := by linarith
      unfold Varifold.scaledLpNorm
      refine ENNReal.rpow_le_rpow (mul_le_mul' ?_ ?_) hp1
      · exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hρ''ρ)
          (sub_nonneg.2 hp.le)
      · exact lintegral_mono_set (closedBall_subset_closedBall' (by
          rw [dist_zero_right]; linarith))
    exact hmono.trans (hLpV.trans (ENNReal.ofReal_le_ofReal hδle))
  have hA' : W.allardHypotheses HW p (CP * δ) ρ'' := by
    refine ⟨hρ''0, hWH, ⟨_, _, hVW, hθ1M'⟩, h0W, hUW, hmassW, hLpW⟩
  have hex := hdec₁ ((fun y => y + -ξ) '' U) W HW (CP * δ) ρ'' (mul_pos hCP0 hδ) hδ'' hA' T
  let S := Classical.choose hex
  have hdec := Classical.choose_spec hex
  have hdec' : W.tiltExcess 0 (η * σ) S ≤ ENNReal.ofReal (C * η ^ 2) *
      W.tiltExcessStar HW p (CP * δ) 0 σ T := by
    have harg : η * σ = η * (CP * δ * ρ'') := congrArg (fun r => η * r) hσ''.symm
    have hstar_eq : W.tiltExcessStar HW p (CP * δ) 0 (CP * δ * ρ'') T =
        W.tiltExcessStar HW p (CP * δ) 0 σ T :=
      congrArg (fun r => W.tiltExcessStar HW p (CP * δ) 0 r T) hσ''
    calc
      W.tiltExcess 0 (η * σ) S =
          W.tiltExcess 0 (η * (CP * δ * ρ'')) S :=
        congrArg (fun r => W.tiltExcess 0 r S) harg
      _ ≤ ENNReal.ofReal (C * η ^ 2) *
          W.tiltExcessStar HW p (CP * δ) 0 (CP * δ * ρ'') T := hdec
      _ = ENNReal.ofReal (C * η ^ 2) *
          W.tiltExcessStar HW p (CP * δ) 0 σ T :=
        congrArg (fun X => ENNReal.ofReal (C * η ^ 2) * X) hstar_eq
  have htransTilt : W.tiltExcess 0 σ T = V.tiltExcess ξ σ T := by
    change (V.translate (-ξ)).tiltExcess 0 σ T = V.tiltExcess ξ σ T
    simpa [W] using hTilttr 0 σ T
  have htransLp : W.scaledLpNorm HW p 0 σ = V.scaledLpNorm H p ξ σ := by
    change (V.translate (-ξ)).scaledLpNorm (fun y => H (y + ξ)) p 0 σ =
      V.scaledLpNorm H p ξ σ
    simpa [W, HW] using hLptr H p 0 σ
  have hstar : W.tiltExcessStar HW p (CP * δ) 0 σ T ≤ V.tiltExcessStar H p δ ξ σ T := by
    unfold Varifold.tiltExcessStar
    rw [htransTilt, htransLp]
    refine max_le_max le_rfl ?_
    gcongr
  have hsubη : closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (η * σ) ⊆
      closedBall 0 σ :=
    closedBall_subset_closedBall (mul_le_of_le_one_left hσ.le hη1)
  have hKscale : W.scaledLpNorm HW p 0 (η * σ) ≤
      ENNReal.ofReal (η ^ (1 - (n : ℝ) / p)) * W.scaledLpNorm HW p 0 σ := by
    have h := scaledLpNorm_le_of_subset W HW (z := 0) (w := 0) hp0 (mul_pos hη0 hσ)
      (mul_le_of_le_one_left hσ.le hη1) hsubη
    have hratio : ((η * σ) / σ) ^ ((p - n) / p) = η ^ (1 - (n : ℝ) / p) := by
      rw [mul_div_cancel_right₀ _ hσ.ne']
      congr 1
      field_simp
    rwa [hratio] at h
  have htransLpArg : W.scaledLpNorm HW p 0 (η * σ) = V.scaledLpNorm H p ξ (η * σ) := by
    change (V.translate (-ξ)).scaledLpNorm (fun y => H (y + ξ)) p 0 (η * σ) =
      V.scaledLpNorm H p ξ (η * σ)
    simpa [W, HW] using hLptr H p 0 (η * σ)
  have hexp : (η ^ (1 - (n : ℝ) / p)) ^ 2 =
      η ^ (2 * (1 - (n : ℝ) / p)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη0.le]
    ring_nf
  have hKsq : W.scaledLpNorm HW p 0 (η * σ) ^ 2 ≤
      ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) *
        W.scaledLpNorm HW p 0 σ ^ 2 := by
    calc W.scaledLpNorm HW p 0 (η * σ) ^ 2
        ≤ (ENNReal.ofReal (η ^ (1 - (n : ℝ) / p)) *
            W.scaledLpNorm HW p 0 σ) ^ 2 := by gcongr
      _ = ENNReal.ofReal ((η ^ (1 - (n : ℝ) / p)) ^ 2) *
            W.scaledLpNorm HW p 0 σ ^ 2 := by
          rw [mul_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg hη0.le _) 2]
      _ = ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) *
            W.scaledLpNorm HW p 0 σ ^ 2 := by
          rw [hexp]
  refine ⟨S, max_le ?_ ?_⟩
  · have hback : V.tiltExcess ξ (η * σ) S = W.tiltExcess 0 (η * σ) S := by
      simpa [W] using (hTilttr 0 (η * σ) S).symm
    calc V.tiltExcess ξ (η * σ) S = W.tiltExcess 0 (η * σ) S := hback
      _ ≤ ENNReal.ofReal (C * η ^ 2) * W.tiltExcessStar HW p (CP * δ) 0 σ T := hdec'
      _ ≤ ENNReal.ofReal (C * η ^ 2) * V.tiltExcessStar H p δ ξ σ T := by
          gcongr
      _ ≤ ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) *
            V.tiltExcessStar H p δ ξ σ T := by
          gcongr
  · calc (ENNReal.ofReal δ)⁻¹ * V.scaledLpNorm H p ξ (η * σ) ^ 2
        = (ENNReal.ofReal δ)⁻¹ * W.scaledLpNorm HW p 0 (η * σ) ^ 2 := by
          rw [← htransLpArg]
      _ ≤ (ENNReal.ofReal δ)⁻¹ *
            (ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) *
              W.scaledLpNorm HW p 0 σ ^ 2) := by
          gcongr
      _ = ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) *
            ((ENNReal.ofReal δ)⁻¹ * V.scaledLpNorm H p ξ σ ^ 2) := by
          rw [htransLp]
          ring
      _ ≤ ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) *
            V.tiltExcessStar H p δ ξ σ T := by
          gcongr
          exact le_max_right _ _

end DifferentialGeometry.Analysis.GeometricMeasure.Allard

end
