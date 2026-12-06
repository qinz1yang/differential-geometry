/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Density.HausdorffComparison
public import DifferentialGeometry.Analysis.GeometricMeasure.FinitePerimeter.BlowupHalfspace
public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.AreaNormalization
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.ApproximateTangent
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.TangentGraphCover
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

public section

open Filter MeasureTheory Module Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.FinitePerimeter

open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
open DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation

private theorem setIntegral_halfSpace_fderiv_eq_neg_setIntegral_orthogonal : ∀ (n : ℕ) (e : EuclideanSpace ℝ (Fin (n + 1))) (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), ‖e‖ = 1 → ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ y in {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 < inner ℝ y e}, fderiv ℝ φ y e = -∫ y in ((Submodule.span ℝ {e})ᗮ : Set (EuclideanSpace ℝ (Fin (n + 1)))), φ y ∂μHE[n] := by
  intro n e φ he hφ hφc
  set L : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := Submodule.span ℝ {e}
  set H : Set (EuclideanSpace ℝ (Fin (n + 1))) := {y | 0 < inner ℝ y e}
  set ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ fderiv ℝ φ y e
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hfinP : finrank ℝ Lᗮ = n := Submodule.finrank_orthogonal_span_singleton he0
  have hψc : Continuous ψ := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψcs : HasCompactSupport ψ := hφc.fderiv_apply ℝ e
  have hψi : Integrable ψ := hψc.integrable_of_hasCompactSupport hψcs
  have hHm : MeasurableSet H :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  let Φ := L.measurableEquivProd (0 : EuclideanSpace ℝ (Fin (n + 1)))
  have hΦ : MeasurePreserving Φ volume volume := by
    have := L.measurePreserving_measurableEquivProd (0 : EuclideanSpace ℝ (Fin (n + 1)))
    rwa [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at this
  have hΦs : MeasurePreserving Φ.symm volume volume := hΦ.symm Φ
  have hΦapp : ∀ q : L × Lᗮ, Φ.symm q = (q.1 : EuclideanSpace ℝ (Fin (n + 1))) + q.2 := by
    intro q
    simp [Φ]
  let F : L × Lᗮ → ℝ := fun q ↦ H.indicator ψ (Φ.symm q)
  have hFi : Integrable F (volume.prod volume) :=
    (hΦs.integrable_comp_emb Φ.symm.measurableEmbedding).mpr (hψi.indicator hHm)
  have h1 : ∫ y in H, ψ y = ∫ p : Lᗮ, ∫ l : L, F (l, p) := by
    rw [← integral_indicator hHm, ← hΦs.integral_comp' (H.indicator ψ)]
    exact integral_prod_symm F hFi
  have h2 : ∀ p : Lᗮ, ∫ l : L, F (l, p) = -φ p := by
    intro p
    let T := LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℝ) e he
    have hT : MeasurePreserving T volume volume := T.measurePreserving
    have hp : inner ℝ (p : EuclideanSpace ℝ (Fin (n + 1))) e = 0 := by
      have := p.2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
      rwa [real_inner_comm]
    set c : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ t • e + p
    have hcinner : ∀ t : ℝ, inner ℝ (c t) e = t := by
      intro t
      simp [c, inner_add_left, inner_smul_left, he, hp]
    have hcpre : c ⁻¹' H = Ioi 0 := by
      ext t
      simp [H, hcinner]
    have hciso : Isometry c := by
      refine Isometry.of_dist_eq fun s t ↦ ?_
      simp [c, dist_eq_norm, ← sub_smul, norm_smul, he]
    have hcemb : Topology.IsClosedEmbedding c := hciso.isClosedEmbedding
    have hcc : Continuous c := hciso.continuous
    have hderiv : ∀ t : ℝ, HasDerivAt (fun t ↦ φ (c t)) (ψ (c t)) t := by
      intro t
      have hc' : HasDerivAt c e t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).add_const (p : EuclideanSpace ℝ (Fin (n + 1)))
      exact ((hφ.differentiable one_ne_zero) (c t)).hasFDerivAt.comp_hasDerivAt t hc'
    have hfcs : HasCompactSupport (φ ∘ c) := hφc.comp_isClosedEmbedding hcemb
    have hgcs : HasCompactSupport (ψ ∘ c) := hψcs.comp_isClosedEmbedding hcemb
    have hgi : Integrable (ψ ∘ c) := (hψc.comp hcc).integrable_of_hasCompactSupport hgcs
    have hlim : Tendsto (φ ∘ c) atTop (𝓝 0) :=
      hfcs.is_zero_at_infty.mono_left atTop_le_cocompact
    calc ∫ l : L, F (l, p) = ∫ t : ℝ, F (T t, p) :=
          (hT.integral_comp T.toMeasurableEquiv.measurableEmbedding (fun l ↦ F (l, p))).symm
      _ = ∫ t : ℝ, (Ioi (0 : ℝ)).indicator (ψ ∘ c) t := by
          congr 1
          ext t
          rw [← hcpre, indicator_comp_right]
          simp [F, hΦapp, T, c]
      _ = ∫ t in Ioi (0 : ℝ), (ψ ∘ c) t := integral_indicator measurableSet_Ioi
      _ = 0 - (φ ∘ c) 0 :=
          integral_Ioi_of_hasDerivAt_of_tendsto (hφ.continuous.comp hcc).continuousWithinAt
            (fun t _ ↦ hderiv t) hgi.integrableOn hlim
      _ = -φ p := by simp [c]
  have h3 : ∫ y in (Lᗮ : Set (EuclideanSpace ℝ (Fin (n + 1)))), φ y ∂μHE[n] = ∫ p : Lᗮ, φ p := by
    have hmap := Isometry.map_euclideanHausdorffMeasure (d := n)
      (isometry_subtype_coe (s := (Lᗮ : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    rw [Subtype.range_coe] at hmap
    have hPm : MeasurableSet (Lᗮ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      Lᗮ.isClosed_of_finiteDimensional.measurableSet
    have hvol : (μHE[finrank ℝ Lᗮ] : Measure Lᗮ) = volume :=
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume
    rw [hfinP] at hvol
    rw [← hmap, (MeasurableEmbedding.subtype_coe hPm).integral_map, hvol]
    rfl
  change ∫ y in H, ψ y = _
  rw [h1, h3, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall h2)

private theorem tendsto_setIntegral_of_tendsto_volume_inter_symmDiff : ∀ (N : ℕ) (A : ℝ → Set (EuclideanSpace ℝ (Fin N)))
    (H : Set (EuclideanSpace ℝ (Fin N))) (g : EuclideanSpace ℝ (Fin N) → ℝ), (∀ᶠ r in 𝓝[>] (0 : ℝ), NullMeasurableSet (A r) volume) →
    NullMeasurableSet H volume → Continuous g → HasCompactSupport g →
    Tendsto (fun r : ℝ ↦ volume (tsupport g ∩ symmDiff (A r) H)) (𝓝[>] 0) (𝓝 0) →
    Tendsto (fun r : ℝ ↦ ∫ y in A r, g y) (𝓝[>] 0) (𝓝 (∫ y in H, g y)) := by
  intro N A H g hA hH hg hgc hlim
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgc
  have hgi : Integrable g volume := hg.integrable_of_hasCompactSupport hgc
  have hKm : MeasurableSet (tsupport g) := (isClosed_tsupport g).measurableSet
  have hKfin : volume (tsupport g) < ∞ := hgc.isCompact.measure_lt_top
  have hbound : ∀ r, NullMeasurableSet (A r) volume →
      ‖(∫ y in A r, g y) - ∫ y in H, g y‖ ≤
        M * (volume (tsupport g ∩ symmDiff (A r) H)).toReal := by
    intro r hAr
    have hS : NullMeasurableSet (tsupport g ∩ symmDiff (A r) H) volume :=
      hKm.nullMeasurableSet.inter (hAr.symmDiff hH)
    have hSfin : volume (tsupport g ∩ symmDiff (A r) H) ≠ ∞ :=
      ((measure_mono inter_subset_left).trans_lt hKfin).ne
    rw [← integral_indicator₀ hAr, ← integral_indicator₀ hH,
      ← integral_sub (hgi.indicator₀ hAr) (hgi.indicator₀ hH)]
    calc ‖∫ y, ((A r).indicator g y - H.indicator g y)‖
        ≤ ∫ y, (tsupport g ∩ symmDiff (A r) H).indicator (fun _ ↦ M) y := by
          refine norm_integral_le_of_norm_le ((integrableOn_const hSfin).integrable_indicator₀ hS)
            (Eventually.of_forall fun y ↦ ?_)
          by_cases hy : y ∈ tsupport g
          · have hMy : |g y| ≤ M := by simpa using hM y
            by_cases hyA : y ∈ A r <;> by_cases hyH : y ∈ H <;>
              simp [hy, hyA, hyH, mem_symmDiff, hMy]
          · have h0 : g y = 0 := image_eq_zero_of_notMem_tsupport hy
            by_cases hyA : y ∈ A r <;> by_cases hyH : y ∈ H <;> simp [hy, hyA, hyH, h0]
      _ = M * (volume (tsupport g ∩ symmDiff (A r) H)).toReal := by
          rw [integral_indicator₀ hS, setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
  have hlim' : Tendsto (fun r ↦ M * (volume (tsupport g ∩ symmDiff (A r) H)).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).const_mul M
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun r ↦ norm_nonneg _) ?_ hlim'
  filter_upwards [hA] with r hr using hbound r hr

private theorem tendsto_blowUp_integral_sub_inner_of_excess : ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (x e : EuclideanSpace ℝ (Fin N)) (ρ₁ : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ), 0 < ρ₁ → μ (Metric.ball x ρ₁) < ∞ → AEStronglyMeasurable ν μ → (∀ᵐ y ∂μ, ‖ν y‖ = 1) → ‖e‖ = 1 → Tendsto (fun ρ : ℝ ↦ (ρ ^ n)⁻¹ * ∫ y in Metric.ball x ρ, ‖ν y - e‖ ∂μ) (𝓝[>] 0) (𝓝 0) → Continuous φ → HasCompactSupport φ → Tendsto (fun r : ℝ ↦ (r ^ n)⁻¹ * ∫ y, φ (blowUp x r y) ∂μ - (r ^ n)⁻¹ * ∫ y, φ (blowUp x r y) * inner ℝ e (ν y) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  intro N n μ ν x e ρ₁ φ hρ₁ hμ hν hν1 he hQ hφ hφs
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hφs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨R, hR, hsupp⟩ : ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Metric.ball 0 R := by
    obtain ⟨R₀, hR₀⟩ := hφs.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin N))
    exact ⟨max R₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  have hloc : ∀ r : ℝ, 0 < r → ∀ y, φ (blowUp x r y) ≠ 0 → y ∈ Metric.ball x (r * R) := by
    intro r hr y hy
    have h1 : blowUp x r y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R := hsupp (subset_tsupport φ hy)
    rw [mem_ball_zero_iff, blowUp, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
      inv_mul_lt_iff₀ hr] at h1
    rwa [Metric.mem_ball, dist_eq_norm]
  have hmap : Tendsto (fun r : ℝ ↦ r * R) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_mul_const R).tendsto' 0 0 (zero_mul R)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hr hR
  have hlim := (hQ.comp hmap).const_mul (M * R ^ n)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (div_pos hρ₁ hR)] with r hr
  obtain ⟨hr0, hrR⟩ := hr
  have hBmeas : MeasurableSet (Metric.ball x (r * R)) := Metric.isOpen_ball.measurableSet
  have hBfin : μ (Metric.ball x (r * R)) ≠ ∞ :=
    ((measure_mono (Metric.ball_subset_ball ((lt_div_iff₀ hR).1 hrR).le)).trans_lt hμ).ne
  have hFc : Continuous fun y ↦ φ (blowUp x r y) := by
    unfold blowUp
    fun_prop
  have hFi : Integrable (fun y ↦ φ (blowUp x r y)) μ := by
    refine (integrableOn_iff_integrable_of_support_subset (fun y hy ↦ hloc r hr0 y hy)).1
      (Measure.integrableOn_of_bounded hBfin hFc.aestronglyMeasurable (M := M)
        (Eventually.of_forall fun y ↦ hM _))
  have hIm : AEStronglyMeasurable (fun y ↦ inner ℝ e (ν y)) μ :=
    (continuous_const.inner continuous_id).comp_aestronglyMeasurable hν
  have hGi : Integrable (fun y ↦ φ (blowUp x r y) * inner ℝ e (ν y)) μ := by
    refine (integrableOn_iff_integrable_of_support_subset
      (fun y hy ↦ hloc r hr0 y (left_ne_zero_of_mul hy))).1
      (Measure.integrableOn_of_bounded hBfin (hFc.aestronglyMeasurable.mul hIm) (M := M)
        (ae_restrict_of_ae (hν1.mono fun y hy ↦ ?_)))
    rw [norm_mul]
    calc ‖φ (blowUp x r y)‖ * ‖inner ℝ e (ν y)‖ ≤ M * (‖e‖ * ‖ν y‖) :=
          mul_le_mul (hM _) (norm_inner_le_norm _ _) (norm_nonneg _) hM0
      _ = M := by rw [he, hy, one_mul, mul_one]
  have hEi : IntegrableOn (fun y ↦ ‖ν y - e‖) (Metric.ball x (r * R)) μ := by
    refine Measure.integrableOn_of_bounded hBfin (hν.sub aestronglyMeasurable_const).norm (M := 2)
      (ae_restrict_of_ae (hν1.mono fun y hy ↦ ?_))
    rw [norm_norm]
    calc ‖ν y - e‖ ≤ ‖ν y‖ + ‖e‖ := norm_sub_le _ _
      _ = 2 := by rw [hy, he]; norm_num
  have hpt : ∀ y, ‖φ (blowUp x r y) - φ (blowUp x r y) * inner ℝ e (ν y)‖ ≤
      (Metric.ball x (r * R)).indicator (fun y ↦ M * ‖ν y - e‖) y := by
    intro y
    by_cases hy : φ (blowUp x r y) = 0
    · rw [hy, zero_mul, sub_zero, norm_zero]
      exact Set.indicator_nonneg (fun y _ ↦ mul_nonneg hM0 (norm_nonneg _)) y
    · rw [Set.indicator_of_mem (hloc r hr0 y hy)]
      have hdiff : φ (blowUp x r y) - φ (blowUp x r y) * inner ℝ e (ν y) =
          φ (blowUp x r y) * inner ℝ e (e - ν y) := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, he]
        ring
      rw [hdiff, norm_mul]
      refine mul_le_mul (hM _) ?_ (norm_nonneg _) hM0
      calc ‖inner ℝ e (e - ν y)‖ ≤ ‖e‖ * ‖e - ν y‖ := norm_inner_le_norm _ _
        _ = ‖ν y - e‖ := by rw [he, one_mul, norm_sub_rev]
  have hgi : Integrable ((Metric.ball x (r * R)).indicator fun y ↦ M * ‖ν y - e‖) μ :=
    (integrable_indicator_iff hBmeas).2 (hEi.const_mul M)
  have hrn : 0 < r ^ n := pow_pos hr0 n
  rw [← mul_sub, ← integral_sub hFi hGi, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hrn)]
  calc (r ^ n)⁻¹ * ‖∫ y, φ (blowUp x r y) - φ (blowUp x r y) * inner ℝ e (ν y) ∂μ‖
      ≤ (r ^ n)⁻¹ * ∫ y, (Metric.ball x (r * R)).indicator (fun y ↦ M * ‖ν y - e‖) y ∂μ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt))
          (inv_pos.2 hrn).le
    _ = M * R ^ n * (((r * R) ^ n)⁻¹ * ∫ y in Metric.ball x (r * R), ‖ν y - e‖ ∂μ) := by
        rw [integral_indicator hBmeas, integral_const_mul, mul_pow, mul_inv]
        field_simp

private theorem exists_contDiff_uniform_approx_of_support_ball : ∀ (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ) (R δ : ℝ),
    Continuous f → HasCompactSupport f → (∀ z, f z ≠ 0 → ‖z‖ < R - 1) → 0 < δ →
    ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ z, |φ z - f z| ≤ δ) ∧
      ∀ z, φ z ≠ 0 → ‖z‖ < R := by
  intro N f R δ hfc hfs hfR hδ
  obtain ⟨ε₀, hε₀, hε₀f⟩ :=
    Metric.uniformContinuous_iff.mp (hfs.uniformContinuous_of_continuous hfc) δ hδ
  set ε : ℝ := min ε₀ (1 / 2) with hεdef
  have hεpos : 0 < ε := lt_min hε₀ (by norm_num)
  have hεle₀ : ε ≤ ε₀ := min_le_left _ _
  have hεhalf : ε ≤ 1 / 2 := min_le_right _ _
  obtain ⟨ψ, hψt, hψcs, hψd, hψr, hψ0⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin N)) hεpos)
  have hψnn : ∀ t, 0 ≤ ψ t := fun t => (hψr (mem_range_self t)).1
  have hc : 0 < ∫ t, ψ t := hψd.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hψcs
    (fun t => hψnn t) (x := 0) (by rw [hψ0]; exact one_ne_zero)
  set κ : EuclideanSpace ℝ (Fin N) → ℝ := fun t => (∫ t, ψ t)⁻¹ * ψ t with hκdef
  have hκd : ContDiff ℝ 1 κ := contDiff_const.mul hψd
  have hκsupp' : Function.support κ ⊆ Function.support ψ := fun t ht h0 => ht (by simp [hκdef, h0])
  have hκcs : HasCompactSupport κ := hψcs.mono hκsupp'
  have hκnn : ∀ t, 0 ≤ κ t := fun t => mul_nonneg (inv_nonneg.mpr hc.le) (hψnn t)
  have hκint : ∫ t, κ t = 1 := by
    simp only [hκdef]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hc.ne'
  have hκsupp : Function.support κ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε :=
    fun t ht => hψt (subset_tsupport _ (hκsupp' ht))
  set φ : EuclideanSpace ℝ (Fin N) → ℝ := convolution κ f (ContinuousLinearMap.lsmul ℝ ℝ) volume with hφdef
  have hφd : ContDiff ℝ 1 φ := hκcs.contDiff_convolution_left _ hκd hfc.locallyIntegrable
  have hφcs : HasCompactSupport φ := hκcs.convolution _ hfs
  have avg : ∀ (z : EuclideanSpace ℝ (Fin N)) (w η : ℝ), 0 ≤ η → (∀ z' ∈ Metric.ball z ε, dist (f z') w ≤ η) →
      dist (φ z) w ≤ η := fun z w η hη h =>
    dist_convolution_le (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) hη hκsupp hκnn hκint
      hfc.aestronglyMeasurable h
  refine ⟨φ, hφd, hφcs, fun z => ?_, fun z hz => ?_⟩
  · have h := avg z (f z) δ hδ.le fun z' hz' =>
      (hε₀f (lt_of_lt_of_le (Metric.mem_ball.mp hz') hεle₀)).le
    rwa [Real.dist_eq] at h
  · by_contra hzR
    push Not at hzR
    apply hz
    have h0 : ∀ z' ∈ Metric.ball z ε, dist (f z') 0 ≤ 0 := by
      intro z' hz'
      have hfz' : f z' = 0 := by
        by_contra hne
        have h1 := hfR z' hne
        have h2 := norm_sub_norm_le z z'
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hz'
        linarith
      simp [hfz']
    exact dist_le_zero.mp (avg z 0 0 le_rfl h0)

private theorem integrable_and_abs_integral_le_of_support_ball : ∀ (N : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin N))) (a : EuclideanSpace ℝ (Fin N)) (ρ M : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ), ν (Metric.ball a ρ) < ∞ → Continuous g → (∀ y, |g y| ≤ M) → (∀ y, g y ≠ 0 → y ∈ Metric.ball a ρ) → Integrable g ν ∧ |∫ y, g y ∂ν| ≤ M * ν.real (Metric.ball a ρ) := by
  intro N ν a ρ M g hball hg hM hsupp
  have hnorm : ∀ y, ‖g y‖ ≤ M := fun y => (Real.norm_eq_abs (g y)).le.trans (hM y)
  have hzero : ∀ y, y ∉ Metric.ball a ρ → g y = 0 := fun y hy => by
    by_contra h
    exact hy (hsupp y h)
  have hint : Integrable g ν :=
    (integrableOn_iff_integrable_of_support_subset fun y hy => hsupp y hy).1
      (Measure.integrableOn_of_bounded hball.ne hg.aestronglyMeasurable
        (Eventually.of_forall hnorm))
  refine ⟨hint, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hball fun y _ => hnorm y

private theorem integrable_and_abs_blowUp_integral_le : ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (C R r M : ℝ) (h : EuclideanSpace ℝ (Fin N) → ℝ), 0 < r → 0 < R → μ (Metric.ball x (r * R)) ≤ ENNReal.ofReal (C * (r * R) ^ n) → Continuous h → (∀ z, |h z| ≤ M) → (∀ z, h z ≠ 0 → ‖z‖ < R) → Integrable (fun y ↦ h (blowUp x r y)) μ ∧ |(r ^ n)⁻¹ * ∫ y, h (blowUp x r y) ∂μ| ≤ M * max C 0 * R ^ n := by
  intro N n μ x C R r M h hr hR hμ hh hM hsupp
  have hη : Continuous (blowUp x r) := (continuous_sub_right x).const_smul r⁻¹
  have hgsupp : ∀ y, h (blowUp x r y) ≠ 0 → y ∈ Metric.ball x (r * R) := by
    intro y hy
    have hlt := hsupp _ hy
    rw [blowUp, norm_smul_of_nonneg (inv_nonneg.2 hr.le), inv_mul_lt_iff₀ hr] at hlt
    exact mem_ball_iff_norm.2 hlt
  have hfin : μ (Metric.ball x (r * R)) < ∞ := hμ.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hint, hbound⟩ := integrable_and_abs_integral_le_of_support_ball N μ x (r * R) M
    (fun y ↦ h (blowUp x r y)) hfin (hh.comp hη) (fun _ ↦ hM _) hgsupp
  refine ⟨hint, ?_⟩
  have hreal : μ.real (Metric.ball x (r * R)) ≤ max C 0 * (r * R) ^ n := by
    rw [measureReal_def, max_mul_of_nonneg _ _ (pow_nonneg (mul_pos hr hR).le n), zero_mul,
      ← ENNReal.toReal_ofReal']
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hrn : 0 < r ^ n := pow_pos hr n
  rw [abs_mul, abs_of_pos (inv_pos.2 hrn)]
  calc (r ^ n)⁻¹ * |∫ y, h (blowUp x r y) ∂μ|
      ≤ (r ^ n)⁻¹ * (r ^ n * (M * max C 0 * R ^ n)) := by
        gcongr
        calc |∫ y, h (blowUp x r y) ∂μ| ≤ M * μ.real (Metric.ball x (r * R)) := hbound
          _ ≤ M * (max C 0 * (r * R) ^ n) := by gcongr
          _ = r ^ n * (M * max C 0 * R ^ n) := by ring
    _ = M * max C 0 * R ^ n := inv_mul_cancel_left₀ hrn.ne' _

private theorem tendsto_blowUp_integral_of_contDiff_test : ∀ (N n : ℕ) (μ σ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (ρ₁ C : ℝ), 0 < ρ₁ → (∀ ρ ∈ Ioo 0 ρ₁, μ (Metric.ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ n)) → (∀ R : ℝ, σ (Metric.ball 0 R) < ∞) → (∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → Tendsto (fun r : ℝ ↦ (r ^ n)⁻¹ * ∫ y, φ (blowUp x r y) ∂μ) (𝓝[>] 0) (𝓝 (∫ y, φ y ∂σ))) → ∀ f : C_c(EuclideanSpace ℝ (Fin N), ℝ), Tendsto (fun r : ℝ ↦ (r ^ n)⁻¹ * ∫ y, f (blowUp x r y) ∂μ) (𝓝[>] 0) (𝓝 (∫ y, f y ∂σ)) := by
  intro N n μ σ x ρ₁ C hρ₁ hμ hσ hC1 f
  have hfc : Continuous f := map_continuous f
  obtain ⟨R, hRpos, hfR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ z, f z ≠ 0 → ‖z‖ < R - 1 := by
    obtain ⟨R₀, hR₀⟩ := f.hasCompactSupport.isCompact.isBounded.subset_ball 0
    refine ⟨max R₀ 0 + 1, by positivity, fun z hz ↦ ?_⟩
    rw [add_sub_cancel_right]
    exact (mem_ball_zero_iff.mp (hR₀ (subset_tsupport f hz))).trans_le (le_max_left R₀ 0)
  have hS : 0 ≤ σ.real (Metric.ball 0 R) := measureReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧
      δ * (max C 0 * R ^ n + σ.real (Metric.ball 0 R)) < ε / 2 := by
    have hA : 0 ≤ max C 0 * R ^ n + σ.real (Metric.ball 0 R) := by positivity
    generalize max C 0 * R ^ n + σ.real (Metric.ball 0 R) = A at hA ⊢
    refine ⟨ε / (2 * (A + 1)), by positivity, ?_⟩
    calc ε / (2 * (A + 1)) * A < ε / (2 * (A + 1)) * (A + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one A) (by positivity)
      _ = ε / 2 := by field_simp
  obtain ⟨φ, hφ, hφc, hφf, hφR⟩ :=
    exists_contDiff_uniform_approx_of_support_ball N f R δ hfc f.hasCompactSupport hfR hδ
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hφM : ∀ z, |φ z| ≤ M := fun z ↦ by simpa only [Real.norm_eq_abs] using hM z
  set d : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ f z - φ z with hd
  have hdc : Continuous d := hfc.sub hφ.continuous
  have hdδ : ∀ z, |d z| ≤ δ := fun z ↦ (abs_sub_comm (f z) (φ z)).trans_le (hφf z)
  have hdR : ∀ z, d z ≠ 0 → ‖z‖ < R := by
    intro z hz
    by_contra hzR
    have hf0 : f z = 0 := by
      by_contra h
      exact hzR ((hfR z h).trans (sub_lt_self R one_pos))
    have hφ0 : φ z = 0 := by
      by_contra h
      exact hzR (hφR z h)
    exact hz (show f z - φ z = 0 by rw [hf0, hφ0, sub_zero])
  have hfdφ : ∀ z, f z = d z + φ z := fun z ↦ (sub_add_cancel (f z) (φ z)).symm
  obtain ⟨hdσ, hdσb⟩ := integrable_and_abs_integral_le_of_support_ball N σ 0 R δ d (hσ R) hdc
    hdδ fun y hy ↦ mem_ball_zero_iff.mpr (hdR y hy)
  obtain ⟨hφσ, -⟩ := integrable_and_abs_integral_le_of_support_ball N σ 0 R M φ (hσ R)
    hφ.continuous hφM fun y hy ↦ mem_ball_zero_iff.mpr (hφR y hy)
  have hsplitσ : ∫ y, f y ∂σ = ∫ y, d y ∂σ + ∫ y, φ y ∂σ := by
    rw [← integral_add hdσ hφσ]
    congr 1
    ext y
    exact hfdφ y
  filter_upwards [Metric.tendsto_nhds.mp (hC1 φ hφ hφc) (ε / 2) (half_pos hε),
    Ioo_mem_nhdsGT (div_pos hρ₁ hRpos)] with r hr hrI
  have hr0 : 0 < r := hrI.1
  have hμr : μ (Metric.ball x (r * R)) ≤ ENNReal.ofReal (C * (r * R) ^ n) :=
    hμ (r * R) ⟨mul_pos hr0 hRpos, (lt_div_iff₀ hRpos).mp hrI.2⟩
  obtain ⟨hdμ, hdμb⟩ :=
    integrable_and_abs_blowUp_integral_le N n μ x C R r δ d hr0 hRpos hμr hdc hdδ hdR
  obtain ⟨hφμ, -⟩ := integrable_and_abs_blowUp_integral_le N n μ x C R r M φ hr0 hRpos hμr
    hφ.continuous hφM hφR
  have hsplitμ : ∫ y, f (blowUp x r y) ∂μ =
      ∫ y, d (blowUp x r y) ∂μ + ∫ y, φ (blowUp x r y) ∂μ := by
    rw [← integral_add hdμ hφμ]
    congr 1
    ext y
    exact hfdφ _
  have hr' : |(r ^ n)⁻¹ * ∫ y, φ (blowUp x r y) ∂μ - ∫ y, φ y ∂σ| < ε / 2 := by
    simpa only [Real.dist_eq] using hr
  change dist ((r ^ n)⁻¹ * ∫ y, f (blowUp x r y) ∂μ) (∫ y, f y ∂σ) < ε
  rw [Real.dist_eq, hsplitμ, hsplitσ, abs_lt]
  obtain ⟨h₁, h₂⟩ := abs_le.mp hdμb
  obtain ⟨h₃, h₄⟩ := abs_lt.mp hr'
  obtain ⟨h₅, h₆⟩ := abs_le.mp hdσb
  constructor <;> linarith

private theorem tendsto_normalAverage_iff {N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    {ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {x v : EuclideanSpace ℝ (Fin N)}
    (hG : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), μ (Metric.ball x ρ) ≠ 0 ∧ μ (Metric.ball x ρ) ≠ ∞) :
    Tendsto (fun ρ : {ρ : ℝ // μ (Metric.ball x ρ) ≠ 0 ∧ μ (Metric.ball x ρ) ≠ ∞} =>
        normalAverage μ ν x ρ.1) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 v) ↔
      Tendsto (fun ρ : ℝ ↦ (μ (Metric.ball x ρ)).toReal⁻¹ • ∫ y in Metric.ball x ρ, ν y ∂μ)
        (𝓝[>] 0) (𝓝 v) := by
  have hrange : Set.range (Subtype.val :
      {ρ : ℝ // μ (Metric.ball x ρ) ≠ 0 ∧ μ (Metric.ball x ρ) ≠ ∞} → ℝ) ∈ 𝓝[>] (0 : ℝ) := by
    rw [Subtype.range_coe_subtype]
    exact hG
  exact Filter.tendsto_comap'_iff
    (m := fun ρ : ℝ ↦ (μ (Metric.ball x ρ)).toReal⁻¹ • ∫ y in Metric.ball x ρ, ν y ∂μ) hrange

private theorem mem_support_of_eventually_measure_ball_ne_zero {N : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin N))} {x : EuclideanSpace ℝ (Fin N)}
    (hG : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), μ (Metric.ball x ρ) ≠ 0) : x ∈ μ.support := by
  rw [Measure.mem_support_iff_forall]
  intro V hV
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨ρ, hρ, hρr⟩ := (hG.and (Ioo_mem_nhdsGT hr)).exists
  exact (pos_iff_ne_zero.2 hρ).trans_le
    (measure_mono ((Metric.ball_subset_ball hρr.2.le).trans hrV))

private theorem eventually_measure_ball_of_mem_support {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hfin : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K < ∞)
    {x : EuclideanSpace ℝ (Fin N)} (hxU : x ∈ U) (hx : x ∈ μ.support) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), μ (Metric.ball x ρ) ≠ 0 ∧ μ (Metric.ball x ρ) ≠ ∞ := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hxU
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with ρ hρ
  refine ⟨((Measure.mem_support_iff_forall _).1 hx _ (Metric.ball_mem_nhds x hρ.1)).ne', ?_⟩
  exact ((measure_mono Metric.ball_subset_closedBall).trans_lt (hfin _ (isCompact_closedBall x ρ)
    ((Metric.closedBall_subset_ball (hρ.2.trans (half_lt_self hε))).trans hεU))).ne

private theorem blowUp_gaussGreen_identity : ∀ (n : ℕ) (U E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), IsOpen U → IsGaussGreenPair U E μ ν → 0 < r → ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)), ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ blowUp x r '' U → ∫ z in blowUp x r '' E, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g z = -((r ^ n)⁻¹ * ∫ y, inner ℝ (g (blowUp x r y)) (ν y) ∂μ) := by
  intro n U E μ ν x r hU hGG hr g hg hgc hgU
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
    rw [e.map_apply, smul_apply, hT, measure_preimage_add_right,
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

private theorem tendsto_inner_ballAverage_reducedNormal : ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K < ∞) → AEStronglyMeasurable ν μ → (∀ᵐ y ∂μ, ‖ν y‖ = 1) → ∀ (x : EuclideanSpace ℝ (Fin N)) (hx : x ∈ reducedBoundary U μ ν), Tendsto (fun ρ : ℝ ↦ (μ (Metric.ball x ρ)).toReal⁻¹ * ∫ y in Metric.ball x ρ, inner ℝ (ν y) (reducedNormal U μ ν x hx) ∂μ) (𝓝[>] 0) (𝓝 1) := by
  intro N U μ ν hU hfin hν hν1 x hx
  have hxU : x ∈ U := hx.1
  have he : ‖reducedNormal U μ ν x hx‖ = 1 := (reducedNormal_spec U μ ν x hx).2
  have hA : Tendsto (fun ρ : ℝ ↦ (μ (Metric.ball x ρ)).toReal⁻¹ • ∫ y in Metric.ball x ρ, ν y ∂μ)
      (𝓝[>] 0) (𝓝 (reducedNormal U μ ν x hx)) :=
    (tendsto_normalAverage_iff hx.2.1).1 (reducedNormal_spec U μ ν x hx).1
  set e := reducedNormal U μ ν x hx
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hxU
  have hrU : Metric.closedBall x (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεU
  have hfinr : μ (Metric.closedBall x (ε / 2)) < ∞ := hfin _ (isCompact_closedBall x _) hrU
  have hlim : Tendsto (fun ρ ↦ inner ℝ ((μ (Metric.ball x ρ)).toReal⁻¹ •
      ∫ y in Metric.ball x ρ, ν y ∂μ) e) (𝓝[>] 0) (𝓝 (inner ℝ e e)) :=
    hA.inner tendsto_const_nhds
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
  rw [real_inner_smul_left, hcomm]

private theorem exists_ball_mass_bound_and_excess_tendsto_zero : ∀ (n : ℕ) (U E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))), IsOpen U → NullMeasurableSet E volume → IsGaussGreenPair U E μ ν → ∀ (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ reducedBoundary U μ ν), ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ Metric.ball x ρ₁ ⊆ U ∧ ∃ C : ℝ, (∀ ρ ∈ Ioo 0 ρ₁, μ (Metric.ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ n)) ∧ Tendsto (fun ρ : ℝ ↦ (ρ ^ n)⁻¹ * ∫ y in Metric.ball x ρ, ‖ν y - reducedNormal U μ ν x hx‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  intro n U E μ ν hU hE hpair x hx
  have hpos : ∀ ρ : ℝ, 0 < ρ → 0 < μ (Metric.ball x ρ) := fun ρ hρ ↦
    (Measure.mem_support_iff_forall _).1
      (mem_support_of_eventually_measure_ball_ne_zero (hx.2.1.mono fun _ h ↦ h.1)) _
      (Metric.ball_mem_nhds x hρ)
  have he : ‖reducedNormal U μ ν x hx‖ = 1 := (reducedNormal_spec U μ ν x hx).2
  have ha := tendsto_inner_ballAverage_reducedNormal (n + 1) U μ ν hU hpair.2.1 hpair.2.2.1
    hpair.2.2.2.1 x hx
  set e := reducedNormal U μ ν x hx
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hx.1
  have hr : 0 < ε / 2 := half_pos hε
  have hrU : Metric.closedBall x (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεU
  have hfinρ : ∀ ρ ≤ ε / 2, μ (Metric.ball x ρ) < ∞ := fun ρ hρ ↦
    (measure_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall hρ))).trans_lt
        (hpair.2.1 _ (isCompact_closedBall x _) hrU)
  obtain ⟨δ, hδ, hδa⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ha.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1))
  have hρ₀ : 0 < min δ (ε / 2) := lt_min hδ hr
  have hball : Metric.ball x (min δ (ε / 2)) ⊆ U := (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (min_le_right _ _))).trans hrU
  have hhalf : ∀ ρ ∈ Ioo 0 (min δ (ε / 2)),
      (μ (Metric.ball x ρ)).toReal ≤ 2 * ∫ y in Metric.ball x ρ, inner ℝ (ν y) e ∂μ := by
    intro ρ hρ
    have h12 : 1 / 2 <
        (μ (Metric.ball x ρ)).toReal⁻¹ * ∫ y in Metric.ball x ρ, inner ℝ (ν y) e ∂μ :=
      hδa ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
    have hm : 0 < (μ (Metric.ball x ρ)).toReal :=
      ENNReal.toReal_pos (hpos ρ hρ.1).ne' (hfinρ ρ (hρ.2.le.trans (min_le_right _ _))).ne
    rw [lt_inv_mul_iff₀ hm] at h12
    linarith
  have hmass := ball_mass_le n U E μ ν hU hE hpair x e (min δ (ε / 2)) he.le hball hhalf
  refine ⟨min δ (ε / 2), hρ₀, hball, _, hmass, ?_⟩
  set C : ℝ := 2 * (n + 1) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal
  have hup : Tendsto (fun ρ : ℝ ↦ max C 0 * Real.sqrt (2 * (1 - (μ (Metric.ball x ρ)).toReal⁻¹ *
      ∫ y in Metric.ball x ρ, inner ℝ (ν y) e ∂μ))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦ max C 0 * Real.sqrt (2 * (1 - t)) := by fun_prop
    exact (hc.tendsto' 1 0 (by simp)).comp ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hρ.le n)) (integral_nonneg fun y ↦ norm_nonneg _)
  · filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ hρ
    have hρn : 0 < ρ ^ n := pow_pos hρ.1 n
    have hm : (μ (Metric.ball x ρ)).toReal ≤ max C 0 * ρ ^ n :=
      calc (μ (Metric.ball x ρ)).toReal ≤ (ENNReal.ofReal (C * ρ ^ n)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmass ρ hρ)
        _ = max C 0 * ρ ^ n := by
            rw [ENNReal.toReal_ofReal', max_mul_of_nonneg _ _ hρn.le, zero_mul]
    have hB := normal_excess_le_sqrt (n + 1) μ ν e (Metric.ball x ρ)
      (hfinρ ρ (hρ.2.le.trans (min_le_right _ _))) hpair.2.2.1 hpair.2.2.2.1 he
    calc (ρ ^ n)⁻¹ * ∫ y in Metric.ball x ρ, ‖ν y - e‖ ∂μ
        ≤ (ρ ^ n)⁻¹ * (max C 0 * ρ ^ n * Real.sqrt (2 * (1 - (μ (Metric.ball x ρ)).toReal⁻¹ *
            ∫ y in Metric.ball x ρ, inner ℝ (ν y) e ∂μ))) :=
          mul_le_mul_of_nonneg_left
            (hB.trans (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _)))
            (inv_nonneg.mpr hρn.le)
      _ = max C 0 * Real.sqrt (2 * (1 - (μ (Metric.ball x ρ)).toReal⁻¹ *
            ∫ y in Metric.ball x ρ, inner ℝ (ν y) e ∂μ)) := by
          rw [mul_comm (max C 0), mul_assoc, inv_mul_cancel_left₀ hρn.ne']

theorem IsGaussGreenPair.hasApproxTangentPlaneWithMultiplicity_of_mem_reducedBoundary : ∀ (n : ℕ) (U E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))), IsOpen U → NullMeasurableSet E volume → IsGaussGreenPair U E μ ν → ∀ (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ reducedBoundary U μ ν), HasApproxTangentPlaneWithMultiplicity n μ x ((Submodule.span ℝ {reducedNormal U μ ν x hx})ᗮ) 1 := by
  intro n U E μ ν hU hE hGG x hx
  have he1 : ‖reducedNormal U μ ν x hx‖ = 1 := (reducedNormal_spec U μ ν x hx).2
  set e := reducedNormal U μ ν x hx
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he1]; exact one_ne_zero)
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  set P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := (Submodule.span ℝ {e})ᗮ
  have hPn : finrank ℝ P = n := Submodule.finrank_orthogonal_span_singleton he0
  obtain ⟨ρ₁, hρ₁, hρ₁U, C, hmass, hexc⟩ :=
    exists_ball_mass_bound_and_excess_tendsto_zero n U E μ ν hU hE hGG x hx
  set σ : Measure (EuclideanSpace ℝ (Fin (n + 1))) := (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (P : Set (EuclideanSpace ℝ (Fin (n + 1))))
    with hσ
  have hσR : ∀ R : ℝ, σ (Metric.ball 0 R) < ∞ := by
    intro R
    have hvol := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := P)
    rw [hPn] at hvol
    have hiso : Isometry ((↑) : P → EuclideanSpace ℝ (Fin (n + 1))) := fun _ _ ↦ rfl
    have hrange : Set.range ((↑) : P → EuclideanSpace ℝ (Fin (n + 1))) = P := by
      ext z
      simp
    have hpre : ((↑) : P → EuclideanSpace ℝ (Fin (n + 1))) ⁻¹' Metric.ball 0 R = Metric.ball (0 : P) R := by
      ext z
      simp
    rw [hσ, Measure.restrict_apply measurableSet_ball, ← hrange,
      ← hiso.euclideanHausdorffMeasure_preimage, hpre, hvol]
    exact measure_ball_lt_top
  have hC1 : ∀ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      Tendsto (fun r : ℝ ↦ (r ^ n)⁻¹ * ∫ y, φ (blowUp x r y) ∂μ) (𝓝[>] 0)
        (𝓝 (∫ y, φ y ∂σ)) := by
    intro φ hφ hφc
    obtain ⟨R₀, hR₀⟩ := hφc.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
    set R := max R₀ 1
    have hR0 : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
    have hφR : tsupport φ ⊆ Metric.ball 0 R :=
      hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
    have hdiv : ∀ z, euclideanDivergence (fun z ↦ φ z • e) z =
        fderiv ℝ φ z e := by
      intro z
      rw [euclideanDivergence,
        fderiv_smul_const ((hφ.differentiable one_ne_zero) z)]
      exact LinearMap.trace_smulRight _ _
    have hid : ∀ r ∈ Ioo 0 (ρ₁ / R),
        (r ^ n)⁻¹ * ∫ y, φ (blowUp x r y) * inner ℝ e (ν y) ∂μ =
          -∫ z in blowUp x r '' E, fderiv ℝ φ z e := by
      intro r hr
      have hrR : r * R < ρ₁ := (lt_div_iff₀ hR0).1 hr.2
      have hgU : tsupport (fun z ↦ φ z • e) ⊆ blowUp x r '' U := by
        intro z hz
        have hzR : ‖z‖ < R := mem_ball_zero_iff.1 (hφR (tsupport_smul_subset_left _ _ hz))
        refine ⟨x + r • z, hρ₁U ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hr.1.le]
          exact (mul_le_mul_of_nonneg_left hzR.le hr.1.le).trans_lt hrR
        · simp [blowUp, smul_smul, inv_mul_cancel₀ hr.1.ne']
      have h := blowUp_gaussGreen_identity n U E μ ν x r hU hGG hr.1
        (fun z ↦ φ z • e) (hφ.smul contDiff_const) (hφc.smul_right (f' := fun _ ↦ e)) hgU
      simp only [hdiv, real_inner_smul_left] at h
      rw [h, neg_neg]
    have hEr : ∀ᶠ r in 𝓝[>] (0 : ℝ), NullMeasurableSet (blowUp x r '' E) volume := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : 0 < r := hr
      have himg : blowUp x r '' E = (fun z ↦ r • z + x) ⁻¹' E := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa [blowUp, smul_smul, mul_inv_cancel₀ hr0.ne'] using hy
        · intro hz
          exact ⟨r • z + x, hz, by simp [blowUp, smul_smul, inv_mul_cancel₀ hr0.ne']⟩
      rw [himg]
      exact hE.preimage ((measurePreserving_add_right volume x).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume hr0.ne'))
    have hH : NullMeasurableSet {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 < inner ℝ y e} volume :=
      (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
        |>.nullMeasurableSet
    have hconv : Tendsto (fun r : ℝ ↦ ∫ z in blowUp x r '' E, fderiv ℝ φ z e) (𝓝[>] 0)
        (𝓝 (∫ z in {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 < inner ℝ y e}, fderiv ℝ φ z e)) :=
      tendsto_setIntegral_of_tendsto_volume_inter_symmDiff (n + 1) (fun r ↦ blowUp x r '' E)
        {y | 0 < inner ℝ y e} (fun z ↦ fderiv ℝ φ z e) hEr hH
        ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hφc.fderiv_apply ℝ e)
        (IsGaussGreenPair.tendsto_blowUp_halfSpace n U E μ ν hU hE hGG x hx _
          (hφc.fderiv_apply ℝ e).isCompact)
    rw [setIntegral_halfSpace_fderiv_eq_neg_setIntegral_orthogonal n e φ he1 hφ hφc] at hconv
    have hmain : Tendsto (fun r : ℝ ↦ (r ^ n)⁻¹ * ∫ y, φ (blowUp x r y) * inner ℝ e (ν y) ∂μ)
        (𝓝[>] 0) (𝓝 (∫ y, φ y ∂σ)) := by
      have h := hconv.neg
      rw [neg_neg] at h
      refine h.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (div_pos hρ₁ hR0)] with r hr
      exact (hid r hr).symm
    have hdef := tendsto_blowUp_integral_sub_inner_of_excess (n + 1) n μ ν x e (ρ₁ / 2) φ
      (half_pos hρ₁) ((hmass _ ⟨half_pos hρ₁, half_lt_self hρ₁⟩).trans_lt ENNReal.ofReal_lt_top)
      hGG.2.2.1 hGG.2.2.2.1 he1 hexc hφ.continuous hφc
    simpa only [sub_add_cancel, zero_add] using hdef.add hmain
  refine ⟨hPn, fun f ↦ ?_⟩
  rw [one_mul]
  exact tendsto_blowUp_integral_of_contDiff_test (n + 1) n μ σ x ρ₁ C hρ₁
    hmass hσR hC1 f

private theorem measurableSet_setOf_tendsto_ballAverage : ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → μ Uᶜ = 0 → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K < ∞) → AEStronglyMeasurable ν μ → (∀ᵐ y ∂μ, ‖ν y‖ = 1) → MeasurableSet {x | x ∈ U ∧ ∃ v, Tendsto (fun ρ : ℝ ↦ (μ (Metric.ball x ρ)).toReal⁻¹ • ∫ y in Metric.ball x ρ, ν y ∂μ) (𝓝[>] 0) (𝓝 v) ∧ ‖v‖ = 1} := by
  intro N U μ ν hU hUc hfin hν hν1
  obtain ⟨F, hFc, hFU, hFun, -⟩ := hU.exists_iUnion_isClosed
  have : SigmaFinite μ := by
    refine Measure.sigmaFinite_of_countable
      (S := insert Uᶜ (Set.range fun p : ℕ × ℕ => F p.1 ∩ Metric.closedBall 0 p.2))
      ((Set.countable_range _).insert _) ?_ ?_
    · rintro s (rfl | ⟨⟨n, m⟩, rfl⟩)
      · simp [hUc]
      · exact hfin _ ((isCompact_closedBall 0 (m : ℝ)).inter_left (hFc n))
          (Set.inter_subset_left.trans (hFU n))
    · refine Set.eq_univ_of_forall fun y => ?_
      by_cases hy : y ∈ U
      · rw [← hFun] at hy
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
        obtain ⟨m, hm⟩ := exists_nat_ge ‖y‖
        exact Set.mem_sUnion.2 ⟨_, Or.inr ⟨(n, m), rfl⟩, hn, by simpa using hm⟩
      · exact Set.mem_sUnion.2 ⟨Uᶜ, Or.inl rfl, hy⟩
  have hmeas : ∀ ρ : ℝ, Measurable fun x => (μ (Metric.ball x ρ)).toReal⁻¹ • ∫ y in Metric.ball x ρ, ν y ∂μ := by
    intro ρ
    have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) | dist p.2 p.1 < ρ} :=
      measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
    have h1 : Measurable fun x => μ (Metric.ball x ρ) := measurable_measure_prodMk_left hS
    have h2 : StronglyMeasurable fun x => ∫ y in Metric.ball x ρ, ν y ∂μ := by
      have : (fun x => ∫ y in Metric.ball x ρ, ν y ∂μ) = fun x =>
          ∫ y, {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) | dist p.2 p.1 < ρ}.indicator (fun p => hν.mk ν p.2) (x, y) ∂μ := by
        funext x
        rw [integral_congr_ae (ae_restrict_of_ae hν.ae_eq_mk),
          ← integral_indicator measurableSet_ball]
        rfl
      rw [this]
      exact StronglyMeasurable.integral_prod_right' (ν := μ)
        ((hν.stronglyMeasurable_mk.comp_measurable measurable_snd).indicator hS)
    exact (h1.ennreal_toReal.inv).smul h2.measurable
  have hleft : ∀ x ∈ U, ∃ r > 0, ∀ ρ, 0 < ρ → ρ < r →
      Tendsto (fun ρ : ℝ ↦ (μ (Metric.ball x ρ)).toReal⁻¹ • ∫ y in Metric.ball x ρ, ν y ∂μ) (𝓝[<] ρ) (𝓝 (((μ (Metric.ball x ρ)).toReal⁻¹ • ∫ y in Metric.ball x ρ, ν y ∂μ))) := by
    intro x hx
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
    refine ⟨ε / 2, half_pos hε, fun ρ hρ hρr => ?_⟩
    have hball : μ (Metric.ball x ρ) < ∞ :=
      (measure_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hρr.le))).trans_lt
        (hfin _ (isCompact_closedBall x (ε / 2))
          ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hεU))
    have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : EuclideanSpace ℝ (Fin N) → E),
        AEStronglyMeasurable g μ → (∀ᵐ y ∂μ, ‖g y‖ ≤ 1) →
        Tendsto (fun ρ' => ∫ y, (Metric.ball x ρ').indicator g y ∂μ) (𝓝[<] ρ)
          (𝓝 (∫ y, (Metric.ball x ρ).indicator g y ∂μ)) := by
      intro E _ _ g hg hg1
      refine tendsto_integral_filter_of_dominated_convergence
        ((Metric.ball x ρ).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ)) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun ρ' => hg.indicator measurableSet_ball
      · filter_upwards [self_mem_nhdsWithin] with ρ' hρ'
        filter_upwards [hg1] with y hy
        by_cases hy' : y ∈ Metric.ball x ρ'
        · rw [Set.indicator_of_mem hy',
            Set.indicator_of_mem (Metric.ball_subset_ball (le_of_lt hρ') hy')]
          simpa using hy
        · rw [Set.indicator_of_notMem hy', norm_zero]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) y
      · exact (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const hball.ne)
      · refine Eventually.of_forall fun y => ?_
        by_cases hy : dist y x < ρ
        · rw [Set.indicator_of_mem (show y ∈ Metric.ball x ρ from hy)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT hy] with ρ' hρ'
          exact (Set.indicator_of_mem (show y ∈ Metric.ball x ρ' from hρ'.1) g).symm
        · rw [Set.indicator_of_notMem (show y ∉ Metric.ball x ρ from hy)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ρ' hρ'
          exact (Set.indicator_of_notMem
            (show y ∉ Metric.ball x ρ' from fun h => hy (lt_trans h hρ')) g).symm
    have hA : Tendsto (fun ρ' => (μ (Metric.ball x ρ')).toReal) (𝓝[<] ρ)
        (𝓝 (μ (Metric.ball x ρ)).toReal) := by
      have := key (1 : EuclideanSpace ℝ (Fin N) → ℝ) aestronglyMeasurable_one (Eventually.of_forall fun _ => by simp)
      simpa only [integral_indicator_one measurableSet_ball, measureReal_def] using this
    have hB : Tendsto (fun ρ' => ∫ y in Metric.ball x ρ', ν y ∂μ) (𝓝[<] ρ)
        (𝓝 (∫ y in Metric.ball x ρ, ν y ∂μ)) := by
      have := key ν hν (by filter_upwards [hν1] with y hy using hy.le)
      simpa only [integral_indicator measurableSet_ball] using this
    by_cases h0 : (μ (Metric.ball x ρ)).toReal = 0
    · have hμ0 : μ (Metric.ball x ρ) = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h | h
        · exact h
        · exact absurd h hball.ne
      have hz : ∀ ρ' ≤ ρ, ((μ (Metric.ball x ρ')).toReal⁻¹ • ∫ y in Metric.ball x ρ', ν y ∂μ) = 0 := by
        intro ρ' hρ'
        have : μ (Metric.ball x ρ') = 0 := measure_mono_null (Metric.ball_subset_ball hρ') hμ0
        simp [this]
      rw [hz ρ le_rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ' hρ'
      exact (hz ρ' (le_of_lt hρ')).symm
    · exact (hA.inv₀ h0).smul hB
  have hne : (Filter.comap (fun q : ℚ => (q : ℝ)) (𝓝[>] (0 : ℝ))).NeBot := by
    rw [Filter.comap_neBot_iff]
    intro t ht
    obtain ⟨δ, hδ, hδt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ht
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (Set.mem_Ioi.1 hδ)
    exact ⟨q, hδt ⟨hq1, hq2⟩⟩
  have hset : {x | x ∈ U ∧ ∃ v, Tendsto (fun ρ : ℝ ↦ (μ (Metric.ball x ρ)).toReal⁻¹ • ∫ y in Metric.ball x ρ, ν y ∂μ) (𝓝[>] 0) (𝓝 v) ∧ ‖v‖ = 1} = U ∩
      ({x | ∃ c, Tendsto (fun q : ℚ => (μ (Metric.ball x (q : ℝ))).toReal⁻¹ • ∫ y in Metric.ball x (q : ℝ), ν y ∂μ)
          (Filter.comap (fun q : ℚ => (q : ℝ)) (𝓝[>] (0 : ℝ))) (𝓝 c)} ∩
        {x | ‖limUnder (Filter.comap (fun q : ℚ => (q : ℝ)) (𝓝[>] (0 : ℝ)))
          (fun q : ℚ => (μ (Metric.ball x (q : ℝ))).toReal⁻¹ • ∫ y in Metric.ball x (q : ℝ), ν y ∂μ)‖ = 1}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hxU, v, hv, hv1⟩
      have hq : Tendsto (fun q : ℚ => (μ (Metric.ball x (q : ℝ))).toReal⁻¹ • ∫ y in Metric.ball x (q : ℝ), ν y ∂μ)
          (Filter.comap (fun q : ℚ => (q : ℝ)) (𝓝[>] (0 : ℝ))) (𝓝 v) := hv.comp tendsto_comap
      exact ⟨hxU, ⟨v, hq⟩, by rw [hq.limUnder_eq]; exact hv1⟩
    · rintro ⟨hxU, ⟨c, hc⟩, hc1⟩
      rw [hc.limUnder_eq] at hc1
      refine ⟨hxU, c, ?_, hc1⟩
      obtain ⟨r, hr, hcont⟩ := hleft x hxU
      rw [Metric.nhds_basis_closedBall.tendsto_right_iff]
      intro ε hε
      obtain ⟨t, ht, hts⟩ :=
        Filter.mem_comap.1 ((Metric.nhds_basis_closedBall.tendsto_right_iff.1 hc) ε hε)
      obtain ⟨δ, hδ, hδt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ht
      filter_upwards [Ioo_mem_nhdsGT (lt_min (Set.mem_Ioi.1 hδ) hr)] with ρ hρ
      have hρδ : ρ < δ := hρ.2.trans_le (min_le_left _ _)
      have hρr : ρ < r := hρ.2.trans_le (min_le_right _ _)
      have : (Filter.comap (fun q : ℚ => (q : ℝ)) (𝓝[<] ρ)).NeBot := by
        rw [Filter.comap_neBot_iff]
        intro s hs
        obtain ⟨a, ha, has⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hs
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (Set.mem_Iio.1 ha)
        exact ⟨q, has ⟨hq1, hq2⟩⟩
      refine Metric.isClosed_closedBall.mem_of_tendsto
        ((hcont ρ hρ.1 hρr).comp (tendsto_comap (f := fun q : ℚ => (q : ℝ)))) ?_
      filter_upwards [Filter.preimage_mem_comap (Ioo_mem_nhdsLT hρ.1)] with q hq
      exact hts (hδt ⟨hq.1, hq.2.trans hρδ⟩)
  rw [hset]
  refine hU.measurableSet.inter (MeasurableSet.inter ?_ ?_)
  · exact StronglyMeasurable.measurableSet_exists_tendsto fun q : ℚ => (hmeas q).stronglyMeasurable
  · exact (StronglyMeasurable.limUnder fun q : ℚ => (hmeas q).stronglyMeasurable).measurable.norm
      (measurableSet_singleton 1)

private theorem ae_tendsto_ballAverage : ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsFiniteMeasure μ → Integrable f μ → ∀ᵐ x ∂μ, Tendsto (fun ρ : ℝ ↦ (μ (Metric.ball x ρ)).toReal⁻¹ • ∫ y in Metric.ball x ρ, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  intro N μ f hμ hf
  filter_upwards [VitaliFamily.ae_tendsto_average (Besicovitch.vitaliFamily μ) hf.locallyIntegrable]
    with x hx
  have hc : Tendsto (fun r : ℝ ↦ ⨍ y in Metric.closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) :=
    hx.comp (Besicovitch.tendsto_filterAt μ x)
  refine (closed_nhds_basis (f x)).tendsto_right_iff.2 fun F ⟨hF, hFc⟩ ↦ ?_
  obtain ⟨δ, hδ, hδF⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (hc.eventually_mem hF)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ρ ⟨hρ, hρδ⟩
  rcases eq_or_ne (μ (Metric.ball x ρ)) 0 with h0 | hne
  · have h1 : (μ (Metric.ball x ρ)).toReal⁻¹ • ∫ y in Metric.ball x ρ, f y ∂μ = 0 := by
      rw [h0, ENNReal.toReal_zero, inv_zero, zero_smul]
    have h2 : ⨍ y in Metric.closedBall x (ρ / 2), f y ∂μ = 0 := by
      rw [setAverage_eq, measureReal_def,
        measure_mono_null (Metric.closedBall_subset_ball (half_lt_self hρ)) h0,
        ENNReal.toReal_zero, inv_zero, zero_smul]
    rw [id, h1, ← h2]
    exact hδF ⟨half_pos hρ, (half_lt_self hρ).trans hρδ⟩
  · obtain ⟨u, hu_mono, hu_mem, hu_lim⟩ := exists_seq_strictMono_tendsto' (half_lt_self hρ)
    have hU : ⋃ n, Metric.closedBall x (u n) = Metric.ball x ρ := by
      refine Subset.antisymm (iUnion_subset fun n ↦ Metric.closedBall_subset_ball (hu_mem n).2) ?_
      intro y hy
      obtain ⟨n, hn⟩ := (hu_lim.eventually (lt_mem_nhds (Metric.mem_ball.1 hy))).exists
      exact mem_iUnion.2 ⟨n, Metric.mem_closedBall.2 hn.le⟩
    have hmono : Monotone fun n ↦ Metric.closedBall x (u n) :=
      fun m n hmn ↦ Metric.closedBall_subset_closedBall (hu_mono.monotone hmn)
    have hmeas : Tendsto (fun n ↦ (μ (Metric.closedBall x (u n))).toReal⁻¹) atTop
        (𝓝 (μ (Metric.ball x ρ)).toReal⁻¹) := by
      refine ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ?_).inv₀
        (ENNReal.toReal_ne_zero.2 ⟨hne, measure_ne_top μ _⟩)
      rw [← hU]
      exact tendsto_measure_iUnion_atTop hmono
    have hint : Tendsto (fun n ↦ ∫ y in Metric.closedBall x (u n), f y ∂μ) atTop
        (𝓝 (∫ y in Metric.ball x ρ, f y ∂μ)) := by
      rw [← hU]
      exact tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_closedBall) hmono
        hf.integrableOn
    refine hFc.mem_of_tendsto (hmeas.smul hint) (Eventually.of_forall fun n ↦ ?_)
    simpa only [setAverage_eq, measureReal_def] using
      hδF ⟨(half_pos hρ).trans (hu_mem n).1, (hu_mem n).2.trans hρδ⟩

private theorem measurableSet_reducedBoundary : ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → μ Uᶜ = 0 → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K < ∞) → AEStronglyMeasurable ν μ → (∀ᵐ y ∂μ, ‖ν y‖ = 1) → MeasurableSet (reducedBoundary U μ ν) := by
  intro N U μ ν hU hUc hfin hν hν1
  have hset : reducedBoundary U μ ν = μ.support ∩ {x | x ∈ U ∧ ∃ v, Tendsto
      (fun ρ : ℝ ↦ (μ (Metric.ball x ρ)).toReal⁻¹ • ∫ y in Metric.ball x ρ, ν y ∂μ) (𝓝[>] 0)
        (𝓝 v) ∧ ‖v‖ = 1} := by
    ext x
    constructor
    · rintro ⟨hxU, hG, v, hv, hv1⟩
      exact ⟨mem_support_of_eventually_measure_ball_ne_zero (hG.mono fun _ h ↦ h.1), hxU, v,
        (tendsto_normalAverage_iff hG).1 hv, hv1⟩
    · rintro ⟨hxs, hxU, v, hv, hv1⟩
      have hG := eventually_measure_ball_of_mem_support hU hfin hxU hxs
      exact ⟨hxU, hG, v, (tendsto_normalAverage_iff hG).2 hv, hv1⟩
  rw [hset]
  exact μ.isClosed_support.measurableSet.inter
    (measurableSet_setOf_tendsto_ballAverage N U μ ν hU hUc hfin hν hν1)

private theorem exists_open_exhaustion_closure_compact : ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))), IsOpen U → ∃ W : ℕ → Set (EuclideanSpace ℝ (Fin N)), (∀ i, IsOpen (W i) ∧ IsCompact (closure (W i)) ∧ closure (W i) ⊆ U) ∧ ⋃ i, W i = U := by
  intro N U hU
  have hKU : ∀ (i : ℕ) (y : EuclideanSpace ℝ (Fin N)), (i : ℝ≥0∞)⁻¹ ≤ Metric.infEDist y Uᶜ → y ∈ U := by
    intro i y hy
    by_contra hyU
    rw [Metric.infEDist_zero_of_mem hyU, nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at hy
    exact ENNReal.natCast_ne_top i hy
  refine ⟨fun i ↦ {y | ‖y‖ < (i : ℝ) ∧ (i : ℝ≥0∞)⁻¹ < Metric.infEDist y Uᶜ}, fun i ↦ ?_, ?_⟩
  · have hK : closure {y : EuclideanSpace ℝ (Fin N) | ‖y‖ < (i : ℝ) ∧ (i : ℝ≥0∞)⁻¹ < Metric.infEDist y Uᶜ} ⊆
        {y | ‖y‖ ≤ (i : ℝ) ∧ (i : ℝ≥0∞)⁻¹ ≤ Metric.infEDist y Uᶜ} :=
      closure_minimal (fun y hy ↦ ⟨hy.1.le, hy.2.le⟩) (by
        rw [ofPred_and]
        exact (isClosed_le continuous_norm continuous_const).inter
          (isClosed_le continuous_const Metric.continuous_infEDist))
    refine ⟨IsOpen.inter (s := {y : EuclideanSpace ℝ (Fin N) | ‖y‖ < (i : ℝ)})
      (t := {y | (i : ℝ≥0∞)⁻¹ < Metric.infEDist y Uᶜ}) (isOpen_lt continuous_norm continuous_const)
      (isOpen_lt continuous_const Metric.continuous_infEDist), ?_, fun y hy ↦ hKU i y (hK hy).2⟩
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (i : ℝ)).of_isClosed_subset isClosed_closure
      fun y hy ↦ mem_closedBall_zero_iff.2 (hK hy).1
  · refine Subset.antisymm (iUnion_subset fun i y hy ↦ hKU i y hy.2.le) fun y hy ↦ ?_
    have hd : Metric.infEDist y Uᶜ ≠ 0 := fun h ↦
      (Metric.mem_iff_infEDist_zero_of_closed hU.isClosed_compl).2 h hy
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hd
    obtain ⟨m, hm⟩ := exists_nat_gt ‖y‖
    refine mem_iUnion.2 ⟨max k m + 1, hm.trans_le ?_, lt_of_le_of_lt ?_ hk⟩
    · exact_mod_cast (le_max_right k m).trans (Nat.le_succ _)
    · exact ENNReal.inv_le_inv.2 (by exact_mod_cast (le_max_left k m).trans (Nat.le_succ _))

private theorem measure_compl_reducedBoundary : ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → μ Uᶜ = 0 → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K < ∞) → AEStronglyMeasurable ν μ → (∀ᵐ y ∂μ, ‖ν y‖ = 1) → μ (reducedBoundary U μ ν)ᶜ = 0 := by
  intro N U μ ν hU hUc hK hν hν1
  obtain ⟨W, hW, hWU⟩ := exists_open_exhaustion_closure_compact N U hU
  have hWo : ∀ i, IsOpen (W i) := fun i ↦ (hW i).1
  have hWfin : ∀ i, μ (W i) < ∞ := fun i ↦
    (measure_mono subset_closure).trans_lt (hK _ (hW i).2.1 (hW i).2.2)
  have hdiff : ∀ i, ∀ᵐ x ∂μ, x ∈ W i →
      Tendsto (fun ρ : ℝ ↦ ((μ.restrict (W i)) (Metric.ball x ρ)).toReal⁻¹ •
        ∫ y in Metric.ball x ρ, ν y ∂(μ.restrict (W i))) (𝓝[>] 0) (𝓝 (ν x)) := by
    intro i
    have hfin : IsFiniteMeasure (μ.restrict (W i)) := isFiniteMeasure_restrict.2 (hWfin i).ne
    have hint : Integrable ν (μ.restrict (W i)) :=
      Integrable.of_bound hν.restrict 1 (ae_restrict_of_ae (hν1.mono fun y hy ↦ hy.le))
    exact (ae_restrict_iff' (hWo i).measurableSet).1
      (ae_tendsto_ballAverage N (μ.restrict (W i)) ν hfin hint)
  have hUae : ∀ᵐ x ∂μ, x ∈ U :=
    (measure_eq_zero_iff_ae_notMem.1 hUc).mono fun x hx ↦ notMem_compl_iff.1 hx
  have hsupp : ∀ᵐ x ∂μ, x ∈ μ.support :=
    (measure_eq_zero_iff_ae_notMem.1 μ.measure_compl_support).mono fun x hx ↦
      notMem_compl_iff.1 hx
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_all_iff.2 hdiff, hUae, hν1, hsupp] with x hxdiff hxU hx1 hxs
  rw [notMem_compl_iff]
  obtain ⟨i, hi⟩ := mem_iUnion.1 (show x ∈ ⋃ i, W i by rwa [hWU])
  obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.1 (hWo i) x hi
  have hG := eventually_measure_ball_of_mem_support hU hK hxU hxs
  refine ⟨hxU, hG, ν x, (tendsto_normalAverage_iff hG).2 ((hxdiff i hi).congr' ?_), hx1⟩
  filter_upwards [Ioo_mem_nhdsGT hR] with ρ hρ
  have hsub : Metric.ball x ρ ⊆ W i := (Metric.ball_subset_ball hρ.2.le).trans hRW
  simp only [Measure.restrict_eq_self μ hsub, Measure.restrict_restrict_of_subset hsub]

private theorem HasApproxTangentPlaneWithMultiplicity.restrict_of_isOpen : ∀ (n N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (W : Set (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (θ : ℝ), IsOpen W → x ∈ W → HasApproxTangentPlaneWithMultiplicity n μ x P θ → HasApproxTangentPlaneWithMultiplicity n (μ.restrict W) x P θ := by
  intro n N μ W x P θ hW hxW hP
  refine ⟨hP.1, fun f ↦ ?_⟩
  obtain ⟨R, hR, hf⟩ : ∃ R > 0, ∀ z, R ≤ ‖z‖ → f z = 0 := by
    obtain ⟨R₀, hR₀⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
    refine ⟨max R₀ 0 + 1, by positivity, fun z hz ↦ ?_⟩
    by_contra hfz
    have := mem_closedBall_zero_iff.1 (hR₀ (subset_tsupport _ hfz))
    linarith [le_max_left R₀ 0]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW x hxW
  refine (hP.2 f).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hR)] with r hr
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro y hy
  apply hf
  have hyx : δ ≤ ‖y - x‖ := by
    by_contra h
    exact hy (hball (by rw [Metric.mem_ball, dist_eq_norm]; linarith))
  have hrR : r * R < δ := (lt_div_iff₀ hR).1 hr.2
  rw [blowUp, norm_smul, norm_inv, Real.norm_of_nonneg hr.1.le, le_inv_mul_iff₀ hr.1]
  linarith

private theorem tendsto_measure_closedBall_of_tendsto_integral_plane : ∀ (n N : ℕ) (ν : ℝ → Measure (EuclideanSpace ℝ (Fin N))) (P : Submodule ℝ (EuclideanSpace ℝ (Fin N))), finrank ℝ P = n → (∀ᶠ r in 𝓝[>] (0 : ℝ), ν r (Metric.closedBall 0 2) < ∞) → (∀ f : C_c(EuclideanSpace ℝ (Fin N), ℝ), Tendsto (fun r : ℝ ↦ ∫ y, f y ∂(ν r)) (𝓝[>] 0) (𝓝 (∫ y in (P : Set (EuclideanSpace ℝ (Fin N))), f y ∂μHE[n]))) → Tendsto (fun r : ℝ ↦ ν r (Metric.closedBall 0 1)) (𝓝[>] 0) (𝓝 (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) := by
  intro n N ν P hP hfin hlim
  have hω : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ∞ := measure_ball_lt_top.ne
  set ω : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hplane : ∀ s : ℝ, 0 < s → (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (P : Set (EuclideanSpace ℝ (Fin N)))
      (Metric.closedBall 0 s) = ENNReal.ofReal (s ^ n) * ω := by
    intro s hs
    rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
    have h := plane_measure_closedBall N n ⟨P, hP⟩ s hs.le
    rw [← volume_ball_zero_one_eq_realUnitBallVolume, ← ENNReal.ofReal_pow hs.le, mul_comm] at h
    exact h
  have hcut : ∀ a b : ℝ, 0 < a → a < b → ∃ φ : C_c(EuclideanSpace ℝ (Fin N), ℝ), (∀ y, 0 ≤ φ y) ∧ (∀ y, φ y ≤ 1) ∧
      (∀ y : EuclideanSpace ℝ (Fin N), ‖y‖ ≤ a → φ y = 1) ∧ ∀ y : EuclideanSpace ℝ (Fin N), b < ‖y‖ → φ y = 0 := by
    intro a b ha hab
    let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨a, b, ha, hab⟩
    refine ⟨⟨⟨β, β.continuous⟩, β.hasCompactSupport⟩, fun y ↦ β.nonneg' y,
      fun y ↦ β.le_one (x := y), fun y hy ↦ β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy),
      fun y hy ↦ β.zero_of_le_dist ?_⟩
    rw [dist_zero_right]
    exact hy.le
  have key : ∀ (μ : Measure (EuclideanSpace ℝ (Fin N))) (φ : C_c(EuclideanSpace ℝ (Fin N), ℝ)) (a b : ℝ),
      μ (Metric.closedBall 0 b) ≠ ∞ → (∀ y, 0 ≤ φ y) → (∀ y, φ y ≤ 1) →
      (∀ y : EuclideanSpace ℝ (Fin N), ‖y‖ ≤ a → φ y = 1) → (∀ y : EuclideanSpace ℝ (Fin N), b < ‖y‖ → φ y = 0) →
      μ (Metric.closedBall 0 a) ≤ ENNReal.ofReal (∫ y, φ y ∂μ) ∧
        ENNReal.ofReal (∫ y, φ y ∂μ) ≤ μ (Metric.closedBall 0 b) := by
    intro μ φ a b hb h0 h1 ha hb'
    have hle : ∫⁻ y, ENNReal.ofReal (φ y) ∂μ ≤ μ (Metric.closedBall 0 b) := by
      rw [← lintegral_indicator_one measurableSet_closedBall]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) b
      · rw [indicator_of_mem hy, Pi.one_apply]
        exact ENNReal.ofReal_le_one.2 (h1 y)
      · rw [hb' y (not_le.1 (mt mem_closedBall_zero_iff.2 hy)), ENNReal.ofReal_zero]
        exact zero_le
    have hge : μ (Metric.closedBall 0 a) ≤ ∫⁻ y, ENNReal.ofReal (φ y) ∂μ := by
      rw [← lintegral_indicator_one measurableSet_closedBall]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) a
      · rw [indicator_of_mem hy, Pi.one_apply, ha y (mem_closedBall_zero_iff.1 hy),
          ENNReal.ofReal_one]
      · rw [indicator_of_notMem hy]
        exact zero_le
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0)
      (map_continuous φ).aestronglyMeasurable, ENNReal.ofReal_toReal (ne_top_of_le_ne_top hb hle)]
    exact ⟨hge, hle⟩
  have hpow : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (s ^ n) * ω) (𝓝 1) (𝓝 ω) := by
    have h := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal ((continuous_pow n).tendsto (1 : ℝ))) (Or.inr hω)
    rwa [one_pow, ENNReal.ofReal_one, one_mul] at h
  have hsub : Tendsto (fun τ : ℝ ↦ 1 - τ) (𝓝[>] 0) (𝓝 1) :=
    ((continuous_sub_left (1 : ℝ)).tendsto' 0 1 (sub_zero 1)).mono_left nhdsWithin_le_nhds
  have hadd : Tendsto (fun τ : ℝ ↦ 1 + τ) (𝓝[>] 0) (𝓝 1) :=
    ((show Continuous fun τ : ℝ ↦ 1 + τ from continuous_const.add continuous_id).tendsto' 0 1
      (add_zero 1)).mono_left nhdsWithin_le_nhds
  rw [tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨τ, hτc, hτ0, hτ1⟩ := (((hpow.comp hsub).eventually (lt_mem_nhds hc)).and
      (Ioo_mem_nhdsGT one_pos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 1)).exists
    obtain ⟨g, hg0, hg1, hga, hgb⟩ := hcut (1 - τ) 1 (by linarith) (by linarith)
    have hPg := (key ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (P : Set (EuclideanSpace ℝ (Fin N)))) g (1 - τ) 1
      (by rw [hplane 1 one_pos]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω)
      hg0 hg1 hga hgb).1
    rw [hplane (1 - τ) (by linarith)] at hPg
    filter_upwards [(ENNReal.tendsto_ofReal (hlim g)).eventually (lt_mem_nhds (hτc.trans_le hPg)),
      hfin] with r hr hr2
    exact hr.trans_le (key (ν r) g (1 - τ) 1
      ((measure_mono (Metric.closedBall_subset_closedBall one_le_two)).trans_lt hr2).ne
      hg0 hg1 hga hgb).2
  · obtain ⟨τ, hτc, hτ0, hτ1⟩ := (((hpow.comp hadd).eventually (gt_mem_nhds hc)).and
      (Ioo_mem_nhdsGT one_pos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 1)).exists
    obtain ⟨f, hf0, hf1, hfa, hfb⟩ := hcut 1 (1 + τ) one_pos (by linarith)
    have hPf := (key ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (P : Set (EuclideanSpace ℝ (Fin N)))) f 1 (1 + τ)
      (by rw [hplane (1 + τ) (by linarith)]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω)
      hf0 hf1 hfa hfb).2
    rw [hplane (1 + τ) (by linarith)] at hPf
    filter_upwards [(ENNReal.tendsto_ofReal (hlim f)).eventually (gt_mem_nhds (hPf.trans_lt hτc)),
      hfin] with r hr hr2
    exact (key (ν r) f 1 (1 + τ)
      ((measure_mono (Metric.closedBall_subset_closedBall (by linarith))).trans_lt hr2).ne
      hf0 hf1 hfa hfb).1.trans_lt hr

private theorem HasApproxTangentPlaneWithMultiplicity.tendsto_measure_closedBall_div : ∀ (n N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin N))), (∃ δ : ℝ, 0 < δ ∧ μ (Metric.closedBall x δ) < ∞) → HasApproxTangentPlaneWithMultiplicity n μ x P 1 → Tendsto (fun ρ : ℝ ↦ μ (Metric.closedBall x ρ) / ENNReal.ofReal (ρ ^ n)) (𝓝[>] 0) (𝓝 (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) := by
  intro n N μ x P ⟨δ, hδ, hδμ⟩ hP
  have hη : ∀ r, Measurable (blowUp x r) := fun r ↦ by
    unfold blowUp
    fun_prop
  let ν : ℝ → Measure (EuclideanSpace ℝ (Fin N)) := fun r ↦ (ENNReal.ofReal (r ^ n))⁻¹ • μ.map (blowUp x r)
  have hν : ∀ r : ℝ, 0 < r → ∀ R : ℝ,
      ν r (Metric.closedBall 0 R) = μ (Metric.closedBall x (r * R)) / ENNReal.ofReal (r ^ n) := by
    intro r hr R
    have hpre : blowUp x r ⁻¹' Metric.closedBall 0 R = Metric.closedBall x (r * R) := by
      ext y
      rw [mem_preimage, mem_closedBall_zero_iff, mem_closedBall_iff_norm, blowUp, norm_smul,
        norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀ hr]
    rw [smul_apply, Measure.map_apply (hη r) Metric.isClosed_closedBall.measurableSet,
      hpre, smul_eq_mul, ENNReal.div_eq_inv_mul]
  have hfin : ∀ᶠ r in 𝓝[>] (0 : ℝ), ν r (Metric.closedBall 0 2) < ∞ := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with r hr
    rw [hν r hr.1]
    refine ENNReal.div_lt_top ?_ (ENNReal.ofReal_pos.2 (pow_pos hr.1 n)).ne'
    refine ((measure_mono (Metric.closedBall_subset_closedBall ?_)).trans_lt hδμ).ne
    linarith [hr.2]
  have hlim : ∀ f : C_c(EuclideanSpace ℝ (Fin N), ℝ), Tendsto (fun r : ℝ ↦ ∫ y, f y ∂(ν r)) (𝓝[>] 0)
      (𝓝 (∫ y in (P : Set (EuclideanSpace ℝ (Fin N))), f y ∂μHE[n])) := by
    intro f
    have hf := hP.2 f
    rw [one_mul] at hf
    refine hf.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [integral_smul_measure, integral_map (hη r).aemeasurable
      (map_continuous f).aestronglyMeasurable, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (pow_nonneg hr.le n), smul_eq_mul]
  refine (tendsto_measure_closedBall_of_tendsto_integral_plane n N ν P hP.1 hfin hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [hν r hr, mul_one]

private theorem HasApproximateTangentSpaceAt.tendsto_euclideanHausdorffMeasure_inter_closedBall_div : ∀ (n N : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin N))), (∃ δ : ℝ, 0 < δ ∧ μHE[n] (M ∩ Metric.closedBall x δ) < ∞) → HasApproximateTangentSpaceAt n M x P → Tendsto (fun ρ : ℝ ↦ μHE[n] (M ∩ Metric.closedBall x ρ) / ENNReal.ofReal (ρ ^ n)) (𝓝[>] 0) (𝓝 (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) := by
  intro n N M x P ⟨δ, hδ, hMδ⟩ hP
  have hscale : ∀ r : ℝ, 0 < r → ∀ B : Set (EuclideanSpace ℝ (Fin N)),
      μHE[n] (blowUp x r '' B) = μHE[n] B / ENNReal.ofReal (r ^ n) := by
    intro r hr B
    have himage :
        blowUp x r '' B = (fun z ↦ r⁻¹ • z) '' (IsometryEquiv.subRight x '' B) := by
      rw [Set.image_image]
      rfl
    rw [himage, Set.image_smul, Measure.euclideanHausdorffMeasure_smul₀ n (inv_ne_zero hr.ne'),
      (IsometryEquiv.subRight x).isometry.euclideanHausdorffMeasure_image, ENNReal.smul_def,
      smul_eq_mul, div_eq_mul_inv, mul_comm, ← ENNReal.ofReal_inv_of_pos (pow_pos hr n), ← inv_pow,
      ENNReal.ofReal_pow (inv_nonneg.2 hr.le), ENNReal.coe_pow, ← eNorm_eq_nnNorm,
      Real.eNorm_eq_ofReal (inv_nonneg.2 hr.le)]
  have hpre : ∀ r : ℝ, 0 < r → ∀ R : ℝ,
      blowUp x r ⁻¹' Metric.closedBall 0 R = Metric.closedBall x (r * R) := by
    intro r hr R
    ext y
    rw [Set.mem_preimage, Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right,
      dist_eq_norm, blowUp, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
  have hball : ∀ r : ℝ, 0 < r → ∀ R : ℝ,
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (blowUp x r '' M) (Metric.closedBall 0 R) =
        μHE[n] (M ∩ Metric.closedBall x (r * R)) / ENNReal.ofReal (r ^ n) := by
    intro r hr R
    rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, Set.inter_comm,
      ← Set.image_inter_preimage, hpre r hr R, hscale r hr]
  have hfin : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (blowUp x r '' M) (Metric.closedBall 0 2) < ∞ := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with r hr
    rw [hball r hr.1 2]
    refine ENNReal.div_lt_top (ne_top_of_le_ne_top hMδ.ne (measure_mono ?_))
      (ENNReal.ofReal_pos.2 (pow_pos hr.1 n)).ne'
    exact Set.inter_subset_inter_right _
      (Metric.closedBall_subset_closedBall (by linarith [hr.2]))
  refine (tendsto_measure_closedBall_of_tendsto_integral_plane n N
    (fun r ↦ (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (blowUp x r '' M)) P hP.1 hfin hP.2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [hball r hr 1, mul_one]

private theorem euclideanHausdorffMeasure_le_of_tendsto_density : ∀ (n N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (A : Set (EuclideanSpace ℝ (Fin N))), (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → μ K < ∞) → (∀ x ∈ A, Tendsto (fun ρ : ℝ ↦ μ (Metric.closedBall x ρ) / ENNReal.ofReal (ρ ^ n)) (𝓝[>] 0) (𝓝 (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)))) → μHE[n] A ≤ μ A := by
  intro n N μ A hμK hdens
  have : IsFiniteMeasureOnCompacts μ := ⟨hμK⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hω0 : realUnitBallVolume (n : ℝ) ≠ 0 := (realUnitBallVolume_pos hn).ne'
  have hωt : realUnitBallVolume (n : ℝ) ≠ ∞ := realUnitBallVolume_ne_top _
  have hH : hausdorffOuterMeasure (X := EuclideanSpace ℝ (Fin N)) (n : ℝ) A = μHE[n] A := by
    rw [← normalizedHausdorffMeasureReal_toOuterMeasure hn,
      HausdorffMeasure.normalizedHausdorffMeasureReal_nat_eq_euclideanHausdorffMeasure]
    rfl
  have hborel : borel (EuclideanSpace ℝ (Fin N)) ≤ μ.toOuterMeasure.caratheodory := by
    rw [← BorelSpace.measurable_eq]
    exact le_toOuterMeasure_caratheodory μ
  rw [← hH, A.measure_eq_iInf_isOpen μ]
  refine le_iInf₂ fun V hAV ↦ le_iInf fun hV ↦ ?_
  have hden : ∀ x ∈ A, (1 : ℝ≥0∞) ≤ dimensionalUpperDensity μ.toOuterMeasure n V x := by
    intro x hx
    have hlim : Tendsto (dimensionalDensityQuotient μ.toOuterMeasure n V x) (𝓝[>] 0)
        (𝓝 1) := by
      have h := ENNReal.Tendsto.div_const (hdens x hx) (Or.inr hω0)
      rw [volume_ball_zero_one_eq_realUnitBallVolume, ENNReal.div_self hω0 hωt] at h
      refine h.congr' ?_
      obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV x (hAV hx)
      filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with r hr
      have hsub : Metric.closedBall x r ⊆ V :=
        (Metric.closedBall_subset_ball (hr.2.trans (half_lt_self hε))).trans hεV
      rw [dimensionalDensityQuotient, Measure.toOuterMeasure_apply, inter_eq_right.2 hsub,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hr.1.le]
      simp only [div_eq_mul_inv]
      rw [ENNReal.mul_inv (Or.inl hω0) (Or.inl hωt)]
      ring
    exact hlim.limsup_eq.ge
  have h := mul_hausdorffOuterMeasure_le_of_le_dimensionalUpperDensity μ.toOuterMeasure
    hborel hn A V 1 hden
  rwa [one_mul] at h

private theorem measure_le_mul_hausdorffMeasure_of_closedBall_le : ∀ (n N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (B : Set (EuclideanSpace ℝ (Fin N))) (c : ℝ≥0∞) (δ : ℝ), c ≠ 0 → c ≠ ∞ → 0 < δ → (∀ x ∈ B, ∀ ρ : ℝ, 0 < ρ → ρ < δ → μ (Metric.closedBall x ρ) ≤ c * ENNReal.ofReal (ρ ^ n)) → μ B ≤ c * μH[(n : ℝ)] B := by
  intro n N μ B c δ hc0 hctop hδ hball
  let ν : OuterMeasure (EuclideanSpace ℝ (Fin N)) := OuterMeasure.restrict B μ.toOuterMeasure
  have hle : ν ≤ OuterMeasure.mkMetric (c • fun t : ℝ≥0∞ => t ^ (n : ℝ)) := by
    refine OuterMeasure.le_mkMetric _ ν (ENNReal.ofReal (δ / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hδ)) ?_
    intro s hs
    change μ.toOuterMeasure.restrict B s ≤ _
    rw [OuterMeasure.restrict_apply, Measure.toOuterMeasure_apply]
    rcases (s ∩ B).eq_empty_or_nonempty with hempty | ⟨x, hxs, hxB⟩
    · simp [hempty]
    have hdfin : Metric.ediam s ≠ ∞ := (hs.trans_lt ENNReal.ofReal_lt_top).ne
    set d : ℝ := (Metric.ediam s).toReal with hd
    have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
    have hdediam : ENNReal.ofReal d = Metric.ediam s := ENNReal.ofReal_toReal hdfin
    have hdδ : d < δ := by
      have : d ≤ δ / 2 := ENNReal.toReal_le_of_le_ofReal (by linarith) hs
      linarith
    have hlim : Tendsto (fun ρ : ℝ => c * ENNReal.ofReal (ρ ^ n)) (𝓝[>] d)
        (𝓝 (c * ENNReal.ofReal (d ^ n))) := by
      have : Tendsto (fun ρ : ℝ => ENNReal.ofReal (ρ ^ n)) (𝓝[>] d)
          (𝓝 (ENNReal.ofReal (d ^ n))) :=
        ((ENNReal.continuous_ofReal.comp (continuous_pow n)).tendsto d).mono_left
          nhdsWithin_le_nhds
      exact ENNReal.Tendsto.const_mul this (Or.inr hctop)
    have hmass : μ (s ∩ B) ≤ c * ENNReal.ofReal (d ^ n) := by
      apply ge_of_tendsto hlim
      filter_upwards [Ioo_mem_nhdsGT hdδ] with ρ hρ
      have hρ0 : 0 < ρ := hd0.trans_lt hρ.1
      have hsub : s ∩ B ⊆ Metric.closedBall x ρ := by
        intro y hy
        rw [Metric.mem_closedBall]
        have h1 : edist y x ≤ Metric.ediam s := Metric.edist_le_ediam_of_mem hy.1 hxs
        have h2 : dist y x ≤ d := by
          rw [dist_edist]
          exact ENNReal.toReal_mono hdfin h1
        linarith [hρ.1]
      exact (measure_mono hsub).trans (hball x hxB ρ hρ0 hρ.2)
    calc μ (s ∩ B) ≤ c * ENNReal.ofReal (d ^ n) := hmass
      _ = (c • fun t : ℝ≥0∞ => t ^ (n : ℝ)) (Metric.ediam s) := by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← hdediam, ENNReal.ofReal_pow hd0, ENNReal.rpow_natCast]
  have h := hle B
  change μ.toOuterMeasure.restrict B B ≤ _ at h
  rw [OuterMeasure.restrict_apply, inter_self, OuterMeasure.mkMetric_smul _ hctop hc0,
    smul_apply, smul_eq_mul] at h
  calc μ B ≤ c * OuterMeasure.mkMetric (fun t : ℝ≥0∞ => t ^ (n : ℝ)) B := h
    _ = c * μH[(n : ℝ)] B := by
      rw [Measure.hausdorffMeasure, ← Measure.mkMetric_toOuterMeasure]
      rfl

private theorem volume_unitBall_mul_hausdorffMeasure_eq :
    ∀ (n N : ℕ) (s : Set (EuclideanSpace ℝ (Fin N))),
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * μH[(n : ℝ)] s = 2 ^ n * μHE[n] s := by
  intro n N s
  rw [← HausdorffMeasure.normalizedHausdorffMeasureReal_nat_eq_euclideanHausdorffMeasure n,
    normalizedHausdorffMeasureReal, smul_apply, smul_eq_mul,
    volume_ball_zero_one_eq_realUnitBallVolume, ENNReal.rpow_natCast, ← mul_assoc,
    ENNReal.mul_div_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

private theorem measure_le_two_pow_mul_euclideanHausdorffMeasure_of_tendsto_density : ∀ (n N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (A : Set (EuclideanSpace ℝ (Fin N))), (∀ x ∈ A, Tendsto (fun ρ : ℝ ↦ μ (Metric.closedBall x ρ) / ENNReal.ofReal (ρ ^ n)) (𝓝[>] 0) (𝓝 (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)))) → μ A ≤ 2 ^ n * μHE[n] A := by
  intro n N μ A hdens
  have hω0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
  have hωt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hτ : ∀ τ : ℝ, 0 < τ →
      μ A ≤ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) + ENNReal.ofReal τ) * μH[(n : ℝ)] A := by
    intro τ hτ
    set c : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) + ENNReal.ofReal τ
    have hωc : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) < c :=
      ENNReal.lt_add_right hωt (ENNReal.ofReal_pos.mpr hτ).ne'
    have hc0 : c ≠ 0 := (zero_le.trans_lt hωc).ne'
    have hct : c ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hωt, ENNReal.ofReal_ne_top⟩
    let Aj : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun j => {x | x ∈ A ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 1 / ((j : ℝ) + 1) →
      μ (Metric.closedBall x ρ) ≤ c * ENNReal.ofReal (ρ ^ n)}
    have hmono : Monotone Aj := by
      intro j k hjk x hx
      refine ⟨hx.1, fun ρ hρ0 hρ => hx.2 ρ hρ0 (hρ.trans_le ?_)⟩
      gcongr
    have hunion : A = ⋃ j, Aj j := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun j x hx => hx.1)
      obtain ⟨ε, hε, hεsub⟩ :=
        mem_nhdsGT_iff_exists_Ioo_subset.mp ((hdens x hx).eventually (gt_mem_nhds hωc))
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (mem_Ioi.mp hε)
      refine mem_iUnion.mpr ⟨j, hx, fun ρ hρ0 hρ => ?_⟩
      have hlt : μ (Metric.closedBall x ρ) / ENNReal.ofReal (ρ ^ n) < c :=
        hεsub ⟨hρ0, hρ.trans hj⟩
      exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (pow_pos hρ0 n)).ne'
        ENNReal.ofReal_ne_top).mp hlt.le
    have hAj : ∀ j, μ (Aj j) ≤ c * μH[(n : ℝ)] A := fun j =>
      (measure_le_mul_hausdorffMeasure_of_closedBall_le n N μ (Aj j) c
        (1 / ((j : ℝ) + 1)) hc0 hct Nat.one_div_pos_of_nat fun x hx => hx.2).trans
        (by gcongr; exact fun x hx => hx.1)
    calc μ A = μ (⋃ j, Aj j) := by rw [← hunion]
      _ = ⨆ j, μ (Aj j) := hmono.measure_iUnion
      _ ≤ c * μH[(n : ℝ)] A := iSup_le hAj
  have hlim : Tendsto (fun τ : ℝ => (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) + ENNReal.ofReal τ) *
      μH[(n : ℝ)] A) (𝓝[>] 0) (𝓝 (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * μH[(n : ℝ)] A)) := by
    have h : Tendsto (fun τ : ℝ => volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) + ENNReal.ofReal τ) (𝓝 0)
        (𝓝 (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) + ENNReal.ofReal 0)) :=
      (continuous_const.add ENNReal.continuous_ofReal).tendsto 0
    rw [ENNReal.ofReal_zero, add_zero] at h
    exact ENNReal.Tendsto.mul_const (h.mono_left nhdsWithin_le_nhds) (Or.inl hω0)
  calc μ A ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * μH[(n : ℝ)] A :=
        ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun τ hτ' => hτ τ hτ')
    _ = 2 ^ n * μHE[n] A :=
        volume_unitBall_mul_hausdorffMeasure_eq n N A

private theorem eq_of_tendsto_density : ∀ (n N : ℕ) (μ σ : Measure (EuclideanSpace ℝ (Fin N))), (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → μ K < ∞) → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → σ K < ∞) → μ ≪ σ → (∀ᵐ x ∂σ, Tendsto (fun ρ : ℝ ↦ μ (Metric.closedBall x ρ) / ENNReal.ofReal (ρ ^ n)) (𝓝[>] 0) (𝓝 (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) ∧ Tendsto (fun ρ : ℝ ↦ σ (Metric.closedBall x ρ) / ENNReal.ofReal (ρ ^ n)) (𝓝[>] 0) (𝓝 (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)))) → μ = σ := by
  intro n N μ σ hμ hσ hac hdens
  have : IsFiniteMeasureOnCompacts μ := ⟨hμ⟩
  have : IsFiniteMeasureOnCompacts σ := ⟨hσ⟩
  have hω₀ : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
  have hω : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hD : μ.rnDeriv σ =ᵐ[σ] 1 := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ σ, hdens] with x hx ⟨hxμ, hxσ⟩
    have hq := ENNReal.Tendsto.div hxμ (Or.inl hω₀) hxσ (Or.inl hω)
    rw [ENNReal.div_self hω₀ hω] at hq
    refine tendsto_nhds_unique hx (hq.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    have hc : ENNReal.ofReal (ρ ^ n) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hρ n)).ne'
    rw [div_eq_mul_inv (μ _), div_eq_mul_inv (σ _)]
    exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.2 hc)
  calc μ = μ.singularPart σ + σ.withDensity (μ.rnDeriv σ) :=
        Measure.haveLebesgueDecomposition_add μ σ
    _ = σ := by
      rw [Measure.singularPart_eq_zero_of_ac hac, zero_add, withDensity_congr_ae hD,
        withDensity_one]

private theorem countablyRectifiable_and_eq_restrict_of_tangentPlane_of_finite : ∀ (n ℓ : ℕ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))), (∀ K : Set (EuclideanSpace ℝ (Fin (n + ℓ))), IsCompact K → μ K < ∞) → MeasurableSet S → μ Sᶜ = 0 → (∀ x ∈ S, ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))), HasApproxTangentPlaneWithMultiplicity n μ x P 1) → CountablyRectifiable n S ∧ μ = (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict S := by
  intro n ℓ S μ hμK hS hμS htan
  have hdens : ∀ x ∈ S, Tendsto (fun ρ : ℝ ↦ μ (Metric.closedBall x ρ) / ENNReal.ofReal (ρ ^ n))
      (𝓝[>] 0) (𝓝 (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) := fun x hx ↦ by
    obtain ⟨P, hP⟩ := htan x hx
    exact HasApproxTangentPlaneWithMultiplicity.tendsto_measure_closedBall_div n (n + ℓ) μ x P
      ⟨1, one_pos, hμK _ (isCompact_closedBall x 1)⟩ hP
  have hHle : ∀ A ⊆ S, μHE[n] A ≤ μ A := fun A hA ↦
    euclideanHausdorffMeasure_le_of_tendsto_density n (n + ℓ) μ A hμK fun x hx ↦ hdens x (hA hx)
  have hμle : ∀ A ⊆ S, μ A ≤ 2 ^ n * μHE[n] A := fun A hA ↦
    measure_le_two_pow_mul_euclideanHausdorffMeasure_of_tendsto_density n (n + ℓ) μ A
      fun x hx ↦ hdens x (hA hx)
  have hCR : CountablyRectifiable n S := by
    have hae : ∀ᵐ x ∂μ, ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (θ : ℝ), 0 < θ ∧
        HasApproxTangentPlaneWithMultiplicity n μ x P θ := by
      filter_upwards [mem_ae_iff.2 hμS] with x hx
      obtain ⟨P, hP⟩ := htan x hx
      exact ⟨P, 1, one_pos, hP⟩
    obtain ⟨R, -, hR, hμR⟩ := exists_countablyRectifiable_carrier_of_ae_approxTangentPlane n ℓ μ hμK hae
    have hSR : μHE[n] (S \ R) = 0 := nonpos_iff_eq_zero.1 <|
      (hHle _ sdiff_subset).trans (measure_mono_null (sdiff_subset_compl S R) hμR).le
    have hU : CountablyRectifiable n (⋃ i : ℕ, if i = 0 then R else S \ R) :=
      countablyRectifiable_iUnion _ fun i ↦ by
        split_ifs
        · exact hR
        · exact countablyRectifiable_of_measure_zero hSR
    refine hU.mono fun y hy ↦ mem_iUnion.2 ?_
    by_cases hyR : y ∈ R
    · exact ⟨0, by simpa using hyR⟩
    · exact ⟨1, by simpa using And.intro hy hyR⟩
  have hHK : ∀ K : Set (EuclideanSpace ℝ (Fin (n + ℓ))), IsCompact K → μHE[n] (S ∩ K) < ∞ := fun K hK ↦
    ((hHle _ inter_subset_left).trans (measure_mono inter_subset_right)).trans_lt (hμK K hK)
  have hσK : ∀ K : Set (EuclideanSpace ℝ (Fin (n + ℓ))), IsCompact K →
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict S K < ∞ := fun K hK ↦ by
    rw [Measure.restrict_apply' hS, inter_comm]
    exact hHK K hK
  have hac : μ ≪ (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict S := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hσs ↦ ?_
    rw [Measure.restrict_apply hs] at hσs
    have h₁ : μ (s ∩ S) = 0 := nonpos_iff_eq_zero.1 <|
      (hμle _ inter_subset_right).trans_eq (by rw [hσs, mul_zero])
    have h₂ : μ (s \ S) = 0 := measure_mono_null (sdiff_subset_compl s S) hμS
    exact nonpos_iff_eq_zero.1 <|
      (measure_le_inter_add_sdiff μ s S).trans_eq (by rw [h₁, h₂, add_zero])
  have hT := (countablyRectifiable_iff_ae_hasApproximateTangentSpaceAt n ℓ S hS.nullMeasurableSet hHK).1 hCR
  have hσdens : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict S,
      Tendsto (fun ρ : ℝ ↦ μ (Metric.closedBall x ρ) / ENNReal.ofReal (ρ ^ n)) (𝓝[>] 0)
          (𝓝 (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) ∧
        Tendsto (fun ρ : ℝ ↦ (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict S (Metric.closedBall x ρ) /
          ENNReal.ofReal (ρ ^ n)) (𝓝[>] 0) (𝓝 (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) := by
    rw [ae_restrict_iff' hS]
    filter_upwards [hT] with x hx hxS
    obtain ⟨P, hP⟩ := hx hxS
    refine ⟨hdens x hxS, (HasApproximateTangentSpaceAt.tendsto_euclideanHausdorffMeasure_inter_closedBall_div n (n + ℓ) S x
      P ⟨1, one_pos, hHK _ (isCompact_closedBall x 1)⟩ hP).congr fun ρ ↦ ?_⟩
    rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
  exact ⟨hCR, eq_of_tendsto_density n (n + ℓ) μ _ hμK hσK hac hσdens⟩

private theorem countablyRectifiable_and_eq_restrict_of_tangentPlane : ∀ (n ℓ : ℕ) (U S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))), IsOpen U → μ Uᶜ = 0 → (∀ K : Set (EuclideanSpace ℝ (Fin (n + ℓ))), IsCompact K → K ⊆ U → μ K < ∞) → MeasurableSet S → S ⊆ U → μ Sᶜ = 0 → (∀ x ∈ S, ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))), HasApproxTangentPlaneWithMultiplicity n μ x P 1) → CountablyRectifiable n S ∧ μ = (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict S := by
  intro n ℓ U S μ hU hμU hμK hS hSU hμS htan
  obtain ⟨W, hW, hWU⟩ := exists_open_exhaustion_closure_compact (n + ℓ) U hU
  have hloc : ∀ i, CountablyRectifiable n (S ∩ W i) ∧
      μ.restrict (W i) = (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (S ∩ W i) := by
    intro i
    obtain ⟨hWo, hWc, hWsub⟩ := hW i
    refine countablyRectifiable_and_eq_restrict_of_tangentPlane_of_finite n ℓ (S ∩ W i) (μ.restrict (W i))
      (fun K _ ↦ ?_) (hS.inter hWo.measurableSet) ?_ fun x hx ↦ ?_
    · calc μ.restrict (W i) K ≤ μ.restrict (W i) univ := measure_mono (subset_univ K)
        _ = μ (W i) := Measure.restrict_apply_univ _
        _ ≤ μ (closure (W i)) := measure_mono subset_closure
        _ < ∞ := hμK _ hWc hWsub
    · rw [Measure.restrict_apply' hWo.measurableSet]
      exact measure_mono_null (t := Sᶜ) (fun y hy hyS ↦ hy.1 ⟨hyS, hy.2⟩) hμS
    · obtain ⟨P, hP⟩ := htan x hx.1
      exact ⟨P, HasApproxTangentPlaneWithMultiplicity.restrict_of_isOpen n (n + ℓ) μ (W i) x P 1 hWo
        hx.2 hP⟩
  have hSW : S = ⋃ i, S ∩ W i := by rw [← inter_iUnion, hWU, inter_eq_left.2 hSU]
  refine ⟨?_, ?_⟩
  · rw [hSW]
    exact countablyRectifiable_iUnion _ fun i ↦ (hloc i).1
  have hμU' : μ.restrict U = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hμU)
  have hσU : ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict S).restrict U =
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict S := by
    rw [Measure.restrict_restrict hU.measurableSet, inter_eq_right.2 hSU]
  rw [← hμU', ← hσU, ← hWU, Measure.restrict_iUnion_congr]
  intro i
  rw [(hloc i).2, Measure.restrict_restrict (hW i).1.measurableSet, inter_comm]

private theorem countablyRectifiable_and_eq_restrict_reducedBoundary : ∀ (n : ℕ) (U E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))), IsOpen U → NullMeasurableSet E volume → IsGaussGreenPair U E μ ν → CountablyRectifiable n (reducedBoundary U μ ν) ∧ μ = (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (reducedBoundary U μ ν) := by
  intro n U E μ ν hU hE hμν
  have hT := IsGaussGreenPair.hasApproxTangentPlaneWithMultiplicity_of_mem_reducedBoundary n U E μ ν hU hE hμν
  obtain ⟨hμU, hμK, hνm, hν1, -⟩ := hμν
  have hmeas := measurableSet_reducedBoundary (n + 1) U μ ν hU hμU hμK hνm hν1
  have hfull := measure_compl_reducedBoundary (n + 1) U μ ν hU hμU hμK hνm hν1
  exact countablyRectifiable_and_eq_restrict_of_tangentPlane n 1 U (reducedBoundary U μ ν) μ hU hμU
    hμK hmeas (fun x hx ↦ hx.1) hfull (fun x hx ↦ ⟨_, hT x hx⟩)

theorem IsGaussGreenPair.countablyRectifiable_reducedBoundary : ∀ (n : ℕ) (U E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))), IsOpen U → NullMeasurableSet E volume → IsGaussGreenPair U E μ ν → CountablyRectifiable n (reducedBoundary U μ ν) :=
  fun n U E μ ν hU hE hμν ↦ (countablyRectifiable_and_eq_restrict_reducedBoundary n U E μ ν hU hE hμν).1

theorem IsGaussGreenPair.eq_euclideanHausdorffMeasure_restrict_reducedBoundary : ∀ (n : ℕ) (U E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))), IsOpen U → NullMeasurableSet E volume → IsGaussGreenPair U E μ ν → μ = (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (reducedBoundary U μ ν) :=
  fun n U E μ ν hU hE hμν ↦ (countablyRectifiable_and_eq_restrict_reducedBoundary n U E μ ν hU hE hμν).2

end DifferentialGeometry.Analysis.GeometricMeasure.FinitePerimeter
