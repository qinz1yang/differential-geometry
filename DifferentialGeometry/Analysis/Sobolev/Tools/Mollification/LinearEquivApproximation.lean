module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Holder
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.LocallyLipschitz.CompactSupport
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.LocallyLipschitz.WeakDerivative
public import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Basic
public import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Support
public import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.WeakDerivative

@[expose] public section

noncomputable section

section

open MeasureTheory
open scoped Convolution NNReal ENNReal

namespace DifferentialGeometry.Analysis.Sobolev

theorem holderWith_convolution_le_of_integral_eq_one
    {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {η : E → ℝ} (hη_cont : Continuous η) (hη_cs : HasCompactSupport η)
    (hη_nonneg : ∀ x, 0 ≤ η x) (hη_int : ∫ x, η x ∂μ = 1)
    {K : ℝ≥0} {α : ℝ≥0} (hα : 0 < α) {u : E → ℝ} (hu : HolderWith K α u) :
    HolderWith K α (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) := by
  intro x y
  have hInt (z : E) : Integrable (fun t => η t * u (z - t)) μ :=
    ((hη_cont.mul ((hu.continuous hα).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hη_cs.mul_right))
  have hInt' : Integrable (fun t => ‖η t * (u (x - t) - u (y - t))‖) μ := by
    simpa only [Pi.sub_apply, mul_sub] using ((hInt x).sub (hInt y)).norm
  have hdiff :
      (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x -
          (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) y =
        ∫ t, η t * (u (x - t) - u (y - t)) ∂μ := by
    rw [convolution_def, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub (hInt x) (hInt y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    ring
  have hbound : dist ((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)
      ((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) y) ≤
      (K : ℝ) * dist x y ^ (α : ℝ) := by
    rw [dist_eq_norm, hdiff]
    calc
      ‖∫ t, η t * (u (x - t) - u (y - t)) ∂μ‖
          ≤ ∫ t, ‖η t * (u (x - t) - u (y - t))‖ ∂μ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ t, η t * ((K : ℝ) * dist x y ^ (α : ℝ)) ∂μ := by
        refine integral_mono hInt'
          ((hη_cont.integrable_of_hasCompactSupport hη_cs).mul_const _) ?_
        intro t
        dsimp only
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hη_nonneg t), ← dist_eq_norm]
        have hdist : dist (u (x - t)) (u (y - t)) ≤
            (K : ℝ) * dist x y ^ (α : ℝ) := by
          simpa only [dist_sub_right] using hu.dist_le (x - t) (y - t)
        exact mul_le_mul_of_nonneg_left hdist (hη_nonneg t)
      _ = (K : ℝ) * dist x y ^ (α : ℝ) := by
        rw [integral_mul_const, hη_int, one_mul]
  rw [edist_dist, edist_dist]
  calc
    ENNReal.ofReal (dist ((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x)
        ((η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) y)) ≤
        ENNReal.ofReal ((K : ℝ) * dist x y ^ (α : ℝ)) :=
      ENNReal.ofReal_le_ofReal hbound
    _ = _ := by
      rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]

theorem norm_convolution_sub_le_of_holderWith
    {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {η : E → ℝ} (hη_cont : Continuous η) (hη_cs : HasCompactSupport η)
    (hη_nonneg : ∀ x, 0 ≤ η x) (hη_int : ∫ x, η x ∂μ = 1)
    {K : ℝ≥0} {α : ℝ≥0} (hα : 0 < α) {u : E → ℝ} (hu : HolderWith K α u)
    {ε : ℝ} (hη_support : tsupport η ⊆ Metric.closedBall 0 ε) :
    ∀ x, ‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x - u x‖ ≤
      (K : ℝ) * ε ^ (α : ℝ) := by
  intro x
  have hInt (z : E) : Integrable (fun t => η t * u (z - t)) μ :=
    ((hη_cont.mul ((hu.continuous hα).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hη_cs.mul_right))
  have hIntc : Integrable (fun t => η t * u x) μ :=
    (hη_cont.integrable_of_hasCompactSupport hη_cs).mul_const (u x)
  have hInt' : Integrable (fun t => ‖η t * (u (x - t) - u x)‖) μ := by
    simpa only [Pi.sub_apply, mul_sub] using ((hInt x).sub hIntc).norm
  have hdiff :
      (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x - u x =
        ∫ t, η t * (u (x - t) - u x) ∂μ := by
    have hc : ∫ t, η t * u x ∂μ = u x := by
      rw [integral_mul_const, hη_int, one_mul]
    calc
      (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x - u x =
          ∫ t, η t * u (x - t) ∂μ - ∫ t, η t * u x ∂μ := by
        rw [convolution_def, hc]
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      _ = ∫ t, (η t * u (x - t) - η t * u x) ∂μ :=
        (integral_sub (hInt x) hIntc).symm
      _ = ∫ t, η t * (u (x - t) - u x) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        ring
  rw [hdiff]
  calc
    ‖∫ t, η t * (u (x - t) - u x) ∂μ‖
        ≤ ∫ t, ‖η t * (u (x - t) - u x)‖ ∂μ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ t, η t * ((K : ℝ) * ε ^ (α : ℝ)) ∂μ := by
      refine integral_mono hInt'
        ((hη_cont.integrable_of_hasCompactSupport hη_cs).mul_const _) ?_
      intro t
      dsimp only
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hη_nonneg t), ← dist_eq_norm]
      by_cases ht : η t = 0
      · simp only [ht, zero_mul, le_refl]
      · have htmem : t ∈ tsupport η := subset_tsupport η ht
        have htnorm : ‖t‖ ≤ ε := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hη_support htmem
        have hdist : dist (x - t) x ≤ ε := by
          simpa [dist_eq_norm] using htnorm
        exact mul_le_mul_of_nonneg_left (hu.dist_le_of_le hdist) (hη_nonneg t)
    _ = (K : ℝ) * ε ^ (α : ℝ) := by
      rw [integral_mul_const, hη_int, one_mul]

end DifferentialGeometry.Analysis.Sobolev

end

section

open MeasureTheory Set
open scoped Convolution NNReal

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}

private theorem integrable_mollifier_mul {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => mollifierEps hε y * f (x - y)) volume := by
  exact ((mollifierEps_continuous hε).mul
    (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      ((mollifierEps_compactSupport hε).mul_right)


theorem le_mollifyEps_of_le {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {c : ℝ}
    (hc : ∀ x, c ≤ f x) (x : EuclideanSpace ℝ (Fin d)) :
    c ≤ mollifyEps hε f x := by
  calc
    c = ∫ y : EuclideanSpace ℝ (Fin d), mollifierEps hε y * c := by
      rw [integral_mul_const, mollifierEps_integral_eq_one, one_mul]
    _ ≤ mollifyEps hε f x := by
      rw [mollifyEps_apply]
      exact integral_mono ((mollifierEps_integrable hε).mul_const c)
        (integrable_mollifier_mul hε hf x) (fun y =>
          mul_le_mul_of_nonneg_left (hc _) (mollifierEps_nonneg hε y))

theorem mollifyEps_le_of_le {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {c : ℝ}
    (hc : ∀ x, f x ≤ c) (x : EuclideanSpace ℝ (Fin d)) :
    mollifyEps hε f x ≤ c := by
  calc
    mollifyEps hε f x ≤ ∫ y : EuclideanSpace ℝ (Fin d), mollifierEps hε y * c := by
      rw [mollifyEps_apply]
      exact integral_mono (integrable_mollifier_mul hε hf x)
        ((mollifierEps_integrable hε).mul_const c) (fun y =>
          mul_le_mul_of_nonneg_left (hc _) (mollifierEps_nonneg hε y))
    _ = c := by rw [integral_mul_const, mollifierEps_integral_eq_one, one_mul]

theorem holderWith_mollifyEps {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {K α : ℝ≥0}
    (hα : 0 < α) (hf : HolderWith K α f) :
    HolderWith K α (mollifyEps hε f) := by
  simpa only [mollifyEps] using
    holderWith_convolution_le_of_integral_eq_one (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (mollifierEps_continuous hε) (mollifierEps_compactSupport hε)
      (mollifierEps_nonneg hε) (mollifierEps_integral_eq_one hε) hα hf

theorem norm_mollifyEps_sub_le_of_holderWith {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {K α : ℝ≥0}
    (hα : 0 < α) (hf : HolderWith K α f) (x : EuclideanSpace ℝ (Fin d)) :
    ‖mollifyEps hε f x - f x‖ ≤ (K : ℝ) * ε ^ (α : ℝ) := by
  simpa only [mollifyEps] using
    norm_convolution_sub_le_of_holderWith (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (mollifierEps_continuous hε) (mollifierEps_compactSupport hε)
      (mollifierEps_nonneg hε) (mollifierEps_integral_eq_one hε) hα hf
      (mollifierEps_tsupport_subset_closedBall_eps hε) x

end DifferentialGeometry.Analysis.Sobolev

end

section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem lipschitzWith_mollifyEps {ε : ℝ} (hε : 0 < ε)
    {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) :
    LipschitzWith C (mollifyEps hε u) :=
  holderWith_one.mp (holderWith_mollifyEps hε zero_lt_one hu.holderWith)

theorem ae_tendsto_partial_mollifyEps_of_lipschitzWith
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε l (𝓝 0))
    {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) (i : Fin d) :
    ∀ᵐ x ∂volume, Tendsto
      (fun n => fderiv ℝ (mollifyEps (hε n) u) x (EuclideanSpace.single i 1))
      l (𝓝 (fderiv ℝ u x (EuclideanSpace.single i 1))) := by
  let g : E → ℝ := fun x => fderiv ℝ u x (EuclideanSpace.single i 1)
  have hg : LocallyIntegrable g volume := by
    apply (memLp_top_of_bound
      (measurable_fderiv_apply_const ℝ u (EuclideanSpace.single i 1)).aestronglyMeasurable
      ((C : ℝ) * ‖EuclideanSpace.single i (1 : ℝ)‖) ?_).locallyIntegrable le_top
    filter_upwards with x
    exact ((fderiv ℝ u x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hu) (norm_nonneg _))
  have hweak := Euclidean.hasWeakPartialDeriv_fderiv_of_lipschitzOnWith
    isOpen_univ hu.lipschitzOnWith i
  filter_upwards [ae_tendsto_mollifyEps_of_locallyIntegrable hε hεlim hg] with x hx
  simpa only [mollifyEps_partial_eq_mollifyEps_weakPartial
    _ hu.continuous.locallyIntegrable hweak, g] using hx

theorem tendsto_integral_norm_mollifyEps_sub_of_lipschitzWith
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u)
    {s : Set E} [IsFiniteMeasure (volume.restrict s)] :
    Tendsto (fun n => ∫ x in s, ‖mollifyEps (hε n) u x - u x‖)
      atTop (𝓝 0) := by
  have hlim : ∀ x, Tendsto (fun n => mollifyEps (hε n) u x - u x) atTop (𝓝 0) := by
    intro x
    simpa only [sub_self] using
      (tendsto_mollifyEps_of_continuous hε hεlim hu.continuous x).sub
        (tendsto_const_nhds (x := u x))
  have hsmall : ∀ᶠ n in atTop, ε n ≤ 1 :=
    (hεlim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn => hn.le
  have hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂volume.restrict s,
      ‖‖mollifyEps (hε n) u x - u x‖‖ ≤ (C : ℝ) := by
    filter_upwards [hsmall] with n hn
    filter_upwards with x
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hb := norm_mollifyEps_sub_le_of_holderWith (hε n) zero_lt_one hu.holderWith x
    simp only [NNReal.coe_one, Real.rpow_one] at hb
    exact hb.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hn C.coe_nonneg)
  have hnormlim : ∀ᵐ x ∂volume.restrict s,
      Tendsto (fun n => ‖mollifyEps (hε n) u x - u x‖) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards with x
    simpa only [norm_zero] using (hlim x).norm
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict s) (fun _ : E => (C : ℝ))
    (F := fun n x => ‖mollifyEps (hε n) u x - u x‖) (f := fun _ => (0 : ℝ))
    (Eventually.of_forall fun n =>
      ((mollifyEps_continuous (hε n) hu.continuous.locallyIntegrable).sub
        hu.continuous).norm.aestronglyMeasurable) hbound (integrable_const _) hnormlim

theorem ae_tendsto_fderiv_mollifyEps_of_lipschitzWith
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε l (𝓝 0))
    {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) :
    ∀ᵐ x ∂volume, Tendsto (fun n => fderiv ℝ (mollifyEps (hε n) u) x)
      l (𝓝 (fderiv ℝ u x)) := by
  let e₁ : E ≃L[ℝ] Fin d → ℝ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let e : (E →L[ℝ] ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    (e₁.arrowCongr (1 : ℝ ≃L[ℝ] ℝ)).trans (ContinuousLinearEquiv.piRing (Fin d))
  filter_upwards [ae_all_iff.mpr
    (fun i => ae_tendsto_partial_mollifyEps_of_lipschitzWith hε hεlim hu i)] with x hx
  have he : Tendsto (fun n => e (fderiv ℝ (mollifyEps (hε n) u) x))
      l (𝓝 (e (fderiv ℝ u x))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact hx i
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    (e.symm.continuous.tendsto (e (fderiv ℝ u x))).comp he

theorem tendsto_integral_norm_fderiv_mollifyEps_sub_of_lipschitzWith
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u)
    {s : Set E} [IsFiniteMeasure (volume.restrict s)] :
    Tendsto (fun n => ∫ x in s, ‖fderiv ℝ (mollifyEps (hε n) u) x - fderiv ℝ u x‖)
      atTop (𝓝 0) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun x => ‖fderiv ℝ (mollifyEps (hε n) u) x - fderiv ℝ u x‖)
      (volume.restrict s) :=
    ((measurable_fderiv ℝ _).sub (measurable_fderiv ℝ _)).norm.aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ x ∂volume.restrict s,
      ‖‖fderiv ℝ (mollifyEps (hε n) u) x - fderiv ℝ u x‖‖ ≤ 2 * (C : ℝ) := by
    filter_upwards with x
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by
      have h₁ := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_mollifyEps (hε n) hu)
        (x₀ := x)
      have h₂ := norm_fderiv_le_of_lipschitz ℝ hu (x₀ := x)
      linarith only [h₁, h₂])
  have hlim : ∀ᵐ x ∂volume.restrict s, Tendsto
      (fun n => ‖fderiv ℝ (mollifyEps (hε n) u) x - fderiv ℝ u x‖) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_mono Measure.restrict_le_self
      (ae_tendsto_fderiv_mollifyEps_of_lipschitzWith hε hεlim hu)] with x hx
    simpa only [sub_self, norm_zero] using (hx.sub (tendsto_const_nhds (x := fderiv ℝ u x))).norm
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (μ := volume.restrict s) (fun _ : E => 2 * (C : ℝ))
    hmeas (integrable_const _) hbound hlim

end DifferentialGeometry.Analysis.Sobolev

end

section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem integrable_fderiv_of_lipschitzWith_hasCompactSupport
    {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) (huc : HasCompactSupport u) :
    Integrable (fderiv ℝ u) volume := by
  have hbound : Integrable ((tsupport u).indicator (fun _ : E => (C : ℝ))) volume :=
    (integrableOn_const huc.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport u).measurableSet
  refine hbound.mono' (measurable_fderiv ℝ u).aestronglyMeasurable ?_
  filter_upwards with x
  by_cases hx : x ∈ tsupport u
  · rw [Set.indicator_of_mem hx]
    exact norm_fderiv_le_of_lipschitz ℝ hu
  · rw [Set.indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ hx, norm_zero]

theorem exists_nonneg_smooth_compactSupport_approx_of_locallyLipschitz
    {u : E → ℝ} (hu : LocallyLipschitz u) (huc : HasCompactSupport u)
    (hunonneg : ∀ x, 0 ≤ u x) {Ω : Set E} (hΩ : IsOpen Ω) (hsupport : tsupport u ⊆ Ω) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ Ω ∧ tsupport u ⊆ K ∧
      Integrable u volume ∧ Integrable (fderiv ℝ u) volume ∧
      ∃ v : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) ∧ tsupport (v n) ⊆ K ∧
          (∀ x, 0 ≤ v n x) ∧ Integrable (v n) volume ∧ Integrable (fderiv ℝ (v n)) volume) ∧
        Tendsto (fun n => ∫ x, ‖v n x - u x‖) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x, ‖fderiv ℝ (v n) x - fderiv ℝ u x‖) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Euclidean.exists_lipschitzWith_of_locallyLipschitz_hasCompactSupport hu huc
  obtain ⟨δ, hδ, K, hK, hKΩ, huK, hmollK⟩ :=
    exists_isCompact_tsupport_mollifyEps_subset huc hΩ hsupport
  let ε : ℕ → ℝ := fun n => δ / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεδ (n : ℕ) : ε n ≤ δ := by
    exact div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n : ℝ) + 1)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  let v : ℕ → E → ℝ := fun n => mollifyEps (hε n) u
  have hvK (n : ℕ) : tsupport (v n) ⊆ K := hmollK (ε n) (hε n) (hεδ n)
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  refine ⟨K, hK, hKΩ, huK, hu.continuous.integrable_of_hasCompactSupport huc,
    integrable_fderiv_of_lipschitzWith_hasCompactSupport hC huc, v, ?_, ?_, ?_⟩
  · intro n
    have hvsmooth := mollifyEps_contDiff (hε n) hu.continuous.locallyIntegrable
    have hvc := mollifyEps_hasCompactSupport (hε n) huc
    exact ⟨hvsmooth, hvK n, mollifyEps_nonneg (hε n) hunonneg,
      hvsmooth.continuous.integrable_of_hasCompactSupport hvc,
      integrable_fderiv_of_lipschitzWith_hasCompactSupport
        (lipschitzWith_mollifyEps (hε n) hC) hvc⟩
  · have hlim := tendsto_integral_norm_mollifyEps_sub_of_lipschitzWith
      (s := K) hε hεlim hC
    apply hlim.congr
    intro n
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hux : u x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (huK h))
    have hvx : v n x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hvK n h))
    simp only [v] at hvx
    simp only [hux, hvx, sub_self, norm_zero]
  · have hlim := tendsto_integral_norm_fderiv_mollifyEps_sub_of_lipschitzWith
      (s := K) hε hεlim hC
    apply hlim.congr
    intro n
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hux := fderiv_of_notMem_tsupport ℝ (fun h => hx (huK h))
    have hvx := fderiv_of_notMem_tsupport ℝ (fun h => hx (hvK n h))
    simp only [v] at hvx
    simp only [hux, hvx, sub_self, norm_zero]

end DifferentialGeometry.Analysis.Sobolev

end

section

open MeasureTheory Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_nonneg_smooth_compactSupport_approx_of_measurePreserving
    (e : X ≃L[ℝ] E) (he : MeasurePreserving e μ volume)
    {u : X → ℝ} (hu : LocallyLipschitz u) (huc : HasCompactSupport u)
    (hunonneg : ∀ x, 0 ≤ u x) {Ω : Set X} (hΩ : IsOpen Ω) (hsupport : tsupport u ⊆ Ω) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ Ω ∧ tsupport u ⊆ K ∧
      Integrable u μ ∧ Integrable (fderiv ℝ u) μ ∧
      ∃ v : ℕ → X → ℝ,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) ∧ tsupport (v n) ⊆ K ∧
          (∀ x, 0 ≤ v n x) ∧ Integrable (v n) μ ∧ Integrable (fderiv ℝ (v n)) μ) ∧
        Tendsto (fun n => ∫ x, ‖v n x - u x‖ ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x, ‖fderiv ℝ (v n) x - fderiv ℝ u x‖ ∂μ) atTop (𝓝 0) := by
  let u' : E → ℝ := u ∘ e.symm
  let Ω' : Set E := e.symm ⁻¹' Ω
  have hemb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hu' : LocallyLipschitz u' := hu.comp e.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz
  have huc' : HasCompactSupport u' := huc.comp_homeomorph e.symm.toHomeomorph
  have hu'support : tsupport u' ⊆ Ω' :=
    (tsupport_comp_subset_preimage u e.symm.continuous).trans (preimage_mono hsupport)
  obtain ⟨K', hK', hKΩ', hu'K, hu'Int, hdu'Int, v', hv', hlim', hdlim'⟩ :=
    exists_nonneg_smooth_compactSupport_approx_of_locallyLipschitz hu' huc'
      (fun x => hunonneg (e.symm x)) (hΩ.preimage e.symm.continuous) hu'support
  let K : Set X := e ⁻¹' K'
  let v : ℕ → X → ℝ := fun n => v' n ∘ e
  have hu'e : u' ∘ e = u := by funext x; simp only [u', Function.comp_apply, e.symm_apply_apply]
  have hK : IsCompact K := by
    dsimp only [K]
    rw [← e.image_symm_eq_preimage]
    exact hK'.image e.symm.continuous
  have hKΩ : K ⊆ Ω := by
    intro x hx
    have h := hKΩ' hx
    simpa only [Ω', mem_preimage, e.symm_apply_apply] using h
  have huK : tsupport u ⊆ K := by
    rw [← hu'e]
    exact (tsupport_comp_subset_preimage u' e.continuous).trans (preimage_mono hu'K)
  let T : (E →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ X E ℝ).flip e.toContinuousLinearMap
  have hderiv (f : E → ℝ) (x : X) :
      fderiv ℝ (f ∘ e) x = T (fderiv ℝ f (e x)) := e.comp_right_fderiv
  have hdu (x : X) : fderiv ℝ u x = T (fderiv ℝ u' (e x)) := by
    rw [← hu'e]
    exact hderiv u' x
  have hdInt (f : E → ℝ) (hf : Integrable (fderiv ℝ f) volume) :
      Integrable (fderiv ℝ (f ∘ e)) μ := by
    have h := T.integrable_comp (he.integrable_comp_of_integrable hf)
    rw [show fderiv ℝ (f ∘ e) = (fun x => T (fderiv ℝ f (e x))) by
      funext x
      exact hderiv f x]
    exact h
  have huInt : Integrable u μ := by
    simpa only [hu'e] using he.integrable_comp_of_integrable hu'Int
  have hduInt : Integrable (fderiv ℝ u) μ := by
    simpa only [hu'e] using hdInt u' hdu'Int
  have hv (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (v n) ∧ tsupport (v n) ⊆ K ∧
      (∀ x, 0 ≤ v n x) ∧ Integrable (v n) μ ∧ Integrable (fderiv ℝ (v n)) μ := by
    refine ⟨(hv' n).1.comp e.contDiff, ?_, (fun x => (hv' n).2.2.1 (e x)),
      he.integrable_comp_of_integrable (hv' n).2.2.2.1, hdInt (v' n) (hv' n).2.2.2.2⟩
    exact (tsupport_comp_subset_preimage (v' n) e.continuous).trans
      (preimage_mono (hv' n).2.1)
  refine ⟨K, hK, hKΩ, huK, huInt, hduInt, v, hv, ?_, ?_⟩
  · have heq (n : ℕ) : (∫ x, ‖v n x - u x‖ ∂μ) = ∫ y, ‖v' n y - u' y‖ := by
      simpa only [v, Function.comp_apply, u', e.symm_apply_apply] using
        he.integral_comp hemb (fun y => ‖v' n y - u' y‖)
    simpa only [heq] using hlim'
  · have hbound (n : ℕ) :
        (∫ x, ‖fderiv ℝ (v n) x - fderiv ℝ u x‖ ∂μ) ≤
          ‖T‖ * ∫ y, ‖fderiv ℝ (v' n) y - fderiv ℝ u' y‖ := by
      calc
        _ ≤ ∫ x, ‖T‖ * ‖fderiv ℝ (v' n) (e x) - fderiv ℝ u' (e x)‖ ∂μ := by
          apply integral_mono ((hv n).2.2.2.2.sub hduInt).norm
            ((he.integrable_comp_of_integrable
              (((hv' n).2.2.2.2.sub hdu'Int).norm)).const_mul ‖T‖)
          intro x
          change ‖fderiv ℝ (v n) x - fderiv ℝ u x‖ ≤
            ‖T‖ * ‖fderiv ℝ (v' n) (e x) - fderiv ℝ u' (e x)‖
          rw [hdu, show fderiv ℝ (v n) x = T (fderiv ℝ (v' n) (e x)) from hderiv _ x,
            ← T.map_sub]
          exact T.le_opNorm _
        _ = _ := by
          rw [integral_const_mul]
          exact congrArg (fun r => ‖T‖ * r)
            (he.integral_comp hemb (fun y => ‖fderiv ℝ (v' n) y - fderiv ℝ u' y‖))
    apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) hbound
    simpa only [mul_zero] using hdlim'.const_mul ‖T‖

end DifferentialGeometry.Analysis.Sobolev

end

end
