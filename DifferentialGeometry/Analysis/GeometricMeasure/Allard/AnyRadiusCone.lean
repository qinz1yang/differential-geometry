/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.LpMonotonicity
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.Rescaling
public import DifferentialGeometry.Analysis.InnerProductSpace.HilbertSchmidt

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Allard

open Varifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

private abbrev Amb (n ℓ : ℕ) := EuclideanSpace ℝ (Fin (n + ℓ))

private theorem rescale_weight {n ℓ : ℕ} {U : Set (Amb n ℓ)} (V : Varifold n U)
    {c : Amb n ℓ} {R : ℝ} (hR : 0 < R) :
    (V.rescale c R hR).weight =
      (ENNReal.ofReal (R ^ n))⁻¹ • V.weight.map (fun x => R⁻¹ • (x - c)) := by
  rw [Varifold.weight, Varifold.rescale]
  change (ENNReal.ofReal (R⁻¹ ^ n) •
      V.toMeasure.map (Varifold.rescalePointMap (n := n) c R)).map Prod.fst =
    (ENNReal.ofReal (R ^ n))⁻¹ •
      (V.toMeasure.map Prod.fst).map (fun x : Amb n ℓ => R⁻¹ • (x - c))
  rw [Measure.map_smul]
  · rw [Measure.map_map measurable_fst]
    · rw [Measure.map_map (by measurability : Measurable (fun x : Amb n ℓ => R⁻¹ • (x - c)))
        measurable_fst]
      congr 2
      · rw [← ENNReal.ofReal_inv_of_pos (pow_pos hR n), inv_pow]
    · change Measurable (fun z : Amb n ℓ × Grassmannian n (Amb n ℓ) =>
        (R⁻¹ • (z.1 - c), z.2))
      exact ((measurable_fst.sub measurable_const).const_smul R⁻¹).prodMk measurable_snd
  · exact measurable_fst.aemeasurable

open Classical in
private theorem hasMeanCurvature_of_integral_divergence {n ℓ : ℕ}
    {U : Set (Amb n ℓ)} {V : Varifold n U} {M : Set (Amb n ℓ)} {θ : Amb n ℓ → ℝ}
    {H : Amb n ℓ → Amb n ℓ} (hV : V.isVarifoldOf M θ) (hH : V.hasMeanCurvature H) :
    LocallyIntegrableOn H U V.weight ∧
      ∀ X : Amb n ℓ → Amb n ℓ, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ U →
        ∫ x, LinearMap.trace ℝ (Amb n ℓ)
            ((fderiv ℝ X x).toLinearMap.comp
              (if h : ∃ P : Submodule ℝ (Amb n ℓ),
                  Rectifiable.HasWeightedApproximateTangentSpaceAt n M θ x P
                then (Classical.choose h).starProjection else 0).toLinearMap) ∂V.weight =
          -∫ x, inner ℝ (X x) (H x) ∂V.weight := by
  classical
  obtain ⟨P, hPm, hPt, hVM⟩ := hV.exists_aemeasurable_toMeasure_eq_map
  have hθpos : ∀ᵐ x ∂V.weight, 0 < θ x := by
    have hmem : ∀ᵐ x ∂((μHE[n] : Measure (Amb n ℓ)).restrict M), x ∈ M :=
      ae_restrict_mem₀ hV.2.1.2.1
    filter_upwards [hV.ae_of_ae_restrict (hmem.mono fun x hx => hV.2.1.2.2.1 x hx)] with x hx
    exact hx
  have hPae : ∀ᵐ x ∂V.weight,
      (if h : ∃ Q : Submodule ℝ (Amb n ℓ),
          Rectifiable.HasWeightedApproximateTangentSpaceAt n M θ x Q
        then (Classical.choose h).starProjection else 0) = (P x).toSubmodule.starProjection := by
    filter_upwards [hV.ae_of_ae_restrict hPt, hθpos] with x hxP hxθ
    split_ifs with h
    · exact congrArg (fun U : Submodule ℝ (Amb n ℓ) => U.starProjection)
        (Rectifiable.HasWeightedApproximateTangentSpaceAt.unique hxθ.ne'
          (Classical.choose_spec h) hxP)
    · exact absurd ⟨(P x).toSubmodule, hxP⟩ h
  refine ⟨hH.1, ?_⟩
  intro X hX hXc hXs
  have hfv := hH.2 ⟨X, hX, hXc, hXs⟩
  rw [Varifold.firstVariation] at hfv
  have hIntEq : (fun x => LinearMap.trace ℝ (Amb n ℓ)
      ((fderiv ℝ X x).toLinearMap.comp
        (if h : ∃ Q : Submodule ℝ (Amb n ℓ),
            Rectifiable.HasWeightedApproximateTangentSpaceAt n M θ x Q
          then (Classical.choose h).starProjection else 0).toLinearMap))
      =ᵐ[V.weight] (fun x => tangentialDivergence X x (P x)) := by
    filter_upwards [hPae] with x hx
    rw [hx]
    rfl
  refine (integral_congr_ae hIntEq).trans ?_
  refine (integral_toMeasure_eq_of_eq_map hPm hVM
    (fun z : Amb n ℓ × Grassmannian n (Amb n ℓ) => tangentialDivergence X z.1 z.2)).symm.trans ?_
  exact hfv

private theorem density_of_isVarifoldOf {n ℓ : ℕ} {U : Set (Amb n ℓ)}
    {V : Varifold n U} {M : Set (Amb n ℓ)} {θ : Amb n ℓ → ℝ} (hV : V.isVarifoldOf M θ)
    (hn : 0 < n) :
    ∀ᵐ x ∂V.weight, Tendsto
      (fun r : ℝ => V.weight (closedBall x r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (θ x))) := by
  filter_upwards [hV.ae_of_ae_restrict (hV.ae_hasDimensionalDensityAt hn)] with x hx
  exact tendsto_measure_closedBall_div_of_hasDimensionalDensityAt hx

open Classical in
private theorem measurable_tangentProjection_of_isVarifoldOf {n ℓ : ℕ}
    {U : Set (Amb n ℓ)} {V : Varifold n U} {M : Set (Amb n ℓ)} {θ : Amb n ℓ → ℝ}
    (hV : V.isVarifoldOf M θ) :
    AEStronglyMeasurable (fun x : Amb n ℓ =>
      (if h : ∃ P : Submodule ℝ (Amb n ℓ),
          Rectifiable.HasWeightedApproximateTangentSpaceAt n M θ x P
        then (Classical.choose h).starProjection else 0)) V.weight := by
  classical
  obtain ⟨P, hPm, hPt, hVM⟩ := hV.exists_aemeasurable_toMeasure_eq_map
  have hθpos : ∀ᵐ x ∂V.weight, 0 < θ x := by
    have hmem : ∀ᵐ x ∂((μHE[n] : Measure (Amb n ℓ)).restrict M), x ∈ M :=
      ae_restrict_mem₀ hV.2.1.2.1
    filter_upwards [hV.ae_of_ae_restrict (hmem.mono fun x hx => hV.2.1.2.2.1 x hx)] with x hx
    exact hx
  have hEq : (fun x : Amb n ℓ =>
      (if h : ∃ Q : Submodule ℝ (Amb n ℓ),
          Rectifiable.HasWeightedApproximateTangentSpaceAt n M θ x Q
        then (Classical.choose h).starProjection else 0)) =ᵐ[V.weight]
      (fun x => (P x).starProjection) := by
    filter_upwards [hV.ae_of_ae_restrict hPt, hθpos] with x hxP hxθ
    split_ifs with h
    · exact congrArg (fun U : Submodule ℝ (Amb n ℓ) => U.starProjection)
        (Rectifiable.HasWeightedApproximateTangentSpaceAt.unique hxθ.ne'
          (Classical.choose_spec h) hxP)
    · exact absurd ⟨(P x).toSubmodule, hxP⟩ h
  exact (Grassmannian.continuous_starProjection.comp_aestronglyMeasurable
    hPm.aestronglyMeasurable).congr hEq.symm


private theorem key : ∀ (n : ℕ), 1 ≤ n → ∀ (p : ℝ), (n : ℝ) < p → ∀ (δ ρ : ℝ), 0 < δ →
      δ ≤ (p - n) / (4 * p) → 0 < ρ →
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E]
        (μ : Measure E) (P : E → E →L[ℝ] E) (H : E → E) (θ : E → ℝ) (ω : ℝ), 0 < ω →
      μ (closedBall 0 ρ) ≤ ENNReal.ofReal ((1 + δ) * (ω * ρ ^ n)) →
      (∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ closedBall 0 ρ →
        ∫ x, LinearMap.trace ℝ E ((fderiv ℝ X x).toLinearMap ∘ₗ (P x).toLinearMap) ∂μ =
          -∫ x, inner ℝ (X x) (H x) ∂μ) →
      (∀ᵐ x ∂μ, ∃ T : Submodule ℝ E, Module.finrank ℝ T = n ∧ P x = T.starProjection) →
      AEStronglyMeasurable P μ → AEStronglyMeasurable H (μ.restrict (closedBall 0 ρ)) →
      (ENNReal.ofReal (ρ ^ (p - n)) * ∫⁻ x in closedBall 0 ρ, ‖H x‖ₑ ^ p ∂μ) ^ (1 / p) ≤
        ENNReal.ofReal δ →
      (∀ᵐ x ∂μ, Tendsto (fun r => μ (closedBall x r) / ENNReal.ofReal (ω * r ^ n))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (θ x)))) →
      (∀ᵐ x ∂μ, 1 ≤ θ x) → (0 : E) ∈ μ.support → (∃ v : E, ‖v‖ = 1) →
      (∀ (y : E) (R s r : ℝ), 0 < s → s ≤ r → r < R → closedBall y R ⊆ closedBall 0 ρ →
        (μ (closedBall y s)).toReal / s ^ n ≤ Real.exp (2 * (4 * p * δ / (p - n))) *
          ((μ (closedBall y r)).toReal / r ^ n) + 2 * Real.exp (4 * p * δ / (p - n)) *
            (4 * p * δ / (p - n))) ∧
      (∀ y ∈ μ.support, ∀ R s : ℝ, 0 < s → s < R → closedBall y R ⊆ closedBall 0 ρ →
        Real.exp (-(4 * p * δ / (p - n))) * (ω - 4 * p * δ / (p - n)) * s ^ n ≤
          (μ (closedBall y s)).toReal) ∧
      ∫⁻ x in ball (0 : E) ρ, ENNReal.ofReal (‖x - P x x‖ ^ 2 / ‖x‖ ^ (n + 2)) ∂μ ≤
        ENNReal.ofReal (Real.exp (4 * p * δ / (p - n)) * (Real.exp (4 * p * δ / (p - n)) *
          (1 + δ) * ω + 4 * p * δ / (p - n) - ω)) := by
    intro n hn p hp δ ρ hδ hδκ hρ E _ _ _ _ _ μ P H θ ω hω hmass hFV htan hPm hHm hLp hdens hθ1
      h0supp hunit
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hp0 : 0 < p := hn0.trans hp
    have hpn : 0 < p - n := sub_pos.mpr hp
    have hp1 : 1 < p := (Nat.one_le_cast.mpr hn).trans_lt hp
    obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 4 * p * δ / (p - n) := ⟨_, rfl⟩
    rw [← hΛ]
    have hΛ0 : 0 < Λ := hΛ ▸ div_pos (mul_pos (mul_pos four_pos hp0) hδ) hpn
    have hΛ1 : Λ ≤ 1 := by
      rw [hΛ, div_le_one hpn]
      have h := (le_div_iff₀ (mul_pos four_pos hp0)).mp hδκ
      calc 4 * p * δ = δ * (4 * p) := by ring
        _ ≤ p - n := h
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (p - n) / p := ⟨_, rfl⟩
    have hα0 : 0 < α := hα ▸ div_pos hpn hp0
    have hδα : δ / α = Λ / 4 := by
      rw [hα, hΛ]
      field_simp
    have hμρ : μ (closedBall (0 : E) ρ) < ∞ := hmass.trans_lt ENNReal.ofReal_lt_top
    obtain ⟨ν, hν⟩ : ∃ ν : Measure E, ν = μ.restrict (closedBall 0 ρ) := ⟨_, rfl⟩
    have : IsFiniteMeasure ν := by rw [hν]; exact isFiniteMeasure_restrict.mpr hμρ.ne
    have hHmν : AEStronglyMeasurable H ν := by rw [hν]; exact hHm
    have hPmν : AEStronglyMeasurable P ν := by rw [hν]; exact hPm.restrict
    obtain ⟨JH, hJH⟩ : ∃ JH : ℝ≥0∞, JH = ∫⁻ x, ‖H x‖ₑ ^ p ∂ν := ⟨_, rfl⟩
    have hLp' : ENNReal.ofReal (ρ ^ α) * JH ^ (1 / p) ≤ ENNReal.ofReal δ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hρ.le _) (one_div_nonneg.mpr hp0.le),
        ← Real.rpow_mul hρ.le, ← div_eq_mul_one_div] at hLp
      rw [hα, hJH, hν]
      exact hLp
    have hJHfin : JH ^ (1 / p) ≠ ∞ := by
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hρ α)).ne'] at hLp'
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hLp')
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (JH ^ (1 / p)).toReal := ⟨_, rfl⟩
    have hA0 : 0 ≤ A := hA ▸ ENNReal.toReal_nonneg
    have hAδ : A * ρ ^ α ≤ δ := by
      rw [← ENNReal.ofReal_toReal hJHfin, ← hA, ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _),
        ENNReal.ofReal_le_ofReal_iff hδ.le, mul_comm] at hLp'
      exact hLp'
    have hAΛ : ∀ r : ℝ, 0 ≤ r → r ≤ ρ → A * (r ^ α / α) ≤ Λ / 4 := by
      intro r hr hrρ
      rw [← hδα, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hr hrρ hα0.le) hA0).trans hAδ) hα0.le
    obtain ⟨χ, hχC, hχ1, hχ0, hχ01, hχd0, hχsupp, hχB⟩ : ∃ χ : ℝ → ℝ → ℝ,
        (∀ b, ContDiff ℝ 1 (χ b)) ∧
        (∀ b, 1 < b → ∀ s, s ≤ 1 → χ b s = 1) ∧ (∀ b, 1 < b → ∀ s, b ≤ s → χ b s = 0) ∧
        (∀ b s, 0 ≤ χ b s ∧ χ b s ≤ 1) ∧ (∀ b, 1 < b → ∀ s, deriv (χ b) s ≤ 0) ∧
        (∀ b, 1 < b → ∀ s, deriv (χ b) s ≠ 0 → 1 ≤ s ∧ s ≤ b) ∧
        (∀ b, 1 < b → ∃ C, 0 ≤ C ∧ ∀ s, |deriv (χ b) s| ≤ C) := by
      have hC : ∀ b : ℝ, ContDiff ℝ 1 (fun s => Real.smoothTransition ((b - s) / (b - 1))) :=
        fun b => Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
      have hsupp : ∀ b : ℝ, 1 < b → ∀ s,
          deriv (fun s => Real.smoothTransition ((b - s) / (b - 1))) s ≠ 0 → 1 ≤ s ∧ s ≤ b := by
        intro b hb s hs
        by_contra hcon
        rw [not_and_or, not_le, not_le] at hcon
        apply hs
        rcases hcon with h | h
        · have : (fun s => Real.smoothTransition ((b - s) / (b - 1))) =ᶠ[𝓝 s] fun _ => 1 := by
            filter_upwards [Iio_mem_nhds h] with t ht
            exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hb)).mpr
              (by linarith only [show t < 1 from ht]))
          rw [this.deriv_eq, deriv_const]
        · have : (fun s => Real.smoothTransition ((b - s) / (b - 1))) =ᶠ[𝓝 s] fun _ => 0 := by
            filter_upwards [Ioi_mem_nhds h] with t ht
            exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
              (by linarith only [show b < t from ht]) (by linarith only [hb]))
          rw [this.deriv_eq, deriv_const]
      refine ⟨fun b s => Real.smoothTransition ((b - s) / (b - 1)), hC, fun b hb s hs => ?_,
        fun b hb s hs => ?_, fun b s => ⟨Real.smoothTransition.nonneg _,
          Real.smoothTransition.le_one _⟩, fun b hb s => ?_, hsupp, fun b hb => ?_⟩
      · exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hb)).mpr
          (by linarith only [hs]))
      · exact Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith only [hs]) (by linarith only [hb]))
      · exact Antitone.deriv_nonpos fun x y hxy => Real.smoothTransition.monotone
          (div_le_div_of_nonneg_right (by linarith only [hxy]) (by linarith only [hb]))
      · obtain ⟨C, hCb⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := b)).exists_bound_of_continuousOn
          ((hC b).continuous_deriv le_rfl).continuousOn
        refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
        by_cases hs : deriv (fun s => Real.smoothTransition ((b - s) / (b - 1))) s = 0
        · rw [hs, abs_zero]; exact le_max_right _ _
        · rw [← Real.norm_eq_abs]; exact (hCb s (hsupp b hb s hs)).trans (le_max_left _ _)
    obtain ⟨K, hK⟩ : ∃ K : ℝ → E → ℝ → E → ℝ, ∀ b y σ x, K b y σ x = χ b (‖x - y‖ ^ 2 / σ ^ 2) :=
      ⟨_, fun _ _ _ _ => rfl⟩
    obtain ⟨D, hD⟩ : ∃ D : ℝ → E → ℝ → E → ℝ,
        ∀ b y σ x, D b y σ x = deriv (χ b) (‖x - y‖ ^ 2 / σ ^ 2) := ⟨_, fun _ _ _ _ => rfl⟩
    have hgc : ∀ (y : E) (σ : ℝ), Continuous fun x : E => ‖x - y‖ ^ 2 / σ ^ 2 := fun y σ =>
      ((continuous_id.sub continuous_const).norm.pow 2).div_const _
    have hKc : ∀ b y σ, Continuous (K b y σ) := fun b y σ => by
      rw [show K b y σ = _ from funext (hK b y σ)]; exact (hχC b).continuous.comp (hgc y σ)
    have hDc : ∀ b y σ, Continuous (D b y σ) := fun b y σ => by
      rw [show D b y σ = _ from funext (hD b y σ)]
      exact ((hχC b).continuous_deriv le_rfl).comp (hgc y σ)
    have hK01 : ∀ b y σ x, 0 ≤ K b y σ x ∧ K b y σ x ≤ 1 := fun b y σ x => by
      rw [hK]; exact hχ01 b _
    have hDneg : ∀ b, 1 < b → ∀ y σ x, D b y σ x ≤ 0 := fun b hb y σ x => by
      rw [hD]; exact hχd0 b hb _
    have hDsupp : ∀ b, 1 < b → ∀ (y : E) (σ : ℝ) (x : E), 0 < σ → D b y σ x ≠ 0 →
        σ ^ 2 ≤ ‖x - y‖ ^ 2 ∧ ‖x - y‖ ^ 2 ≤ b * σ ^ 2 := by
      intro b hb y σ x hσ hd
      rw [hD] at hd
      obtain ⟨h1, h2⟩ := hχsupp b hb _ hd
      exact ⟨(one_le_div (pow_pos hσ 2)).mp h1, (div_le_iff₀ (pow_pos hσ 2)).mp h2⟩
    have hDB : ∀ b, 1 < b → ∃ C, 0 ≤ C ∧ ∀ y σ x, |D b y σ x| ≤ C := by
      intro b hb
      obtain ⟨C, hC0, hC⟩ := hχB b hb
      exact ⟨C, hC0, fun y σ x => by rw [hD]; exact hC _⟩
    have hK0 : ∀ b, 1 < b → ∀ (y : E) (σ : ℝ) (x : E), 0 < σ → b * σ < ‖x - y‖ → K b y σ x = 0 := by
      intro b hb y σ x hσ hx
      rw [hK]
      apply hχ0 b hb
      rw [le_div_iff₀ (pow_pos hσ 2)]
      calc b * σ ^ 2 ≤ (b * σ) ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hb.le two_ne_zero)
              (sq_nonneg σ)
        _ ≤ ‖x - y‖ ^ 2 := (pow_lt_pow_left₀ hx (mul_pos (one_pos.trans hb) hσ).le two_ne_zero).le
    have hK1 : ∀ b, 1 < b → ∀ (y : E) (σ : ℝ) (x : E), 0 < σ → ‖x - y‖ ≤ σ → K b y σ x = 1 := by
      intro b hb y σ x hσ hx
      rw [hK]
      exact hχ1 b hb _ ((div_le_one (pow_pos hσ 2)).mpr (pow_le_pow_left₀ (norm_nonneg _) hx 2))
    have hKd : ∀ b (y x : E) (σ : ℝ), 0 < σ →
        HasDerivAt (fun τ => K b y τ x) (D b y σ x * (-2 * ‖x - y‖ ^ 2 / σ ^ 3)) σ := by
      intro b y x σ hσ
      have hq : HasDerivAt (fun τ => ‖x - y‖ ^ 2 / τ ^ 2) (-2 * ‖x - y‖ ^ 2 / σ ^ 3) σ := by
        refine ((hasDerivAt_const σ (‖x - y‖ ^ 2)).div (hasDerivAt_pow 2 σ)
          (pow_ne_zero 2 hσ.ne')).congr_deriv ?_
        rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hσ.ne')) (pow_ne_zero 3 hσ.ne')]
        ring
      rw [show (fun τ => K b y τ x) = fun τ => χ b (‖x - y‖ ^ 2 / τ ^ 2) from
        funext fun τ => hK b y τ x, hD]
      exact ((hχC b).differentiable one_ne_zero _).hasDerivAt.comp σ hq
    have hPae : ∀ᵐ x ∂ν, ∀ v : E, ‖P x v‖ ≤ ‖v‖ ∧ ‖v - P x v‖ ≤ ‖v‖ ∧
        ‖P x v‖ ^ 2 = ‖v‖ ^ 2 - ‖v - P x v‖ ^ 2 := by
      filter_upwards [hν ▸ ae_restrict_of_ae htan] with x hx v
      obtain ⟨T, -, hT⟩ := hx
      rw [hT]
      have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
        (T.starProjection_inner_eq_zero v _ (T.starProjection_apply_mem v))
      rw [sub_add_cancel] at hpy
      refine ⟨T.norm_starProjection_apply_le v, ?_, ?_⟩
      · refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr ?_
        rw [hpy]
        exact le_add_of_nonneg_right (mul_self_nonneg _)
      · rw [sq, sq, sq, hpy]; ring
    have FV : ∀ b, 1 < b → ∀ (y : E) (σ : ℝ), 0 < σ → closedBall y (b * σ) ⊆ closedBall 0 ρ →
        ∫ x, ((n : ℝ) * K b y σ x + 2 / σ ^ 2 * D b y σ x * ‖P x (x - y)‖ ^ 2) ∂ν =
          -∫ x, inner ℝ (K b y σ x • (x - y)) (H x) ∂ν := by
      intro b hb y σ hσ hsub
      have hXz : ∀ x, x ∉ closedBall y (b * σ) → K b y σ x • (x - y) = 0 := fun x hx => by
        rw [mem_closedBall, dist_eq_norm, not_le] at hx
        rw [hK0 b hb y σ x hσ hx, zero_smul]
      have hXc : ContDiff ℝ 1 (fun x => K b y σ x • (x - y)) := by
        rw [show K b y σ = _ from funext (hK b y σ)]
        exact ((hχC b).comp ((((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)).smul
          (contDiff_id.sub contDiff_const)
      have hXts : tsupport (fun x => K b y σ x • (x - y)) ⊆ closedBall y (b * σ) :=
        closure_minimal (Function.support_subset_iff'.mpr hXz) isClosed_closedBall
      have hdiv0 : ∀ x, x ∉ closedBall (0 : E) ρ → LinearMap.trace ℝ E
          ((fderiv ℝ (fun x => K b y σ x • (x - y)) x).toLinearMap ∘ₗ (P x).toLinearMap) = 0 := by
        intro x hx
        have hfd : fderiv ℝ (fun x => K b y σ x • (x - y)) x = 0 := by
          by_contra hne
          exact hx (hsub (hXts (support_fderiv_subset ℝ hne)))
        rw [hfd, ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_comp, map_zero]
      have hinn0 : ∀ x, x ∉ closedBall (0 : E) ρ → inner ℝ (K b y σ x • (x - y)) (H x) = 0 :=
        fun x hx => by rw [hXz x (fun h => hx (hsub h)), inner_zero_left]
      have hFV' := ((setIntegral_eq_integral_of_forall_compl_eq_zero hdiv0).trans
        (hFV _ hXc (HasCompactSupport.intro (isCompact_closedBall y (b * σ)) hXz)
          (hXts.trans hsub))).trans
        (congrArg Neg.neg (setIntegral_eq_integral_of_forall_compl_eq_zero hinn0).symm)
      rw [← hν] at hFV'
      refine Eq.trans (integral_congr_ae ?_) hFV'
      filter_upwards [hν ▸ ae_restrict_of_ae htan] with x hx
      obtain ⟨T, hTn, hTx⟩ := hx
      have hKf : HasFDerivAt (K b y σ) (D b y σ x • ((σ ^ 2)⁻¹ • (2 • (innerSL ℝ (x - y)).comp
          (ContinuousLinearMap.id ℝ E)))) x := by
        rw [show K b y σ = _ from funext (hK b y σ), hD]
        exact ((hχC b).differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x
          (((hasFDerivAt_sub_const y).norm_sq).mul_const ((σ ^ 2)⁻¹))
      have hX : HasFDerivAt (fun x => K b y σ x • (x - y)) (K b y σ x • ContinuousLinearMap.id ℝ E +
          (D b y σ x • ((σ ^ 2)⁻¹ • (2 • (innerSL ℝ (x - y)).comp
            (ContinuousLinearMap.id ℝ E)))).smulRight (x - y)) x :=
        hKf.smul (hasFDerivAt_sub_const y)
      rw [hX.fderiv, hTx]
      have hproj : LinearMap.IsProj T (T.starProjection : E →ₗ[ℝ] E) :=
        ⟨fun v => T.starProjection_apply_mem v, fun v hv => T.starProjection_eq_self_iff.mpr hv⟩
      have hcomp : ((K b y σ x • ContinuousLinearMap.id ℝ E +
          (D b y σ x • ((σ ^ 2)⁻¹ • (2 • (innerSL ℝ (x - y)).comp
            (ContinuousLinearMap.id ℝ E)))).smulRight (x - y) : E →L[ℝ] E) : E →ₗ[ℝ] E) ∘ₗ
          (T.starProjection : E →ₗ[ℝ] E) =
          K b y σ x • (T.starProjection : E →ₗ[ℝ] E) +
            (((D b y σ x • ((σ ^ 2)⁻¹ • (2 • (innerSL ℝ (x - y)).comp
            (ContinuousLinearMap.id ℝ E))) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) ∘ₗ
              (T.starProjection : E →ₗ[ℝ] E)).smulRight (x - y) :=
        LinearMap.ext fun w => rfl
      rw [hcomp, map_add, map_smul, LinearMap.trace_smulRight, hproj.trace, hTn]
      have hinner : inner ℝ (x - y) (T.starProjection (x - y)) = ‖T.starProjection (x - y)‖ ^ 2 := by
        have h0 := T.starProjection_inner_eq_zero (x - y) (T.starProjection (x - y))
          (T.starProjection_apply_mem _)
        rw [inner_sub_left, sub_eq_zero] at h0
        rw [h0, real_inner_self_eq_norm_sq]
      have hLv : (((D b y σ x • ((σ ^ 2)⁻¹ • (2 • (innerSL ℝ (x - y)).comp
            (ContinuousLinearMap.id ℝ E))) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) ∘ₗ
              (T.starProjection : E →ₗ[ℝ] E)) (x - y) =
          D b y σ x * ((σ ^ 2)⁻¹ * (2 • inner ℝ (x - y) (T.starProjection (x - y)))) := rfl
      rw [hLv, hinner, smul_eq_mul, nsmul_eq_mul, div_eq_mul_inv, Nat.cast_ofNat]
      ring
    have HOL : ∀ b, 1 < b → ∀ (y : E) (σ : ℝ), 0 < σ →
        |∫ x, inner ℝ (K b y σ x • (x - y)) (H x) ∂ν| ≤
          b * σ * A * (∫ x, K b y σ x * 1 ∂ν) ^ (1 - 1 / p) := by
      intro b hb y σ hσ
      have hint : Integrable (fun x : E => K b y σ x * 1) ν :=
        Integrable.of_bound ((hKc b y σ).aestronglyMeasurable.mul_const 1) 1
          (Eventually.of_forall fun x => by
            rw [mul_one, Real.norm_of_nonneg (hK01 b y σ x).1]; exact (hK01 b y σ x).2)
      have hpq := Real.HolderConjugate.conjExponent hp1
      have hbσ : 0 ≤ b * σ := mul_nonneg (zero_le_one.trans hb.le) hσ.le
      have hpt : ∀ x, ENNReal.ofReal ‖inner ℝ (K b y σ x • (x - y)) (H x)‖ ≤
          ENNReal.ofReal (b * σ) * (‖H x‖ₑ * ENNReal.ofReal (K b y σ x * 1)) := by
        intro x
        have h1 : ‖x - y‖ * K b y σ x ≤ b * σ * K b y σ x := by
          rcases le_or_gt ‖x - y‖ (b * σ) with hx | hx
          · exact mul_le_mul_of_nonneg_right hx (hK01 b y σ x).1
          · rw [hK0 b hb y σ x hσ hx, mul_zero, mul_zero]
        rw [mul_one, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
          ← ENNReal.ofReal_mul hbσ]
        refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans ?_)
        rw [norm_smul, Real.norm_of_nonneg (hK01 b y σ x).1, mul_comm (K b y σ x)]
        calc ‖x - y‖ * K b y σ x * ‖H x‖ ≤ b * σ * K b y σ x * ‖H x‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = b * σ * (‖H x‖ * K b y σ x) := by ring
      have hHol := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq (f := fun x => ‖H x‖ₑ)
        (g := fun x => ENNReal.ofReal (K b y σ x * 1)) hHmν.enorm
        ((hKc b y σ).measurable.mul_const 1).ennreal_ofReal.aemeasurable
      have hq : ∫⁻ x, ENNReal.ofReal (K b y σ x * 1) ^ p.conjExponent ∂ν ≤
          ENNReal.ofReal (∫ x, K b y σ x * 1 ∂ν) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x => mul_nonneg (hK01 b y σ x).1 zero_le_one)]
        exact lintegral_mono fun x => ENNReal.rpow_le_self_of_le_one
          (ENNReal.ofReal_le_one.mpr ((mul_one _).trans_le (hK01 b y σ x).2)) hpq.symm.lt.le
      have hq' : 1 / p.conjExponent = 1 - 1 / p := by
        rw [one_div, one_div, ← hpq.one_sub_inv]
      have hθ0 : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one_of_le₀ hp1.le hp0.le)
      have hbound : ∫⁻ x, ENNReal.ofReal ‖inner ℝ (K b y σ x • (x - y)) (H x)‖ ∂ν ≤
          ENNReal.ofReal (b * σ) * (JH ^ (1 / p) *
            ENNReal.ofReal (∫ x, K b y σ x * 1 ∂ν) ^ (1 - 1 / p)) := by
        refine (lintegral_mono hpt).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hq', hJH]
        exact mul_le_mul_right ((hHol.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hq
          (by rw [hq']; exact hθ0)) _))) _
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_lintegral_norm _).trans ((ENNReal.toReal_mono (ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hJHfin (ENNReal.rpow_ne_top_of_nonneg
          hθ0 ENNReal.ofReal_ne_top))) hbound).trans (le_of_eq ?_))
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← hA, ENNReal.toReal_ofReal hbσ,
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
          (integral_nonneg fun x => mul_nonneg (hK01 b y σ x).1 zero_le_one)]
      exact (mul_assoc _ _ _).symm
    have DIFF : ∀ b, 1 < b → ∀ (y : E) (w : E → ℝ) (W : ℝ), AEStronglyMeasurable w ν →
        (∀ᵐ x ∂ν, |w x| ≤ W) → ∀ σ : ℝ, 0 < σ →
        Integrable (fun x => D b y σ x * (-2 * ‖x - y‖ ^ 2 / σ ^ 3) * w x) ν ∧
        HasDerivAt (fun τ => ∫ x, K b y τ x * w x ∂ν)
          (∫ x, D b y σ x * (-2 * ‖x - y‖ ^ 2 / σ ^ 3) * w x ∂ν) σ := by
      intro b hb y w W hw hW σ hσ
      obtain ⟨C, hC0, hC⟩ := hDB b hb
      have hb0 : 0 ≤ 4 * b / σ := div_nonneg (mul_nonneg zero_le_four (zero_le_one.trans hb.le)) hσ.le
      refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun τ x => K b y τ x * w x)
        (F' := fun τ x => D b y τ x * (-2 * ‖x - y‖ ^ 2 / τ ^ 3) * w x)
        (bound := fun _ => C * (4 * b / σ) * W)
        (Ioo_mem_nhds (half_lt_self hσ) (lt_two_mul_self hσ))
        (Eventually.of_forall fun τ => (hKc b y τ).aestronglyMeasurable.mul hw)
        (Integrable.of_bound ((hKc b y σ).aestronglyMeasurable.mul hw) W (hW.mono fun x hx => ?_))
        (((hDc b y σ).mul ((((continuous_id.sub continuous_const).norm.pow 2).const_mul
          (-2)).div_const _)).aestronglyMeasurable.mul hw)
        (hW.mono fun x hx τ hτ => ?_) (integrable_const _)
        (Eventually.of_forall fun x τ hτ => (hKd b y x τ ((half_pos hσ).trans hτ.1)).mul_const (w x))
      · rw [norm_mul, Real.norm_of_nonneg (hK01 b y σ x).1, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hK01 b y σ x).2).trans hx
      · have hτ0 : 0 < τ := (half_pos hσ).trans hτ.1
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hd : D b y τ x = 0
        · rw [hd, abs_zero, zero_mul, zero_mul]
          exact mul_nonneg (mul_nonneg hC0 hb0) ((abs_nonneg _).trans hx)
        · have hle := (hDsupp b hb y τ x hτ0 hd).2
          have h2 : |-2 * ‖x - y‖ ^ 2 / τ ^ 3| ≤ 4 * b / σ := by
            rw [abs_div, abs_mul, abs_neg, abs_two, abs_of_nonneg (sq_nonneg ‖x - y‖),
              abs_of_pos (pow_pos hτ0 3), div_le_div_iff₀ (pow_pos hτ0 3) hσ]
            calc 2 * ‖x - y‖ ^ 2 * σ ≤ 2 * (b * τ ^ 2) * (2 * τ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hle zero_le_two)
                    (by linarith only [hτ.1]) hσ.le
                    (mul_nonneg zero_le_two (mul_nonneg (zero_le_one.trans hb.le) (sq_nonneg τ)))
              _ = 4 * b * τ ^ 3 := by ring
          exact mul_le_mul (mul_le_mul (hC _ _ _) h2 (abs_nonneg _) hC0) hx (abs_nonneg _)
            (mul_nonneg hC0 hb0)
    have hq0 : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one_of_le₀ hp1.le hp0.le)
    have hq1 : 1 - 1 / p ≤ 1 := sub_le_self _ (one_div_nonneg.mpr hp0.le)
    have RI : ∀ σ : ℝ, 0 < σ → ∀ I : ℝ, 0 ≤ I →
        (σ ^ n)⁻¹ * I ^ (1 - 1 / p) ≤ σ ^ (α - 1) * (1 + (σ ^ n)⁻¹ * I) := by
      intro σ hσ I hI
      have hS : 0 < (σ ^ n)⁻¹ := inv_pos.mpr (pow_pos hσ n)
      have hexp : ((σ ^ n)⁻¹) ^ (1 - (1 - 1 / p)) = σ ^ (α - 1) := by
        rw [Real.inv_rpow (pow_nonneg hσ.le n), ← Real.rpow_natCast, ← Real.rpow_mul hσ.le,
          ← Real.rpow_neg hσ.le, hα]
        congr 1
        field_simp
        ring
      have ht : ((σ ^ n)⁻¹ * I) ^ (1 - 1 / p) ≤ 1 + (σ ^ n)⁻¹ * I := by
        rcases le_or_gt ((σ ^ n)⁻¹ * I) 1 with h | h
        · exact (Real.rpow_le_one (mul_nonneg hS.le hI) h hq0).trans
            (le_add_of_nonneg_right (mul_nonneg hS.le hI))
        · exact ((Real.rpow_le_rpow_of_exponent_le h.le hq1).trans_eq (Real.rpow_one _)).trans
            (le_add_of_nonneg_left zero_le_one)
      calc (σ ^ n)⁻¹ * I ^ (1 - 1 / p)
          = ((σ ^ n)⁻¹) ^ (1 - (1 - 1 / p)) * ((σ ^ n)⁻¹ * I) ^ (1 - 1 / p) := by
            rw [Real.mul_rpow hS.le hI, ← mul_assoc, ← Real.rpow_add hS, sub_add_cancel,
              Real.rpow_one]
        _ ≤ σ ^ (α - 1) * (1 + (σ ^ n)⁻¹ * I) := by
            rw [hexp]; exact mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hσ.le _)
    have hpowd : ∀ σ : ℝ, 0 < σ →
        HasDerivAt (fun σ : ℝ => (σ ^ n)⁻¹) (-(n : ℝ) * (σ ^ n)⁻¹ / σ) σ := by
      intro σ hσ
      refine ((hasDerivAt_pow n σ).inv (pow_ne_zero n hσ.ne')).congr_deriv ?_
      have h1 : σ ^ (n - 1) * σ = σ ^ n := pow_sub_one_mul (Nat.one_le_iff_ne_zero.mp hn) σ
      have hσ' : σ ≠ 0 := hσ.ne'
      rw [← h1]
      field_simp
    have DI : ∀ b, 1 < b → ∀ (y : E) (σ : ℝ), 0 < σ → closedBall y (b * σ) ⊆ closedBall 0 ρ →
        ∀ (w : E → ℝ) (W : ℝ), AEStronglyMeasurable w ν → (∀ᵐ x ∂ν, |w x| ≤ W) →
        (∀ᵐ x ∂ν, 0 ≤ w x ∧ ‖x - y‖ ^ (n + 2) * w x ≤ ‖(x - y) - P x (x - y)‖ ^ 2) →
        ∫ x, D b y σ x * (-2 * ‖x - y‖ ^ 2 / σ ^ 3) * w x ∂ν ≤
          (-(n : ℝ) * (σ ^ n)⁻¹ / σ * ∫ x, K b y σ x * 1 ∂ν +
            (σ ^ n)⁻¹ * ∫ x, D b y σ x * (-2 * ‖x - y‖ ^ 2 / σ ^ 3) * 1 ∂ν) +
          b * A * σ ^ (α - 1) * (1 + (σ ^ n)⁻¹ * ∫ x, K b y σ x * 1 ∂ν) := by
      intro b hb y σ hσ hsub w W hw hW hwk
      obtain ⟨C, hC0, hC⟩ := hDB b hb
      have hσ2 : 0 < σ ^ 2 := pow_pos hσ 2
      have hS : 0 < σ ^ n := pow_pos hσ n
      have h2σ : 0 < 2 / σ ^ 2 := div_pos two_pos hσ2
      have hmP : AEStronglyMeasurable (fun x : E => ‖P x (x - y)‖ ^ 2) ν :=
        ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂ hPmν
          (continuous_id.sub continuous_const).aestronglyMeasurable).norm.pow 2
      have hint1 : Integrable (fun x : E => K b y σ x * 1) ν :=
        Integrable.of_bound ((hKc b y σ).aestronglyMeasurable.mul_const 1) 1
          (Eventually.of_forall fun x => by
            rw [mul_one, Real.norm_of_nonneg (hK01 b y σ x).1]; exact (hK01 b y σ x).2)
      have hint2 := (DIFF b hb y (fun _ => 1) 1 aestronglyMeasurable_const
        (Eventually.of_forall fun _ => (abs_one).le) σ hσ).1
      have hint4 := (DIFF b hb y w W hw hW σ hσ).1
      have hint3 : Integrable (fun x => (n : ℝ) * K b y σ x +
          2 / σ ^ 2 * D b y σ x * ‖P x (x - y)‖ ^ 2) ν := by
        refine Integrable.of_bound (((hKc b y σ).aestronglyMeasurable.const_mul _).add
          (((hDc b y σ).aestronglyMeasurable.const_mul _).mul hmP))
          (n + 2 / σ ^ 2 * C * (b * σ ^ 2)) (hPae.mono fun x hx => ?_)
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, Nat.abs_cast, abs_of_nonneg (hK01 b y σ x).1]
          exact mul_le_of_le_one_right (Nat.cast_nonneg n) (hK01 b y σ x).2
        · rw [abs_mul, abs_mul, abs_of_pos h2σ, abs_of_nonneg (sq_nonneg ‖P x (x - y)‖)]
          by_cases hd : D b y σ x = 0
          · rw [hd, abs_zero, mul_zero, zero_mul]
            exact mul_nonneg (mul_nonneg h2σ.le hC0) (mul_nonneg (zero_le_one.trans hb.le) hσ2.le)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left (hC _ _ _) h2σ.le)
              ((pow_le_pow_left₀ (norm_nonneg _) (hx (x - y)).1 2).trans
                (hDsupp b hb y σ x hσ hd).2) (sq_nonneg _) (mul_nonneg h2σ.le hC0)
      have algP : ∀ (d k w' q P2 : ℝ), σ * σ ^ n * (d * (-2 * q / σ ^ 3) * w') + n * (k * 1) -
          σ * (d * (-2 * q / σ ^ 3) * 1) =
          n * k + 2 / σ ^ 2 * d * P2 + 2 / σ ^ 2 * (-d) * (σ ^ n * q * w' - (q - P2)) := by
        intro d k w' q P2
        field_simp
        ring
      have hkey : σ * σ ^ n * (∫ x, D b y σ x * (-2 * ‖x - y‖ ^ 2 / σ ^ 3) * w x ∂ν) +
          (n : ℝ) * (∫ x, K b y σ x * 1 ∂ν) -
          σ * (∫ x, D b y σ x * (-2 * ‖x - y‖ ^ 2 / σ ^ 3) * 1 ∂ν) ≤
          |∫ x, inner ℝ (K b y σ x • (x - y)) (H x) ∂ν| := by
        have hlin : σ * σ ^ n * (∫ x, D b y σ x * (-2 * ‖x - y‖ ^ 2 / σ ^ 3) * w x ∂ν) +
            (n : ℝ) * (∫ x, K b y σ x * 1 ∂ν) -
            σ * (∫ x, D b y σ x * (-2 * ‖x - y‖ ^ 2 / σ ^ 3) * 1 ∂ν) =
            ∫ x, (σ * σ ^ n * (D b y σ x * (-2 * ‖x - y‖ ^ 2 / σ ^ 3) * w x) +
              n * (K b y σ x * 1) - σ * (D b y σ x * (-2 * ‖x - y‖ ^ 2 / σ ^ 3) * 1)) ∂ν := by
          rw [integral_sub, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
          · exact hint4.const_mul _
          · exact hint1.const_mul _
          · exact (hint4.const_mul _).add (hint1.const_mul _)
          · exact hint2.const_mul _
        rw [hlin]
        refine (integral_mono_ae (((hint4.const_mul _).add (hint1.const_mul _)).sub
          (hint2.const_mul _)) hint3 ?_).trans ((FV b hb y σ hσ hsub).trans_le (neg_le_abs _))
        · filter_upwards [hPae, hwk] with x hx hwx
          dsimp only [Pi.add_apply, Pi.sub_apply]
          have halg := algP (D b y σ x) (K b y σ x) (w x) (‖x - y‖ ^ 2)
            (‖P x (x - y)‖ ^ 2)
          have h3 : 2 / σ ^ 2 * (-D b y σ x) * (σ ^ n * ‖x - y‖ ^ 2 * w x -
              (‖x - y‖ ^ 2 - ‖P x (x - y)‖ ^ 2)) ≤ (0 : ℝ) := by
            rw [(hx (x - y)).2.2, sub_sub_cancel]
            by_cases hd : D b y σ x = 0
            · simp [hd]
            · apply mul_nonpos_of_nonneg_of_nonpos
              · exact mul_nonneg h2σ.le (neg_nonneg.mpr (hDneg b hb y σ x))
              · apply sub_nonpos.mpr
                apply le_trans ?_ hwx.2
                have h2 : σ ≤ ‖x - y‖ := (pow_le_pow_iff_left₀ hσ.le (norm_nonneg _) two_ne_zero).mp
                  (hDsupp b hb y σ x hσ hd).1
                rw [pow_add, mul_assoc, mul_assoc]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ.le h2 n)
                  (mul_nonneg (sq_nonneg ‖x - y‖) hwx.1)
          conv_lhs => rw [halg]
          linarith only [h3]
      have hri := RI σ hσ (∫ x, K b y σ x * 1 ∂ν)
        (integral_nonneg fun x => mul_nonneg (hK01 b y σ x).1 zero_le_one)
      have alg : ∀ Iw I I' Ea : ℝ, σ * σ ^ n * Iw + n * I - σ * I' ≤ Ea →
          Ea ≤ b * σ * A * I ^ (1 - 1 / p) →
          (σ ^ n)⁻¹ * I ^ (1 - 1 / p) ≤ σ ^ (α - 1) * (1 + (σ ^ n)⁻¹ * I) →
          Iw ≤ (-(n : ℝ) * (σ ^ n)⁻¹ / σ * I + (σ ^ n)⁻¹ * I') +
            b * A * σ ^ (α - 1) * (1 + (σ ^ n)⁻¹ * I) := by
        intro Iw I I' Ea h1 h2 h3
        have hσS : 0 < σ * σ ^ n := mul_pos hσ hS
        have h4 := mul_le_mul_of_nonneg_left h3
          (mul_nonneg hσS.le (mul_nonneg (zero_le_one.trans hb.le) hA0))
        rw [← mul_le_mul_iff_of_pos_left hσS]
        have e : σ * σ ^ n * ((-(n : ℝ) * (σ ^ n)⁻¹ / σ * I + (σ ^ n)⁻¹ * I') +
            b * A * σ ^ (α - 1) * (1 + (σ ^ n)⁻¹ * I)) =
            σ * I' - n * I + σ * σ ^ n * (b * A) * (σ ^ (α - 1) * (1 + (σ ^ n)⁻¹ * I)) := by
          field_simp
          ring
        have e2 : σ * σ ^ n * (b * A) * ((σ ^ n)⁻¹ * I ^ (1 - 1 / p)) =
            b * σ * A * I ^ (1 - 1 / p) := by
          field_simp
        rw [e]
        linarith only [h1, h2, h4, e2]
      exact alg _ _ _ _ hkey (HOL b hb y σ hσ) hri
    have P1b : ∀ b, 1 < b → ∀ (y : E) (R : ℝ), closedBall y R ⊆ closedBall 0 ρ →
        ∀ s r : ℝ, 0 < s → s ≤ r → b * r < R →
        1 + (s ^ n)⁻¹ * ∫ x, K b y s x * 1 ∂ν ≤
          (1 + (r ^ n)⁻¹ * ∫ x, K b y r x * 1 ∂ν) * Real.exp (b * A * (r ^ α / α)) := by
      intro b hb y R hR s r hs hsr hr
      have hb0 : 0 < b := one_pos.trans hb
      have hGd : ∀ σ ∈ Ioo 0 (R / b), ∃ g, HasDerivAt (fun σ => (1 + (σ ^ n)⁻¹ *
          ∫ x, K b y σ x * 1 ∂ν) * Real.exp (b * A * (σ ^ α / α))) g σ ∧ 0 ≤ g := by
        intro σ hσ
        have hσ0 : 0 < σ := hσ.1
        have hbσ : b * σ < R := by
          have h := hσ.2
          rwa [lt_div_iff₀ hb0, mul_comm] at h
        obtain ⟨-, hI⟩ := DIFF b hb y (fun _ => 1) 1 aestronglyMeasurable_const
          (Eventually.of_forall fun _ => (abs_one).le) σ hσ0
        have hF : HasDerivAt (fun σ => Real.exp (b * A * (σ ^ α / α)))
            (Real.exp (b * A * (σ ^ α / α)) * (b * A * σ ^ (α - 1))) σ := by
          refine ((((Real.hasDerivAt_rpow_const (p := α) (Or.inl hσ0.ne')).div_const α).const_mul
            (b * A)).exp).congr_deriv ?_
          rw [mul_div_cancel_left₀ _ hα0.ne']
        have hu : HasDerivAt (fun σ => 1 + (σ ^ n)⁻¹ * ∫ x, K b y σ x * 1 ∂ν)
            (-(n : ℝ) * (σ ^ n)⁻¹ / σ * ∫ x, K b y σ x * 1 ∂ν +
              (σ ^ n)⁻¹ * ∫ x, D b y σ x * (-2 * ‖x - y‖ ^ 2 / σ ^ 3) * 1 ∂ν) σ :=
          ((hpowd σ hσ0).mul hI).const_add 1
        refine ⟨_, hu.mul hF, ?_⟩
        have hdi := DI b hb y σ hσ0 ((closedBall_subset_closedBall hbσ.le).trans hR) (fun _ => 0) 0
          aestronglyMeasurable_const (Eventually.of_forall fun _ => (abs_zero).le)
          (Eventually.of_forall fun x => ⟨le_rfl, by rw [mul_zero]; exact sq_nonneg _⟩)
        simp only [mul_zero, integral_zero] at hdi
        have hE := Real.exp_pos (b * A * (σ ^ α / α))
        calc (0 : ℝ) ≤ Real.exp (b * A * (σ ^ α / α)) * ((-(n : ℝ) * (σ ^ n)⁻¹ / σ *
              ∫ x, K b y σ x * 1 ∂ν + (σ ^ n)⁻¹ * ∫ x, D b y σ x * (-2 * ‖x - y‖ ^ 2 / σ ^ 3) * 1 ∂ν) +
              b * A * σ ^ (α - 1) * (1 + (σ ^ n)⁻¹ * ∫ x, K b y σ x * 1 ∂ν)) :=
            mul_nonneg hE.le (by linarith only [hdi])
          _ = _ := by ring
      have hmono : MonotoneOn (fun σ => (1 + (σ ^ n)⁻¹ * ∫ x, K b y σ x * 1 ∂ν) *
          Real.exp (b * A * (σ ^ α / α))) (Ioo 0 (R / b)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 (R / b))
          (fun σ hσ => (hGd σ hσ).choose_spec.1.continuousAt.continuousWithinAt) ?_ ?_
        · rw [interior_Ioo]
          exact fun σ hσ => (hGd σ hσ).choose_spec.1.differentiableAt.differentiableWithinAt
        · rw [interior_Ioo]
          intro σ hσ
          rw [(hGd σ hσ).choose_spec.1.deriv]
          exact (hGd σ hσ).choose_spec.2
      have hrR : r < R / b := by rw [lt_div_iff₀ hb0, mul_comm]; exact hr
      refine le_trans ?_ (hmono ⟨hs, hsr.trans_lt hrR⟩ ⟨hs.trans_le hsr, hrR⟩ hsr)
      exact le_mul_of_one_le_right (add_nonneg zero_le_one (mul_nonneg
        (inv_nonneg.mpr (pow_nonneg hs.le n))
        (integral_nonneg fun x => mul_nonneg (hK01 b y s x).1 zero_le_one)))
        (Real.one_le_exp (mul_nonneg (mul_nonneg hb0.le hA0)
          (div_nonneg (Real.rpow_nonneg hs.le _) hα0.le)))
    have hbm1 : ∀ m : ℕ, 1 < 1 + 1 / ((m : ℝ) + 1) := fun m =>
      lt_add_of_pos_right 1 Nat.one_div_pos_of_nat
    have hbm : Tendsto (fun m : ℕ => 1 + 1 / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [add_zero] at h
    have LIM : ∀ (y : E) (w : E → ℝ) (W : ℝ), AEStronglyMeasurable w ν → (∀ᵐ x ∂ν, |w x| ≤ W) →
        ∀ σ : ℝ, 0 < σ → Tendsto (fun m : ℕ => ∫ x, K (1 + 1 / ((m : ℝ) + 1)) y σ x * w x ∂ν)
          atTop (𝓝 (∫ x, (closedBall y σ).indicator w x ∂ν)) := by
      intro y w W hw hW σ hσ
      refine tendsto_integral_of_dominated_convergence (fun _ => W)
        (fun m => (hKc _ y σ).aestronglyMeasurable.mul hw) (integrable_const W)
        (fun m => hW.mono fun x hx => ?_) (Eventually.of_forall fun x => ?_)
      · rw [norm_mul, Real.norm_of_nonneg (hK01 _ y σ x).1, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hK01 _ y σ x).2).trans hx
      · by_cases hx : x ∈ closedBall y σ
        · rw [indicator_of_mem hx]
          refine tendsto_const_nhds.congr fun m => ?_
          rw [mem_closedBall, dist_eq_norm] at hx
          rw [hK1 _ (hbm1 m) y σ x hσ hx, one_mul]
        · rw [indicator_of_notMem hx]
          rw [mem_closedBall, dist_eq_norm, not_le] at hx
          have hev : ∀ᶠ m : ℕ in atTop, (1 + 1 / ((m : ℝ) + 1)) * σ < ‖x - y‖ :=
            (hbm.mul_const σ).eventually (gt_mem_nhds (by rwa [one_mul]))
          refine tendsto_const_nhds.congr' (hev.mono fun m hm => ?_)
          beta_reduce
          rw [hK0 _ (hbm1 m) y σ x hσ hm, zero_mul]
    obtain ⟨v, hv⟩ := hunit
    have hRρ : ∀ (y : E) (R : ℝ), 0 ≤ R → closedBall y R ⊆ closedBall 0 ρ → R ≤ ρ := by
      intro y R hR hsub
      have h1 := hsub (show y + R • v ∈ closedBall y R by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
          Real.norm_of_nonneg hR])
      have h2 := hsub (show y - R • v ∈ closedBall y R by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hv, mul_one,
          Real.norm_of_nonneg hR])
      rw [mem_closedBall_zero_iff] at h1 h2
      have h3 : ‖(y + R • v) - (y - R • v)‖ = 2 * R := by
        rw [add_sub_sub_cancel, ← two_smul ℝ (R • v), norm_smul, norm_smul, hv, mul_one,
          Real.norm_of_nonneg hR, Real.norm_two]
      linarith only [h1, h2, h3, norm_sub_le (y + R • v) (y - R • v)]
    have hνball : ∀ (y : E) (R σ : ℝ), closedBall y R ⊆ closedBall 0 ρ → σ ≤ R →
        ∫ x, (closedBall y σ).indicator (fun _ => (1 : ℝ)) x ∂ν = (μ (closedBall y σ)).toReal := by
      intro y R σ hR hσR
      refine (integral_indicator_one measurableSet_closedBall).trans ?_
      rw [measureReal_def, hν,
        Measure.restrict_apply measurableSet_closedBall,
        inter_eq_left.mpr ((closedBall_subset_closedBall hσR).trans hR)]
    have P1 : ∀ (y : E) (R : ℝ), closedBall y R ⊆ closedBall 0 ρ → ∀ s r : ℝ, 0 < s → s ≤ r →
        r < R → 1 + (s ^ n)⁻¹ * (μ (closedBall y s)).toReal ≤
          (1 + (r ^ n)⁻¹ * (μ (closedBall y r)).toReal) * Real.exp (Λ / 4) := by
      intro y R hR s r hs hsr hrR
      have hr0 : 0 < r := hs.trans_le hsr
      have hrρ : r ≤ ρ := hrR.le.trans (hRρ y R (hr0.trans hrR).le hR)
      have hls := LIM y (fun _ => 1) 1 aestronglyMeasurable_const
        (Eventually.of_forall fun _ => (abs_one).le) s hs
      have hlr := LIM y (fun _ => 1) 1 aestronglyMeasurable_const
        (Eventually.of_forall fun _ => (abs_one).le) r hr0
      rw [hνball y R s hR (hsr.trans hrR.le)] at hls
      rw [hνball y R r hR hrR.le] at hlr
      have hexp : Tendsto (fun m : ℕ => Real.exp ((1 + 1 / ((m : ℝ) + 1)) * (Λ / 4))) atTop
          (𝓝 (Real.exp (Λ / 4))) := by
        have h := (hbm.mul_const (Λ / 4)).rexp
        rwa [one_mul] at h
      refine le_of_tendsto_of_tendsto ((hls.const_mul _).const_add 1)
        (((hlr.const_mul _).const_add 1).mul hexp) ?_
      filter_upwards [(hbm.mul_const r).eventually (gt_mem_nhds (by rwa [one_mul] : 1 * r < R))]
        with m hm
      refine (P1b _ (hbm1 m) y R hR s r hs hsr hm).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_)
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hAΛ r hr0.le hrρ) (zero_le_one.trans (hbm1 m).le)
      · exact add_nonneg zero_le_one (mul_nonneg (inv_nonneg.mpr (pow_nonneg hr0.le n))
          (integral_nonneg fun x => mul_nonneg (hK01 _ y r x).1 zero_le_one))
    have hE0 := Real.exp_pos Λ
    have hE4 : Real.exp (Λ / 4) ≤ Real.exp Λ := Real.exp_le_exp.mpr (by linarith only [hΛ0])
    have hEΛ : Real.exp Λ - 1 ≤ Λ * Real.exp Λ := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-Λ)) hE0.le
      rw [Real.exp_neg, mul_inv_cancel₀ hE0.ne'] at h
      linarith only [h]
    have M1 : ∀ (y : E) (R s r : ℝ), 0 < s → s ≤ r → r < R → closedBall y R ⊆ closedBall 0 ρ →
        (μ (closedBall y s)).toReal / s ^ n ≤ Real.exp (2 * Λ) *
          ((μ (closedBall y r)).toReal / r ^ n) + 2 * Real.exp Λ * Λ := by
      intro y R s r hs hsr hrR hR
      have h := P1 y R hR s r hs hsr hrR
      have hu0 : 0 ≤ (r ^ n)⁻¹ * (μ (closedBall y r)).toReal :=
        mul_nonneg (inv_nonneg.mpr (pow_nonneg (hs.le.trans hsr) n)) ENNReal.toReal_nonneg
      have h3 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hΛ0] :
        Λ / 4 ≤ 2 * Λ)) hu0
      rw [div_eq_inv_mul, div_eq_inv_mul]
      linarith only [h, h3, hE4, hEΛ, mul_pos hΛ0 hE0]
    have DENS : ∀ᵐ z ∂μ, ∀ R' s' : ℝ, 0 < s' → s' < R' → closedBall z R' ⊆ closedBall 0 ρ →
        (1 + ω) * Real.exp (-(Λ / 4)) - 1 ≤ (s' ^ n)⁻¹ * (μ (closedBall z s')).toReal := by
      filter_upwards [hdens, hθ1] with z hz hz1
      intro R' s' hs' hsR' hR'
      have hθ0 : 0 ≤ θ z := zero_le_one.trans hz1
      have hlim : Tendsto (fun t => (t ^ n)⁻¹ * (μ (closedBall z t)).toReal) (𝓝[>] 0)
          (𝓝 (ω * θ z)) := by
        have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hz
        rw [ENNReal.toReal_ofReal hθ0] at h1
        refine (h1.const_mul ω).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : 0 < t ^ n := pow_pos ht n
        rw [Function.comp_apply, ENNReal.toReal_div,
          ENNReal.toReal_ofReal (mul_nonneg hω.le ht0.le)]
        field_simp
      have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 + (t ^ n)⁻¹ * (μ (closedBall z t)).toReal ≤
          (1 + (s' ^ n)⁻¹ * (μ (closedBall z s')).toReal) * Real.exp (Λ / 4) := by
        filter_upwards [Ioc_mem_nhdsGT hs', self_mem_nhdsWithin] with t ht ht0
        exact P1 z R' hR' t s' ht0 ht.2 hsR'
      have h1 := le_of_tendsto (hlim.const_add 1) hle
      have h2 := le_mul_of_one_le_right hω.le hz1
      have h3 := Real.exp_pos (Λ / 4)
      rw [Real.exp_neg, ← div_eq_mul_inv, sub_le_iff_le_add, div_le_iff₀ h3]
      linarith only [h1, h2]
    have M2c : ∀ y ∈ μ.support, ∀ R s : ℝ, 0 < s → s < R → closedBall y R ⊆ closedBall 0 ρ →
        ((1 + ω) * Real.exp (-(Λ / 4)) - 1) * s ^ n ≤ (μ (closedBall y s)).toReal := by
      intro y hy R s hs hsR hR
      have hfin : μ (closedBall y s) ≠ ∞ :=
        (measure_mono ((closedBall_subset_closedBall hsR.le).trans hR)).trans_lt hμρ |>.ne
      have hc : ∀ η : ℝ, 0 < η → η < s → ((1 + ω) * Real.exp (-(Λ / 4)) - 1) * (s - η) ^ n ≤
          (μ (closedBall y s)).toReal := by
        intro η hη hηs
        have hpos : 0 < μ (ball y η) := (Measure.mem_support_iff_forall y).mp hy _ (ball_mem_nhds y hη)
        obtain ⟨z, hz, hzd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
          (ae_restrict_of_ae DENS)
        have hzy : dist z y ≤ η := (mem_ball.mp hz).le
        have hsη : 0 < s - η := sub_pos.mpr hηs
        have h := hzd (R - η) (s - η) hsη (by linarith only [hsR])
          ((closedBall_subset_closedBall' (by linarith only [hzy])).trans hR)
        have hsub : closedBall z (s - η) ⊆ closedBall y s :=
          closedBall_subset_closedBall' (by linarith only [hzy])
        calc ((1 + ω) * Real.exp (-(Λ / 4)) - 1) * (s - η) ^ n
            ≤ ((s - η) ^ n)⁻¹ * (μ (closedBall z (s - η))).toReal * (s - η) ^ n :=
              mul_le_mul_of_nonneg_right h (pow_nonneg hsη.le n)
          _ = (μ (closedBall z (s - η))).toReal := by
              rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hsη.ne'), one_mul]
          _ ≤ (μ (closedBall y s)).toReal := ENNReal.toReal_mono hfin (measure_mono hsub)
      have hlim : Tendsto (fun η => ((1 + ω) * Real.exp (-(Λ / 4)) - 1) * (s - η) ^ n) (𝓝[>] 0)
          (𝓝 (((1 + ω) * Real.exp (-(Λ / 4)) - 1) * s ^ n)) := by
        have h : Tendsto (fun η : ℝ => ((1 + ω) * Real.exp (-(Λ / 4)) - 1) * (s - η) ^ n) (𝓝 0)
            (𝓝 (((1 + ω) * Real.exp (-(Λ / 4)) - 1) * (s - 0) ^ n)) :=
          ((tendsto_const_nhds.sub tendsto_id).pow n).const_mul _
        rw [sub_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto hlim (by
        filter_upwards [Ioo_mem_nhdsGT hs] with η hη
        exact hc η hη.1 hη.2)
    have hc1 : Real.exp (-Λ) * (ω - Λ) ≤ (1 + ω) * Real.exp (-(Λ / 4)) - 1 := by
      have e1 : Real.exp (-Λ) ≤ Real.exp (-(Λ / 4)) := Real.exp_le_exp.mpr (by linarith only [hΛ0])
      have e2 : 1 - Λ / 4 ≤ Real.exp (-(Λ / 4)) := by linarith only [Real.add_one_le_exp (-(Λ / 4))]
      have e3 : 1 / 2 ≤ Real.exp (-(Λ / 2)) := by
        linarith only [Real.add_one_le_exp (-(Λ / 2)), hΛ1]
      have e4 : 1 / 4 ≤ Real.exp (-Λ) := by
        have h := mul_le_mul e3 e3 (by norm_num) (Real.exp_pos _).le
        rw [← Real.exp_add, show -(Λ / 2) + -(Λ / 2) = -Λ by ring] at h
        linarith only [h]
      linarith only [mul_le_mul_of_nonneg_left e1 hω.le, mul_le_mul_of_nonneg_left e4 hΛ0.le, e2]
    have M2 : ∀ y ∈ μ.support, ∀ R s : ℝ, 0 < s → s < R → closedBall y R ⊆ closedBall 0 ρ →
        Real.exp (-Λ) * (ω - Λ) * s ^ n ≤ (μ (closedBall y s)).toReal := fun y hy R s hs hsR hR =>
      (mul_le_mul_of_nonneg_right hc1 (pow_nonneg hs.le n)).trans (M2c y hy R s hs hsR hR)
    obtain ⟨k, hk⟩ : ∃ k : E → ℝ, ∀ x, k x = ‖x - P x x‖ ^ 2 / ‖x‖ ^ (n + 2) := ⟨_, fun _ => rfl⟩
    have hk0 : ∀ x, 0 ≤ k x := fun x => by
      rw [hk]; exact div_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _)
    have hSm : ∀ t : ℝ, MeasurableSet {x : E | t < ‖x‖} := fun t =>
      measurableSet_lt measurable_const continuous_norm.measurable
    have hwm : ∀ t : ℝ, AEStronglyMeasurable ({x : E | t < ‖x‖}.indicator k) ν := by
      intro t
      refine AEStronglyMeasurable.indicator ?_ (hSm t)
      rw [show k = fun x => ‖x - P x x‖ ^ 2 / ‖x‖ ^ (n + 2) from funext hk]
      exact ((aestronglyMeasurable_id.sub ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
        hPmν aestronglyMeasurable_id)).norm.pow 2).div₀
        ((continuous_norm.pow (n + 2)).aestronglyMeasurable)
    have hwb : ∀ t : ℝ, 0 < t → ∀ᵐ x ∂ν, |{x : E | t < ‖x‖}.indicator k x| ≤ (t ^ n)⁻¹ := by
      intro t ht
      filter_upwards [hPae] with x hx
      by_cases hxt : x ∈ {x : E | t < ‖x‖}
      · rw [indicator_of_mem hxt, abs_of_nonneg (hk0 x), hk]
        have hx0 : 0 < ‖x‖ := ht.trans hxt
        calc ‖x - P x x‖ ^ 2 / ‖x‖ ^ (n + 2) ≤ ‖x‖ ^ 2 / ‖x‖ ^ (n + 2) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hx x).2.1 2)
                (pow_nonneg hx0.le _)
          _ = (‖x‖ ^ n)⁻¹ := by
              rw [pow_add, mul_comm, ← div_div, div_self (pow_ne_zero 2 hx0.ne'), one_div]
          _ ≤ (t ^ n)⁻¹ := inv_anti₀ (pow_pos ht n) (pow_le_pow_left₀ ht.le (le_of_lt hxt) n)
      · rw [indicator_of_notMem hxt, abs_zero]; exact inv_nonneg.mpr (pow_nonneg ht.le n)
    have hwk : ∀ t : ℝ, 0 < t → ∀ᵐ x ∂ν, 0 ≤ {x : E | t < ‖x‖}.indicator k x ∧
        ‖x - 0‖ ^ (n + 2) * {x : E | t < ‖x‖}.indicator k x ≤ ‖(x - 0) - P x (x - 0)‖ ^ 2 := by
      intro t ht
      refine Eventually.of_forall fun x => ?_
      rw [sub_zero]
      by_cases hxt : x ∈ {x : E | t < ‖x‖}
      · rw [indicator_of_mem hxt, hk, mul_comm, div_mul_cancel₀ _
          (pow_ne_zero _ (ht.trans hxt).ne')]
        exact ⟨div_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _), le_rfl⟩
      · rw [indicator_of_notMem hxt, mul_zero]; exact ⟨le_rfl, sq_nonneg _⟩
    have P2b : ∀ b, 1 < b → ∀ t r : ℝ, 0 < t → t ≤ r → b * r < ρ →
        ∫ x, K b 0 r x * {x : E | t < ‖x‖}.indicator k x ∂ν -
            ∫ x, K b 0 t x * {x : E | t < ‖x‖}.indicator k x ∂ν ≤
          ((r ^ n)⁻¹ * ∫ x, K b 0 r x * 1 ∂ν - (t ^ n)⁻¹ * ∫ x, K b 0 t x * 1 ∂ν) +
          (1 + (r ^ n)⁻¹ * ∫ x, K b 0 r x * 1 ∂ν) * Real.exp (b * A * (r ^ α / α)) *
            (b * A * (r ^ α / α)) := by
      intro b hb t r ht htr hr
      have hb0 : 0 < b := one_pos.trans hb
      obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (1 + (r ^ n)⁻¹ * ∫ x, K b 0 r x * 1 ∂ν) *
          Real.exp (b * A * (r ^ α / α)) := ⟨_, rfl⟩
      have hGd : ∀ σ ∈ Icc t r, ∃ g, HasDerivAt (fun σ =>
          ∫ x, K b 0 σ x * {x : E | t < ‖x‖}.indicator k x ∂ν -
          (σ ^ n)⁻¹ * ∫ x, K b 0 σ x * 1 ∂ν - C * (b * A * (σ ^ α / α))) g σ ∧ g ≤ 0 := by
        intro σ hσ
        have hσ0 : 0 < σ := ht.trans_le hσ.1
        have hbσ : b * σ < ρ := (mul_le_mul_of_nonneg_left hσ.2 hb0.le).trans_lt hr
        obtain ⟨-, hL⟩ := DIFF b hb 0 _ _ (hwm t) (hwb t ht) σ hσ0
        obtain ⟨-, hI⟩ := DIFF b hb 0 (fun _ => 1) 1 aestronglyMeasurable_const
          (Eventually.of_forall fun _ => (abs_one).le) σ hσ0
        have hu : HasDerivAt (fun σ => (σ ^ n)⁻¹ * ∫ x, K b 0 σ x * 1 ∂ν)
            (-(n : ℝ) * (σ ^ n)⁻¹ / σ * ∫ x, K b 0 σ x * 1 ∂ν +
              (σ ^ n)⁻¹ * ∫ x, D b 0 σ x * (-2 * ‖x - 0‖ ^ 2 / σ ^ 3) * 1 ∂ν) σ :=
          (hpowd σ hσ0).mul hI
        have hF : HasDerivAt (fun σ => C * (b * A * (σ ^ α / α))) (C * (b * A * σ ^ (α - 1))) σ := by
          refine ((((Real.hasDerivAt_rpow_const (p := α) (Or.inl hσ0.ne')).div_const α).const_mul
            (b * A)).const_mul C).congr_deriv ?_
          rw [mul_div_cancel_left₀ _ hα0.ne']
        refine ⟨_, (hL.sub hu).sub hF, ?_⟩
        have hdi := DI b hb 0 σ hσ0 (closedBall_subset_closedBall hbσ.le) _ _ (hwm t) (hwb t ht)
          (hwk t ht)
        have hP := P1b b hb 0 ρ subset_rfl σ r hσ0 hσ.2 hr
        rw [← hC] at hP
        have h1 := mul_le_mul_of_nonneg_left hP
          (mul_nonneg (mul_nonneg hb0.le hA0) (Real.rpow_nonneg hσ0.le (α - 1)))
        linarith only [hdi, h1]
      have hanti : AntitoneOn (fun σ => ∫ x, K b 0 σ x * {x : E | t < ‖x‖}.indicator k x ∂ν -
          (σ ^ n)⁻¹ * ∫ x, K b 0 σ x * 1 ∂ν - C * (b * A * (σ ^ α / α))) (Icc t r) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t r)
          (fun σ hσ => (hGd σ hσ).choose_spec.1.continuousAt.continuousWithinAt) ?_ ?_
        · rw [interior_Icc]
          exact fun σ hσ =>
            (hGd σ (Ioo_subset_Icc_self hσ)).choose_spec.1.differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro σ hσ
          rw [(hGd σ (Ioo_subset_Icc_self hσ)).choose_spec.1.deriv]
          exact (hGd σ (Ioo_subset_Icc_self hσ)).choose_spec.2
      have h := hanti ⟨le_rfl, htr⟩ ⟨htr, le_rfl⟩ htr
      have hC0 : 0 ≤ C := hC ▸ mul_nonneg (add_nonneg zero_le_one (mul_nonneg
        (inv_nonneg.mpr (pow_nonneg (ht.le.trans htr) n))
        (integral_nonneg fun x => mul_nonneg (hK01 b 0 r x).1 zero_le_one))) (Real.exp_pos _).le
      have ht0 : 0 ≤ C * (b * A * (t ^ α / α)) := mul_nonneg hC0 (mul_nonneg
        (mul_nonneg hb0.le hA0) (div_nonneg (Real.rpow_nonneg ht.le _) hα0.le))
      rw [← hC]
      beta_reduce at h
      linarith only [h, ht0]
    have P2 : ∀ t r : ℝ, 0 < t → t ≤ r → r < ρ →
        ∫ x, (closedBall (0 : E) r).indicator ({x : E | t < ‖x‖}.indicator k) x ∂ν ≤
          ((r ^ n)⁻¹ * (μ (closedBall 0 r)).toReal - (t ^ n)⁻¹ * (μ (closedBall 0 t)).toReal) +
          (1 + (r ^ n)⁻¹ * (μ (closedBall 0 r)).toReal) * Real.exp (Λ / 4) * (Λ / 4) := by
      intro t r ht htr hrρ
      have hr0 : 0 < r := ht.trans_le htr
      have hL := (LIM 0 _ _ (hwm t) (hwb t ht) r hr0).sub (LIM 0 _ _ (hwm t) (hwb t ht) t ht)
      have hzero : ∫ x, (closedBall (0 : E) t).indicator ({x : E | t < ‖x‖}.indicator k) x ∂ν = 0 := by
        rw [indicator_indicator, show closedBall (0 : E) t ∩ {x : E | t < ‖x‖} = ∅ from
          eq_empty_of_forall_notMem fun x hx => (not_lt.mpr (mem_closedBall_zero_iff.mp hx.1)) hx.2,
          indicator_empty, integral_zero]
      rw [hzero, sub_zero] at hL
      have hur := LIM 0 (fun _ => 1) 1 aestronglyMeasurable_const
        (Eventually.of_forall fun _ => (abs_one).le) r hr0
      have hut := LIM 0 (fun _ => 1) 1 aestronglyMeasurable_const
        (Eventually.of_forall fun _ => (abs_one).le) t ht
      rw [hνball 0 ρ r subset_rfl hrρ.le] at hur
      rw [hνball 0 ρ t subset_rfl (htr.trans hrρ.le)] at hut
      have hexp : Tendsto (fun m : ℕ => Real.exp ((1 + 1 / ((m : ℝ) + 1)) * (Λ / 4))) atTop
          (𝓝 (Real.exp (Λ / 4))) := by
        have h := (hbm.mul_const (Λ / 4)).rexp
        rwa [one_mul] at h
      have hbΛ : Tendsto (fun m : ℕ => (1 + 1 / ((m : ℝ) + 1)) * (Λ / 4)) atTop (𝓝 (Λ / 4)) := by
        have h := hbm.mul_const (Λ / 4)
        rwa [one_mul] at h
      refine le_of_tendsto_of_tendsto hL (((hur.const_mul _).sub (hut.const_mul _)).add
        ((((hur.const_mul _).const_add 1).mul hexp).mul hbΛ)) ?_
      filter_upwards [(hbm.mul_const r).eventually (gt_mem_nhds (by rwa [one_mul] : 1 * r < ρ))]
        with m hm
      refine (P2b _ (hbm1 m) t r ht htr hm).trans ?_
      have hb := hbm1 m
      have hA' : (1 + 1 / ((m : ℝ) + 1)) * A * (r ^ α / α) ≤ (1 + 1 / ((m : ℝ) + 1)) * (Λ / 4) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hAΛ r hr0.le hrρ.le) (zero_le_one.trans hb.le)
      have hu0 : 0 ≤ 1 + (r ^ n)⁻¹ * ∫ x, K (1 + 1 / ((m : ℝ) + 1)) 0 r x * 1 ∂ν :=
        add_nonneg zero_le_one (mul_nonneg (inv_nonneg.mpr (pow_nonneg hr0.le n))
          (integral_nonneg fun x => mul_nonneg (hK01 _ 0 r x).1 zero_le_one))
      have hx0 : 0 ≤ (1 + 1 / ((m : ℝ) + 1)) * A * (r ^ α / α) :=
        mul_nonneg (mul_nonneg (zero_le_one.trans hb.le) hA0)
          (div_nonneg (Real.rpow_nonneg hr0.le _) hα0.le)
      exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA') hu0)
        hA' hx0 (mul_nonneg hu0 (Real.exp_pos _).le))
    have hB : ∀ t r : ℝ, 0 < t → t ≤ r → r < ρ →
        ∫⁻ x in closedBall (0 : E) r ∩ {x : E | t < ‖x‖}, ENNReal.ofReal (k x) ∂ν ≤
          ENNReal.ofReal ((1 + δ) * ω * (ρ / r) ^ n - ((1 + ω) * Real.exp (-(Λ / 4)) - 1) +
            (1 + (1 + δ) * ω * (ρ / r) ^ n) * Real.exp (Λ / 4) * (Λ / 4)) := by
      intro t r ht htr hrρ
      have hr0 : 0 < r := ht.trans_le htr
      have hS : MeasurableSet (closedBall (0 : E) r ∩ {x : E | t < ‖x‖}) :=
        measurableSet_closedBall.inter (hSm t)
      have hint : IntegrableOn k (closedBall (0 : E) r ∩ {x : E | t < ‖x‖}) ν := by
        rw [← integrable_indicator_iff hS, ← indicator_indicator]
        exact Integrable.of_bound ((hwm t).indicator measurableSet_closedBall) (t ^ n)⁻¹
          ((hwb t ht).mono fun x hx => by
            rw [Real.norm_eq_abs]
            by_cases hxr : x ∈ closedBall (0 : E) r
            · rw [indicator_of_mem hxr]; exact hx
            · rw [indicator_of_notMem hxr, abs_zero]
              exact inv_nonneg.mpr (pow_nonneg ht.le n))
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => hk0 x),
        ← integral_indicator hS, ← indicator_indicator]
      refine ENNReal.ofReal_le_ofReal ((P2 t r ht htr hrρ).trans ?_)
      have hμr : (μ (closedBall (0 : E) r)).toReal ≤ (1 + δ) * (ω * ρ ^ n) :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith only [hδ])
          (mul_nonneg hω.le (pow_nonneg hρ.le n)))
          ((measure_mono (closedBall_subset_closedBall hrρ.le)).trans hmass)
      have hur : (r ^ n)⁻¹ * (μ (closedBall (0 : E) r)).toReal ≤ (1 + δ) * ω * (ρ / r) ^ n := by
        calc (r ^ n)⁻¹ * (μ (closedBall (0 : E) r)).toReal ≤ (r ^ n)⁻¹ * ((1 + δ) * (ω * ρ ^ n)) :=
              mul_le_mul_of_nonneg_left hμr (inv_nonneg.mpr (pow_nonneg hr0.le n))
          _ = (1 + δ) * ω * (ρ / r) ^ n := by rw [div_pow]; ring
      have hut : (1 + ω) * Real.exp (-(Λ / 4)) - 1 ≤ (t ^ n)⁻¹ * (μ (closedBall (0 : E) t)).toReal := by
        rw [le_inv_mul_iff₀ (pow_pos ht n), mul_comm]
        exact M2c 0 h0supp ρ t ht (htr.trans_lt hrρ) subset_rfl
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hur
        (Real.exp_pos (Λ / 4)).le) (by linarith only [hΛ0] : (0 : ℝ) ≤ Λ / 4)
      linarith only [hur, hut, h1]
    obtain ⟨tm, htm⟩ : ∃ tm : ℕ → ℝ, tm = fun m : ℕ => ρ / 2 * (1 / ((m : ℝ) + 1)) := ⟨_, rfl⟩
    have htm0 : ∀ m, 0 < tm m := fun m => by
      rw [htm]; exact mul_pos (half_pos hρ) Nat.one_div_pos_of_nat
    have htm2 : ∀ m, tm m ≤ ρ / 2 := fun m => by
      rw [htm]
      exact mul_le_of_le_one_right (half_pos hρ).le
        (div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg m)) (by positivity))
    have htmlim : Tendsto tm atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ρ / 2)
      rwa [mul_zero, ← htm] at h
    have htmanti : Antitone tm := fun m m' h => by
      rw [htm]; exact mul_le_mul_of_nonneg_left (Nat.one_div_le_one_div h) (half_pos hρ).le
    have htmr : ∀ m, tm m ≤ ρ - tm m := fun m => by linarith only [htm2 m]
    have htmρ : ∀ m, ρ - tm m < ρ := fun m => sub_lt_self ρ (htm0 m)
    obtain ⟨Am, hAm⟩ : ∃ Am : ℕ → Set E,
        Am = fun m => closedBall (0 : E) (ρ - tm m) ∩ {x : E | tm m < ‖x‖} := ⟨_, rfl⟩
    have hAmeas : ∀ m, MeasurableSet (Am m) := fun m => by
      rw [hAm]; exact measurableSet_closedBall.inter (hSm _)
    have hAmono : Monotone Am := fun m m' h x hx => by
      rw [hAm] at hx ⊢
      exact ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx.1).trans
        (sub_le_sub_left (htmanti h) ρ)), (htmanti h).trans_lt hx.2⟩
    have hcover : ball (0 : E) ρ ⊆ (⋃ m, Am m) ∪ {0} := by
      intro x hx
      rcases eq_or_ne x 0 with h0 | h0
      · exact Or.inr h0
      · left
        have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr h0
        have hxρ : ‖x‖ < ρ := mem_ball_zero_iff.mp hx
        obtain ⟨m, hm⟩ := (htmlim.eventually (gt_mem_nhds (lt_min hx0 (sub_pos.mpr hxρ)))).exists
        refine mem_iUnion.mpr ⟨m, ?_⟩
        rw [hAm]
        exact ⟨mem_closedBall_zero_iff.mpr (by linarith only [hm.trans_le (min_le_right _ _)]),
          hm.trans_le (min_le_left _ _)⟩
    have hBlim : Tendsto (fun m => (1 + δ) * ω * (ρ / (ρ - tm m)) ^ n -
        ((1 + ω) * Real.exp (-(Λ / 4)) - 1) +
        (1 + (1 + δ) * ω * (ρ / (ρ - tm m)) ^ n) * Real.exp (Λ / 4) * (Λ / 4)) atTop
        (𝓝 ((1 + δ) * ω * 1 - ((1 + ω) * Real.exp (-(Λ / 4)) - 1) +
          (1 + (1 + δ) * ω * 1) * Real.exp (Λ / 4) * (Λ / 4))) := by
      have h1 : Tendsto (fun m => (ρ / (ρ - tm m)) ^ n) atTop (𝓝 1) := by
        have h : Tendsto (fun m => (ρ / (ρ - tm m)) ^ n) atTop (𝓝 ((ρ / (ρ - 0)) ^ n)) :=
          (tendsto_const_nhds.div (tendsto_const_nhds.sub htmlim)
            (by rw [sub_zero]; exact hρ.ne')).pow n
        rwa [sub_zero, div_self hρ.ne', one_pow] at h
      exact ((h1.const_mul _).sub_const _).add ((((h1.const_mul _).const_add 1).mul_const _).mul_const _)
    have hBT : (1 + δ) * ω * 1 - ((1 + ω) * Real.exp (-(Λ / 4)) - 1) +
        (1 + (1 + δ) * ω * 1) * Real.exp (Λ / 4) * (Λ / 4) ≤
        Real.exp Λ * (Real.exp Λ * (1 + δ) * ω + Λ - ω) := by
      have e1 : 1 - Λ / 4 ≤ Real.exp (-(Λ / 4)) := by
        linarith only [Real.add_one_le_exp (-(Λ / 4))]
      have e2 : 1 + Λ ≤ Real.exp Λ := by linarith only [Real.add_one_le_exp Λ]
      have e3 : 1 ≤ Real.exp (Λ / 4) := Real.one_le_exp (by linarith only [hΛ0])
      have h2 : Real.exp Λ * Λ ≤ Real.exp Λ * (Real.exp Λ - 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [e2]) hE0.le
      have h3 : Real.exp (Λ / 4) * Λ ≤ Real.exp Λ * Λ := mul_le_mul_of_nonneg_right hE4 hΛ0.le
      have hEΛ0 := mul_pos hE0 hΛ0
      have h9 : Λ ≤ Real.exp Λ * Λ := le_mul_of_one_le_left hΛ0.le (by linarith only [e2, hΛ0])
      have h4 : 0 ≤ Real.exp Λ * Real.exp Λ - 1 - Real.exp (Λ / 4) * (Λ / 4) := by
        linarith only [h2, h3, e2, hΛ0, hEΛ0]
      have h5 := mul_le_mul_of_nonneg_left (mul_nonneg hδ.le hω.le) h4
      have h6 : 0 ≤ ω * (Real.exp Λ * Real.exp Λ - Real.exp Λ - Real.exp (Λ / 4) * (Λ / 4) - Λ / 4) :=
        mul_nonneg hω.le (by linarith only [h2, h3, h9, hEΛ0])
      have h7 := mul_le_mul_of_nonneg_left e1 hω.le
      have h8 : 0 ≤ Λ * (Real.exp Λ - Real.exp (Λ / 4) / 4 - 1 / 4) :=
        mul_nonneg hΛ0.le (by linarith only [hE4, e2, hΛ0])
      linarith only [h5, h6, h7, h8, e1]
    have hzero0 : (ν.withDensity fun x => ENNReal.ofReal (k x)) {0} = 0 := by
      rw [withDensity_apply _ (measurableSet_singleton 0), lintegral_singleton]
      have hk00 : k 0 = 0 := by rw [hk, map_zero, sub_zero, norm_zero, zero_pow two_ne_zero, zero_div]
      rw [hk00, ENNReal.ofReal_zero, zero_mul]
    have hball : ∫⁻ x in ball (0 : E) ρ, ENNReal.ofReal (‖x - P x x‖ ^ 2 / ‖x‖ ^ (n + 2)) ∂μ =
        (ν.withDensity fun x => ENNReal.ofReal (k x)) (ball 0 ρ) := by
      rw [withDensity_apply _ measurableSet_ball, hν, Measure.restrict_restrict measurableSet_ball,
        inter_eq_left.mpr ball_subset_closedBall]
      exact lintegral_congr fun x => by rw [hk]
    refine ⟨M1, M2, ?_⟩
    rw [hball]
    calc (ν.withDensity fun x => ENNReal.ofReal (k x)) (ball 0 ρ)
        ≤ (ν.withDensity fun x => ENNReal.ofReal (k x)) ((⋃ m, Am m) ∪ {0}) := measure_mono hcover
      _ ≤ (ν.withDensity fun x => ENNReal.ofReal (k x)) (⋃ m, Am m) +
          (ν.withDensity fun x => ENNReal.ofReal (k x)) {0} := measure_union_le _ _
      _ = ⨆ m, (ν.withDensity fun x => ENNReal.ofReal (k x)) (Am m) := by
          rw [hzero0, add_zero, hAmono.measure_iUnion]
      _ ≤ ENNReal.ofReal ((1 + δ) * ω * 1 - ((1 + ω) * Real.exp (-(Λ / 4)) - 1) +
          (1 + (1 + δ) * ω * 1) * Real.exp (Λ / 4) * (Λ / 4)) := by
          refine iSup_le fun m => ge_of_tendsto (ENNReal.tendsto_ofReal hBlim)
            (eventually_atTop.mpr ⟨m, fun m' hm' => (measure_mono (hAmono hm')).trans ?_⟩)
          rw [withDensity_apply _ (hAmeas m'), hAm]
          exact hB (tm m') (ρ - tm m') (htm0 m') (htmr m') (htmρ m')
      _ ≤ ENNReal.ofReal (Real.exp Λ * (Real.exp Λ * (1 + δ) * ω + Λ - ω)) :=
          ENNReal.ofReal_le_ofReal hBT

theorem monotonicity_bounds_of_allardBounds {n ℓ : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : (n : ℝ) < p) {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (_hU : IsOpen U)
    (V : Varifold n U)
    (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
    (δ ρ : ℝ) (hδ : 0 < δ) (hδκ : δ ≤ (p - n) / (4 * p))
    (hA : V.allardHypotheses H p δ ρ) :
    (∀ (y : EuclideanSpace ℝ (Fin (n + ℓ))) (R s r : ℝ), 0 < s → s ≤ r → r < R →
        closedBall y R ⊆ closedBall 0 ρ →
        (V.weight (closedBall y s)).toReal / s ^ n ≤
          Real.exp (2 * (4 * p * δ / (p - n))) *
            ((V.weight (closedBall y r)).toReal / r ^ n) +
          2 * Real.exp (4 * p * δ / (p - n)) * (4 * p * δ / (p - n))) ∧
      (∀ y ∈ V.supportInDomain, ∀ R s : ℝ, 0 < s → s < R →
        closedBall y R ⊆ closedBall 0 ρ →
        Real.exp (-(4 * p * δ / (p - n))) *
          (euclideanUnitBallVolume n - 4 * p * δ / (p - n)) * s ^ n ≤
            (V.weight (closedBall y s)).toReal) ∧
      ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ρ ×ˢ
          (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
        ENNReal.ofReal (‖z.1 - z.2.starProjection z.1‖ ^ 2 / ‖z.1‖ ^ (n + 2))
        ∂V.toMeasure ≤
        ENNReal.ofReal (Real.exp (4 * p * δ / (p - n)) *
          (Real.exp (4 * p * δ / (p - n)) * (1 + δ) * euclideanUnitBallVolume n +
            4 * p * δ / (p - n) - euclideanUnitBallVolume n)) := by
  classical
  obtain ⟨hρ, hH, ⟨M, θ, hV, hθ1⟩, h0supp, hballU, hmass, hLp⟩ := hA
  obtain ⟨P, hPm, hPt, hVM⟩ := hV.exists_aemeasurable_toMeasure_eq_map
  let Q : EuclideanSpace ℝ (Fin (n + ℓ)) →
      (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) := fun x =>
    if h : ∃ T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))),
        Rectifiable.HasWeightedApproximateTangentSpaceAt n M θ x T
      then (Classical.choose h).starProjection else 0
  have hQm : AEStronglyMeasurable Q V.weight :=
    measurable_tangentProjection_of_isVarifoldOf hV
  have hθpos : ∀ᵐ x ∂V.weight, 0 < θ x := by
    have hmem : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M), x ∈ M :=
      ae_restrict_mem₀ hV.2.1.2.1
    filter_upwards [hV.ae_of_ae_restrict
      (hmem.mono fun x hx => hV.2.1.2.2.1 x hx)] with x hx
    exact hx
  have hQae : Q =ᵐ[V.weight] fun x => (P x).toSubmodule.starProjection := by
    filter_upwards [hV.ae_of_ae_restrict hPt, hθpos] with x hxP hxθ
    dsimp only [Q]
    split_ifs with h
    · exact congrArg (fun U : Submodule ℝ (Amb n ℓ) => U.starProjection)
        (Rectifiable.HasWeightedApproximateTangentSpaceAt.unique hxθ.ne'
          (Classical.choose_spec h) hxP)
    · exact absurd ⟨(P x).toSubmodule, hxP⟩ h
  have hQtan : ∀ᵐ x ∂V.weight,
      ∃ T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))),
        Module.finrank ℝ T = n ∧ Q x = T.starProjection := by
    filter_upwards [hQae] with x hx
    refine ⟨(P x).toSubmodule, (P x).finrank_eq, ?_⟩
    rw [hx]
  have hdens := density_of_isVarifoldOf hV (by omega : 0 < n)
  have hHm : AEStronglyMeasurable H (V.weight.restrict (closedBall 0 ρ)) :=
    (hH.1.integrableOn_compact_subset hballU (isCompact_closedBall 0 ρ)).aestronglyMeasurable
  have hFV := (hasMeanCurvature_of_integral_divergence hV hH).2
  have hθ1' : ∀ᵐ x ∂V.weight, 1 ≤ θ x := hV.ae_of_ae_restrict hθ1
  have hunit : ∃ v : EuclideanSpace ℝ (Fin (n + ℓ)), ‖v‖ = 1 :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by rw [PiLp.norm_single, norm_one]⟩
  have hLp' : (ENNReal.ofReal (ρ ^ (p - n)) *
      ∫⁻ x in closedBall 0 ρ, ‖H x‖ₑ ^ p ∂V.weight) ^ (1 / p) ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hρ.le (sub_nonneg.mpr hp.le)]
    simpa [Varifold.scaledLpNorm] using hLp
  have hFV' : ∀ X : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)),
      ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ closedBall 0 ρ →
        ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))
            ((fderiv ℝ X x).toLinearMap.comp (Q x).toLinearMap) ∂V.weight =
          -∫ x, inner ℝ (X x) (H x) ∂V.weight := by
    intro X hX hXc hXs
    simpa [Q] using hFV X hX hXc (hXs.trans hballU)
  obtain ⟨k1, k2, k3⟩ := key n hn p hp δ ρ hδ hδκ hρ V.weight Q H θ
    (euclideanUnitBallVolume n) (euclideanUnitBallVolume_pos n) hmass hFV'
    hQtan hQm hHm hLp' hdens hθ1' h0supp.2 hunit
  refine ⟨k1, fun y hy => k2 y hy.2, ?_⟩
  have hPQ : (fun x : EuclideanSpace ℝ (Fin (n + ℓ)) =>
      ENNReal.ofReal (‖x - (P x).starProjection x‖ ^ 2 / ‖x‖ ^ (n + 2)))
      =ᵐ[V.weight] (fun x => ENNReal.ofReal (‖x - (Q x) x‖ ^ 2 / ‖x‖ ^ (n + 2))) := by
    filter_upwards [hQae.symm] with x hx
    simp [Grassmannian.starProjection, hx]
  calc
    ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ρ ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
        ENNReal.ofReal (‖z.1 - z.2.starProjection z.1‖ ^ 2 / ‖z.1‖ ^ (n + 2))
        ∂V.toMeasure
        = ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ρ,
            ENNReal.ofReal (‖x - (P x).starProjection x‖ ^ 2 / ‖x‖ ^ (n + 2))
            ∂V.weight :=
          setLIntegral_toMeasure_eq_of_eq_map hPm hVM
            (fun z : EuclideanSpace ℝ (Fin (n + ℓ)) ×
                Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))) =>
              ENNReal.ofReal (‖z.1 - z.2.starProjection z.1‖ ^ 2 / ‖z.1‖ ^ (n + 2)))
            (ball (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ρ)
    _ = ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ρ,
            ENNReal.ofReal (‖x - (Q x) x‖ ^ 2 / ‖x‖ ^ (n + 2)) ∂V.weight :=
          lintegral_congr_ae (ae_restrict_of_ae hPQ)
    _ ≤ _ := k3


theorem conical_height_bound_of_allardBounds
    (hConical :
  ∀ n ℓ : ℕ, 1 ≤ n → ∀ Λ : ℝ, 0 < Λ → ∃ C : ℝ,
  ∀ (lam θ δ : ℝ), 0 < lam → lam < 1 / 4 → 0 < θ → θ < 1 / 4 → 0 < δ → δ < 1 / 4 →
  ∀ ξ : EuclideanSpace ℝ (Fin (n + ℓ)), ‖ξ‖ = 1 - θ →
  ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), IsOpen U → closedBall 0 1 ⊆ U →
  ∀ (V : Varifold n U) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))),
    (∀ r ∈ Icc lam 1,
      |(V.weight (closedBall 0 1)).toReal / euclideanUnitBallVolume n -
          (V.weight (closedBall 0 lam)).toReal / (euclideanUnitBallVolume n * lam ^ n)| +
        r ^ (1 - (n : ℝ)) * ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) r, ‖H x‖ ∂V.weight ≤ δ) →
    V.weight (closedBall 0 1) ≤ ENNReal.ofReal Λ →
  ∀ ρ ∈ Ioc 0 θ, ∀ τ ∈ Icc (2 * lam) 1,
    V.weight (closedBall ξ ((1 - δ ^ (1 / 4 : ℝ)) * ρ)) ≤
        ENNReal.ofReal (τ ^ n)⁻¹ * V.weight (closedBall (τ • ξ) (τ * ρ)) +
          ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ) * |Real.log lam|) ∧
      ENNReal.ofReal (τ ^ n)⁻¹ * V.weight (closedBall (τ • ξ) (τ * ρ)) ≤
        V.weight (closedBall ξ ((1 + δ ^ (1 / 4 : ℝ)) * ρ)) +
          ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ) * |Real.log lam|)) :
    ∀ (n ℓ : ℕ), 1 ≤ n → ∀ p : ℝ, (n : ℝ) < p → ∀ γ κ c₀ : ℝ, 0 < γ → γ < 1 →
      0 < κ → κ ≤ (1 - γ) / 8 → 0 < c₀ → c₀ ≤ 1 / 4 → ∃ δC : ℝ, 0 < δC ∧
      ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), IsOpen U →
      ∀ (V : Varifold n U) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
        (δ ρ : ℝ), 0 < δ → δ ≤ δC → V.allardHypotheses H p δ ρ →
      ∀ T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))),
        (∀ x ∈ V.supportInDomain ∩ closedBall 0 (c₀ * ρ), infDist x (T : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ κ / 2 * ‖x‖) →
      ∀ y ∈ V.supportInDomain ∩ closedBall 0 ((1 + γ) / 2 * ρ),
        infDist y (T : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ κ * ‖y‖ := by
  have young : ∀ q a x : ℝ, 1 ≤ q → 0 < a → 0 ≤ x → x ≤ a ^ (1 - q) * x ^ q + a := by
    intro q a x hq ha hx
    rcases le_or_gt x a with hxa | hxa
    · have : 0 ≤ a ^ (1 - q) * x ^ q := by positivity
      linarith
    · have hx0 : 0 < x := ha.trans hxa
      have h1 : a ^ (q - 1) ≤ x ^ (q - 1) := Real.rpow_le_rpow ha.le hxa.le (by linarith)
      have h2 : x ^ q = x ^ (q - 1) * x := by
        rw [← Real.rpow_add_one hx0.ne', sub_add_cancel]
      have h3 : a ^ (1 - q) * a ^ (q - 1) = 1 := by
        rw [← Real.rpow_add ha, show (1 - q) + (q - 1) = (0 : ℝ) by ring, Real.rpow_zero]
      have h4 : 0 ≤ a ^ (1 - q) := by positivity
      calc x = a ^ (1 - q) * a ^ (q - 1) * x := by rw [h3, one_mul]
        _ ≤ a ^ (1 - q) * x ^ (q - 1) * x := by gcongr
        _ = a ^ (1 - q) * x ^ q := by rw [h2]; ring
        _ ≤ a ^ (1 - q) * x ^ q + a := by linarith
  have hexp : ∀ L : ℝ, 0 ≤ L → L ≤ 1 / 4 →
      Real.exp L ≤ 3 ∧ Real.exp (2 * L) ≤ 1 + 6 * L ∧ 1 - L ≤ Real.exp (-L) := by
    intro L hL0 hL1
    have aux : ∀ x : ℝ, Real.exp x * (1 - x) ≤ 1 := by
      intro x
      have h1 := Real.add_one_le_exp (-x)
      have h2 : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      linarith
    have h1 := aux L
    have h2 := mul_le_mul_of_nonneg_left (show (3 : ℝ) / 4 ≤ 1 - L by linarith) (Real.exp_pos L).le
    have e1 : Real.exp L ≤ 3 := by linarith
    have h3 := aux (2 * L)
    have h4 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - 2 * L by linarith)
      (Real.exp_pos (2 * L)).le
    have h5 : Real.exp (2 * L) ≤ 3 := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hL0
    exact ⟨e1, by linarith, by linarith [Real.add_one_le_exp (-L)]⟩
  intro n ℓ hn p hp γ κ c₀ hγ0 hγ1 hκ0 hκ hc0 hc1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : 1 ≤ p := hn1.trans hp.le
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hpn : 0 < p - n := sub_pos.2 hp
  set ω : ℝ := euclideanUnitBallVolume n with hω_def
  have hω : 0 < ω := by
    rw [hω_def]
    exact euclideanUnitBallVolume_pos n
  set b : ℝ := 4 * p / (p - n) with hb_def
  have hb : 0 < b := div_pos (mul_pos four_pos hp0) hpn
  set C1 : ℝ := 2 + 2 * ω + 13 * b + 7 * b / ω with hC1_def
  have hC1 : 0 < C1 := by positivity
  have hC1ω : C1 * ω = 2 * ω + 2 * ω ^ 2 + 13 * b * ω + 7 * b := by
    rw [hC1_def, add_mul, div_mul_cancel₀ _ hω.ne']; ring
  have hC1big : 1 + 2 * ω ≤ C1 := by
    have : 0 ≤ 13 * b + 7 * b / ω := by positivity
    rw [hC1_def]; linarith only [this]
  obtain ⟨C9, hC9⟩ := hConical n ℓ hn (2 * ω) (by positivity)
  set C9' : ℝ := max C9 0
  have hC9' : 0 ≤ C9' := le_max_right _ _
  set target : ℝ := ω * (κ / 16) ^ n / 2 with htarget_def
  have htarget : 0 < target := by positivity
  obtain ⟨δ5, hδ5, hδ5'⟩ : ∃ δ5 : ℝ, 0 < δ5 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ5 →
      C9' * (3 * C1 * δ) ^ (1 / 4 : ℝ) * |Real.log δ| < target := by
    have hlim : Tendsto (fun x : ℝ => C9' * (3 * C1) ^ (1 / 4 : ℝ) * |Real.log x * x ^ (1 / 4 : ℝ)|)
        (𝓝[>] 0) (𝓝 0) := by
      have h := ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 4) (by norm_num)).abs).const_mul
        (C9' * (3 * C1) ^ (1 / 4 : ℝ))
      simpa using h
    obtain ⟨u, hu, hsub⟩ :=
      mem_nhdsGT_iff_exists_Ioc_subset.1 ((tendsto_order.1 hlim).2 target htarget)
    refine ⟨u, hu, fun δ hδ hδu => ?_⟩
    have h : C9' * (3 * C1) ^ (1 / 4 : ℝ) * |Real.log δ * δ ^ (1 / 4 : ℝ)| < target :=
      hsub ⟨hδ, hδu⟩
    calc C9' * (3 * C1 * δ) ^ (1 / 4 : ℝ) * |Real.log δ|
        = C9' * (3 * C1) ^ (1 / 4 : ℝ) * |Real.log δ * δ ^ (1 / 4 : ℝ)| := by
          rw [Real.mul_rpow (by positivity) hδ.le, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg hδ.le _)]
          ring
      _ < target := h
  refine ⟨min (1 / (4 * b)) (min (ω / (3 * b)) (min (1 / (48 * C1)) (min (1 / 8)
    (min (c₀ / 4) δ5)))), by positivity, ?_⟩
  intro U hU V H δ ρ hδ hδC hA T hT y hy
  simp only [le_min_iff] at hδC
  obtain ⟨hδb, hδω, hδC1, hδ8, hδc₀, hδδ5⟩ := hδC
  have hA' := hA
  obtain ⟨hρ, hGMC, -, -, hBU, -, -⟩ := hA'
  have hδ1 : δ ≤ 1 := hδ8.trans (by norm_num)
  have hC1δ : 3 * C1 * δ ≤ 1 / 16 := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hC1)] at hδC1; linarith only [hδC1]
  have hC1δ1 : C1 * δ ≤ 1 := by linarith only [hC1δ]
  obtain ⟨hm1, hup2, h1b, h1d⟩ :
      (∀ t, 0 < t → t < ρ → |(V.weight (closedBall 0 t)).toReal / (ω * t ^ n) - 1| ≤ C1 * δ) ∧
      (∀ t, 0 < t → t < ρ → V.weight (closedBall 0 t) ≤ ENNReal.ofReal (2 * ω * t ^ n)) ∧
      (∀ t, 0 < t → t < ρ → ∫⁻ x in closedBall (0 : Amb n ℓ) t, ‖H x‖ₑ ∂V.weight ≤
        ENNReal.ofReal ((1 + 2 * ω) * δ * t ^ (n - 1))) ∧
      (∀ z ∈ V.supportInDomain, ∀ s : ℝ, 0 < s → ‖z‖ + 2 * s ≤ ρ →
        ENNReal.ofReal (ω * s ^ n / 2) ≤ V.weight (closedBall z s)) := by
    have hbδ : b * δ ≤ 1 / 4 := by
      rw [le_div_iff₀ (mul_pos four_pos hb)] at hδb; linarith only [hδb]
    have hbδω : b * δ ≤ ω / 3 := by
      rw [le_div_iff₀ (mul_pos three_pos hb)] at hδω; linarith only [hδω]
    have hbpn : b * (p - n) = 4 * p := by rw [hb_def, div_mul_cancel₀ _ hpn.ne']
    have hδm : δ ≤ (p - n) / (4 * p) := by
      rw [le_div_iff₀ (mul_pos four_pos hp0), ← hbpn]
      calc δ * (b * (p - n)) = (b * δ) * (p - n) := by ring
        _ ≤ (1 / 4) * (p - n) := mul_le_mul_of_nonneg_right hbδ hpn.le
        _ ≤ p - n := by linarith only [hpn]
    obtain ⟨hM1, hM2, -⟩ :=
      monotonicity_bounds_of_allardBounds (n := n) (ℓ := ℓ) hn (p := p) hp
        (U := U) hU V H δ ρ hδ hδm hA
    obtain ⟨-, -, -, h0V, -, hmass, hLp⟩ := hA
    set Λ : ℝ := 4 * p * δ / (p - n) with hΛ_def
    have hΛb : Λ = b * δ := by rw [hΛ_def, hb_def]; ring
    have hΛ0 : 0 ≤ Λ := hΛb ▸ (mul_pos hb hδ).le
    have hΛ1 : Λ ≤ 1 / 4 := hΛb ▸ hbδ
    have hΛω : Λ ≤ ω / 3 := hΛb ▸ hbδω
    obtain ⟨hexpΛ, hexp2Λ, hexpneg⟩ := hexp Λ hΛ0 hΛ1
    have hμρ : V.weight (closedBall 0 ρ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass
    have hωΛ : 0 ≤ ω - Λ := by linarith only [hΛω, hω]
    have hlowc : (1 - C1 * δ) * ω ≤ Real.exp (-Λ) * (ω - Λ) := by
      have hid : (1 - Λ) * (ω - Λ) - (1 - C1 * δ) * ω =
          2 * δ * ω + 2 * δ * ω ^ 2 + 12 * (b * δ) * ω + 6 * (b * δ) + Λ ^ 2 := by
        linear_combination δ * hC1ω - (1 + ω) * hΛb
      have hnn : 0 ≤ 2 * δ * ω + 2 * δ * ω ^ 2 + 12 * (b * δ) * ω + 6 * (b * δ) + Λ ^ 2 := by
        positivity
      calc (1 - C1 * δ) * ω ≤ (1 - Λ) * (ω - Λ) := by linarith only [hid, hnn]
        _ ≤ Real.exp (-Λ) * (ω - Λ) := mul_le_mul_of_nonneg_right hexpneg hωΛ
    have hlow : ∀ t, 0 < t → t < ρ →
        (1 - C1 * δ) * (ω * t ^ n) ≤ (V.weight (closedBall 0 t)).toReal := by
      intro t ht htρ
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hlowc (pow_pos ht n).le).trans
        (hM2 0 h0V ρ t ht htρ subset_rfl)
    have hupc : Real.exp (2 * Λ) * ((1 + δ) * ω) + 2 * Real.exp Λ * Λ ≤ (1 + C1 * δ) * ω := by
      have h1 : Real.exp (2 * Λ) * ((1 + δ) * ω) ≤ (1 + 6 * Λ) * ((1 + δ) * ω) :=
        mul_le_mul_of_nonneg_right hexp2Λ (mul_pos (add_pos one_pos hδ) hω).le
      have h2 : Real.exp Λ * Λ ≤ 3 * Λ := mul_le_mul_of_nonneg_right hexpΛ hΛ0
      have h3 : Λ * ω * δ ≤ Λ * ω * 1 := mul_le_mul_of_nonneg_left hδ1 (mul_nonneg hΛ0 hω.le)
      have hC1δω : C1 * δ * ω = 2 * δ * ω + 2 * δ * ω ^ 2 + 13 * Λ * ω + 7 * Λ := by
        linear_combination δ * hC1ω - (13 * ω + 7) * hΛb
      have h4 : 0 ≤ δ * ω := (mul_pos hδ hω).le
      have h5 : 0 ≤ δ * ω ^ 2 := (mul_pos hδ (pow_pos hω 2)).le
      have h6 : 0 ≤ Λ * ω := mul_nonneg hΛ0 hω.le
      linarith only [h1, h2, h3, hC1δω, h4, h5, h6, hΛ0]
    have hup : ∀ t, 0 < t → t < ρ →
        (V.weight (closedBall 0 t)).toReal ≤ (1 + C1 * δ) * (ω * t ^ n) := by
      intro t ht htρ
      have hlim : (V.weight (closedBall 0 t)).toReal / t ^ n ≤
          Real.exp (2 * Λ) * ((1 + δ) * ω) + 2 * Real.exp Λ * Λ := by
        have hcont : ContinuousAt (fun r : ℝ =>
            Real.exp (2 * Λ) * ((1 + δ) * (ω * ρ ^ n) / r ^ n) + 2 * Real.exp Λ * Λ) ρ := by
          apply ContinuousAt.add _ continuousAt_const
          apply ContinuousAt.mul continuousAt_const
          exact continuousAt_const.div (continuousAt_id.pow n) (pow_ne_zero n hρ.ne')
        have hval : Real.exp (2 * Λ) * ((1 + δ) * (ω * ρ ^ n) / ρ ^ n) + 2 * Real.exp Λ * Λ =
            Real.exp (2 * Λ) * ((1 + δ) * ω) + 2 * Real.exp Λ * Λ := by
          rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero n hρ.ne'), mul_one]
        rw [← hval]
        refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ρ))) ?_
        filter_upwards [Ioo_mem_nhdsLT htρ] with r hr
        have hr0 : 0 < r := ht.trans hr.1
        have h2 : (V.weight (closedBall 0 r)).toReal ≤ (1 + δ) * (ω * ρ ^ n) :=
          ENNReal.toReal_le_of_le_ofReal
            (mul_pos (add_pos one_pos hδ) (mul_pos hω (pow_pos hρ n))).le
            ((measure_mono (closedBall_subset_closedBall hr.2.le)).trans hmass)
        exact (hM1 0 ρ t r ht hr.1.le hr.2 subset_rfl).trans (add_le_add
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (pow_pos hr0 n).le)
            (Real.exp_pos _).le) le_rfl)
      exact ((div_le_iff₀ (pow_pos ht n)).1 (hlim.trans hupc)).trans_eq (mul_assoc _ _ _)
    have hm1 : ∀ t, 0 < t → t < ρ →
        |(V.weight (closedBall 0 t)).toReal / (ω * t ^ n) - 1| ≤ C1 * δ := by
      intro t ht htρ
      have hpos : 0 < ω * t ^ n := mul_pos hω (pow_pos ht n)
      have h1 := (le_div_iff₀ hpos).2 (hlow t ht htρ)
      have h2 := (div_le_iff₀ hpos).2 (hup t ht htρ)
      rw [abs_le]
      constructor <;> linarith only [h1, h2]
    have hup2 : ∀ t, 0 < t → t < ρ →
        V.weight (closedBall 0 t) ≤ ENNReal.ofReal (2 * ω * t ^ n) := by
      intro t ht htρ
      have hfinB : V.weight (closedBall 0 t) ≠ ⊤ :=
        ne_top_of_le_ne_top hμρ (measure_mono (closedBall_subset_closedBall htρ.le))
      rw [ENNReal.le_ofReal_iff_toReal_le hfinB (mul_pos (mul_pos two_pos hω) (pow_pos ht n)).le]
      have h := mul_le_mul_of_nonneg_right (show 1 + C1 * δ ≤ 2 by linarith only [hC1δ1])
        (mul_pos hω (pow_pos ht n)).le
      linarith only [h, hup t ht htρ]
    have hJ : ENNReal.ofReal (ρ ^ (p - n)) *
        ∫⁻ x in closedBall (0 : Amb n ℓ) ρ, ‖H x‖ₑ ^ p ∂V.weight ≤ ENNReal.ofReal (δ ^ p) := by
      have hLp'' : (ENNReal.ofReal (ρ ^ (p - n)) *
          ∫⁻ x in closedBall (0 : Amb n ℓ) ρ, ‖H x‖ₑ ^ p ∂V.weight) ^ (1 / p) ≤
            ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hρ.le (sub_nonneg.mpr hp.le)]
        simpa [Varifold.scaledLpNorm] using hLp
      have h := ENNReal.rpow_le_rpow hLp'' hp0.le
      rwa [one_div, ENNReal.rpow_inv_rpow hp0.ne', ENNReal.ofReal_rpow_of_nonneg hδ.le hp0.le] at h
    set J := ∫⁻ x in closedBall (0 : Amb n ℓ) ρ, ‖H x‖ₑ ^ p ∂V.weight
    have hρpn : 0 < ρ ^ (p - n) := Real.rpow_pos_of_pos hρ _
    have hJfin : J ≠ ⊤ := by
      intro hJtop
      rw [hJtop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hρpn).ne'] at hJ
      exact ENNReal.ofReal_ne_top (top_le_iff.1 hJ)
    have hJreal : ρ ^ (p - n) * J.toReal ≤ δ ^ p := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρpn.le,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hδ.le _)] at h
    have hj0 : 0 ≤ J.toReal := ENNReal.toReal_nonneg
    have hδp : δ ^ (1 - p) * δ ^ p = δ := by
      rw [← Real.rpow_add hδ, sub_add_cancel, Real.rpow_one]
    have h1b : ∀ t, 0 < t → t < ρ → ∫⁻ x in closedBall (0 : Amb n ℓ) t, ‖H x‖ₑ ∂V.weight ≤
        ENNReal.ofReal ((1 + 2 * ω) * δ * t ^ (n - 1)) := by
      intro t ht htρ
      set a : ℝ := δ / t with ha_def
      have ha : 0 < a := div_pos hδ ht
      have hfinB : V.weight (closedBall 0 t) ≠ ⊤ :=
        ne_top_of_le_ne_top hμρ (measure_mono (closedBall_subset_closedBall htρ.le))
      have hm : (V.weight (closedBall 0 t)).toReal ≤ 2 * ω * t ^ n :=
        ENNReal.toReal_le_of_le_ofReal (mul_pos (mul_pos two_pos hω) (pow_pos ht n)).le
          (hup2 t ht htρ)
      have hA : a ^ (1 - p) = δ ^ (1 - p) * t ^ (p - n) * t ^ (n - 1) := by
        rw [ha_def, Real.div_rpow hδ.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le, mul_assoc,
          ← Real.rpow_natCast, ← Real.rpow_add ht]
        congr 2
        rw [Nat.cast_sub hn, Nat.cast_one]
        ring
      have htρp : t ^ (p - n) ≤ ρ ^ (p - n) := Real.rpow_le_rpow ht.le htρ.le hpn.le
      have htn : t ^ n = t ^ (n - 1) * t :=
        (pow_sub_one_mul (Nat.one_le_iff_ne_zero.mp hn) t).symm
      have ha1p : 0 ≤ a ^ (1 - p) := Real.rpow_nonneg ha.le _
      have hreal : a ^ (1 - p) * J.toReal + a * (V.weight (closedBall 0 t)).toReal ≤
          (1 + 2 * ω) * δ * t ^ (n - 1) := by
        have h1 : a ^ (1 - p) * J.toReal ≤ δ * t ^ (n - 1) := by
          have hk : t ^ (p - n) * J.toReal ≤ δ ^ p :=
            (mul_le_mul_of_nonneg_right htρp hj0).trans hJreal
          calc a ^ (1 - p) * J.toReal = δ ^ (1 - p) * t ^ (n - 1) * (t ^ (p - n) * J.toReal) := by
                rw [hA]; ring
            _ ≤ δ ^ (1 - p) * t ^ (n - 1) * δ ^ p := mul_le_mul_of_nonneg_left hk
                (mul_nonneg (Real.rpow_nonneg hδ.le _) (pow_nonneg ht.le _))
            _ = δ * t ^ (n - 1) := by rw [mul_right_comm, hδp]
        have h2 : a * (V.weight (closedBall 0 t)).toReal ≤ 2 * ω * δ * t ^ (n - 1) := by
          calc a * (V.weight (closedBall 0 t)).toReal ≤ a * (2 * ω * t ^ n) :=
                mul_le_mul_of_nonneg_left hm ha.le
            _ = 2 * ω * δ * t ^ (n - 1) := by
                rw [ha_def, htn, div_mul_eq_mul_div, div_eq_iff ht.ne']; ring
        linarith only [h1, h2]
      calc ∫⁻ x in closedBall (0 : Amb n ℓ) t, ‖H x‖ₑ ∂V.weight
          ≤ ∫⁻ x in closedBall (0 : Amb n ℓ) t,
              (ENNReal.ofReal (a ^ (1 - p)) * ‖H x‖ₑ ^ p + ENNReal.ofReal a) ∂V.weight := by
            apply lintegral_mono
            intro x
            dsimp only
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
              ← ENNReal.ofReal_mul ha1p, ← ENNReal.ofReal_add
                (mul_nonneg ha1p (Real.rpow_nonneg (norm_nonneg _) _)) ha.le]
            exact ENNReal.ofReal_le_ofReal (young p a ‖H x‖ hp1 ha (norm_nonneg _))
        _ = ENNReal.ofReal (a ^ (1 - p)) *
              ∫⁻ x in closedBall (0 : Amb n ℓ) t, ‖H x‖ₑ ^ p ∂V.weight +
              ENNReal.ofReal a * V.weight (closedBall 0 t) := by
            rw [lintegral_add_right _ measurable_const,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
        _ ≤ ENNReal.ofReal (a ^ (1 - p)) * J + ENNReal.ofReal a * V.weight (closedBall 0 t) :=
            add_le_add (mul_le_mul_of_nonneg_left
              (lintegral_mono_set (closedBall_subset_closedBall htρ.le)) zero_le) le_rfl
        _ = ENNReal.ofReal (a ^ (1 - p) * J.toReal + a * (V.weight (closedBall 0 t)).toReal) := by
            rw [ENNReal.ofReal_add (mul_nonneg ha1p hj0) (mul_nonneg ha.le ENNReal.toReal_nonneg),
              ENNReal.ofReal_mul ha1p, ENNReal.ofReal_mul ha.le, ENNReal.ofReal_toReal hJfin,
              ENNReal.ofReal_toReal hfinB]
        _ ≤ ENNReal.ofReal ((1 + 2 * ω) * δ * t ^ (n - 1)) := ENNReal.ofReal_le_ofReal hreal
    have h1dc : ω / 2 ≤ Real.exp (-Λ) * (ω - Λ) := by
      have hωΛ' : 2 * ω / 3 ≤ ω - Λ := by linarith only [hΛω]
      have he : 3 / 4 ≤ Real.exp (-Λ) := by linarith only [hexpneg, hΛ1]
      calc ω / 2 = (3 / 4) * (2 * ω / 3) := by ring
        _ ≤ Real.exp (-Λ) * (ω - Λ) :=
          mul_le_mul he hωΛ' (div_pos (mul_pos two_pos hω) three_pos).le (Real.exp_pos _).le
    have h1d : ∀ z ∈ V.supportInDomain, ∀ s : ℝ, 0 < s → ‖z‖ + 2 * s ≤ ρ →
        ENNReal.ofReal (ω * s ^ n / 2) ≤ V.weight (closedBall z s) := by
      intro z hz s hs hzs
      have hsub : closedBall z (2 * s) ⊆ closedBall 0 ρ :=
        closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith only [hzs])
      apply ENNReal.ofReal_le_of_le_toReal
      rw [mul_div_right_comm]
      exact (mul_le_mul_of_nonneg_right h1dc (pow_pos hs n).le).trans
        (hM2 z hz (2 * s) s hs (by linarith only [hs]) hsub)
    exact ⟨hm1, hup2, h1b, h1d⟩
  obtain ⟨hyV, hyB⟩ := hy
  rw [mem_closedBall, dist_zero_right] at hyB
  by_cases hsmall : ‖y‖ ≤ c₀ * ρ
  · have h := hT y ⟨hyV, by rwa [mem_closedBall, dist_zero_right]⟩
    linarith only [h, mul_nonneg hκ0.le (norm_nonneg y)]
  replace hsmall : c₀ * ρ < ‖y‖ := lt_of_not_ge hsmall
  set θ₀ : ℝ := (1 - γ) / 8 with hθ₀_def
  have hθ₀ : 0 < θ₀ := by rw [hθ₀_def]; linarith only [hγ1]
  have hθ₀8 : θ₀ ≤ 1 / 8 := by rw [hθ₀_def]; linarith only [hγ0]
  have hcρ : 0 < c₀ * ρ := mul_pos hc0 hρ
  have hy0 : 0 < ‖y‖ := hcρ.trans hsmall
  have h1θ : 0 < 1 - θ₀ := by linarith only [hθ₀8]
  set R : ℝ := ‖y‖ / (1 - θ₀) with hR_def
  have hR : 0 < R := div_pos hy0 h1θ
  have hRne : R ≠ 0 := hR.ne'
  have hyR : ‖y‖ = (1 - θ₀) * R := by rw [hR_def, mul_div_cancel₀ _ h1θ.ne']
  have hRρ : R < ρ := by
    rw [hR_def, div_lt_iff₀ h1θ, hθ₀_def]
    linarith only [hyB, mul_pos (sub_pos.2 hγ1) hρ]
  have hyleR : ‖y‖ ≤ R := by linarith only [hyR, mul_nonneg hθ₀.le hR.le]
  let V' : Varifold n ((fun x : Amb n ℓ => R⁻¹ • (x - 0)) '' U) := V.rescale 0 R hR
  have hwV' : V'.weight = (ENNReal.ofReal (R ^ n))⁻¹ •
      V.weight.map (fun x : Amb n ℓ => R⁻¹ • (x - 0)) := by
    simpa only [sub_zero] using rescale_weight V (c := 0) hR
  have hemb : MeasurableEmbedding (fun x : Amb n ℓ => R⁻¹ • (x - 0)) := by
    simpa only [sub_zero] using measurableEmbedding_const_smul₀ (α := Amb n ℓ) (inv_ne_zero hRne)
  have hpre : ∀ (c : Amb n ℓ) (t : ℝ),
      (fun x : Amb n ℓ => R⁻¹ • (x - 0)) ⁻¹' closedBall c t = closedBall (R • c) (R * t) := by
    intro c t
    ext z
    simp only [mem_preimage, mem_closedBall, dist_eq_norm, sub_zero]
    rw [show R⁻¹ • z - c = R⁻¹ • (z - R • c) by rw [smul_sub, inv_smul_smul₀ hRne], norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), inv_mul_le_iff₀ hR]
  have hball : ∀ (c : Amb n ℓ) (t : ℝ), V'.weight (closedBall c t) =
      (ENNReal.ofReal (R ^ n))⁻¹ * V.weight (closedBall (R • c) (R * t)) := by
    intro c t
    rw [hwV', Measure.smul_apply, hemb.map_apply, hpre, smul_eq_mul]
  have hint : ∀ r : ℝ, ∫⁻ x in closedBall (0 : Amb n ℓ) r, ‖R • H (0 + R • x)‖ₑ ∂V'.weight =
      (ENNReal.ofReal (R ^ n))⁻¹ *
        (ENNReal.ofReal R * ∫⁻ x in closedBall (0 : Amb n ℓ) (R * r), ‖H x‖ₑ ∂V.weight) := by
    intro r
    rw [hwV', Measure.restrict_smul, lintegral_smul_measure, hemb.restrict_map, hemb.lintegral_map,
      hpre, smul_zero, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul]
    congr 1
    apply lintegral_congr
    intro x
    simp only [sub_zero, zero_add, smul_inv_smul₀ hRne]
    rw [enorm_smul, Real.enorm_of_nonneg hR.le]
  have hU' : IsOpen ((fun x : Amb n ℓ => R⁻¹ • (x - 0)) '' U) := V'.isOpen_domain
  set H' : Amb n ℓ → Amb n ℓ := fun x => R • H (0 + R • x) with hH'_def
  have hB1 : closedBall (0 : Amb n ℓ) 1 ⊆ (fun x : Amb n ℓ => R⁻¹ • (x - 0)) '' U := by
    intro x hx
    refine ⟨R • x, hBU ?_, by simp [hRne]⟩
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    rw [mem_closedBall, dist_zero_right] at hx
    linarith only [mul_le_mul_of_nonneg_left hx hR.le, hRρ]
  set ξ : Amb n ℓ := R⁻¹ • y with hξ_def
  have hξ : ‖ξ‖ = 1 - θ₀ := by
    rw [hξ_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), hyR,
      mul_comm (1 - θ₀) R, inv_mul_cancel_left₀ hRne]
  have hRξ : R • ξ = y := by rw [hξ_def, smul_inv_smul₀ hRne]
  set τ : ℝ := c₀ * ρ / (2 * R) with hτ_def
  have hτ0 : 0 < τ := div_pos hcρ (mul_pos two_pos hR)
  have hτR : τ * R = c₀ * ρ / 2 := by
    rw [hτ_def, div_mul_eq_mul_div, mul_div_mul_right _ _ hRne]
  have hτ1 : τ ≤ 1 := by
    rw [hτ_def, div_le_one (mul_pos two_pos hR)]
    linarith only [hsmall, hyleR, hR]
  have hτ2 : 2 * δ ≤ τ := by
    rw [hτ_def, le_div_iff₀ (mul_pos two_pos hR)]
    linarith only [mul_le_mul_of_nonneg_right hδc₀ hR.le, mul_lt_mul_of_pos_left hRρ hc0]
  set δ' : ℝ := 3 * C1 * δ with hδ'_def
  have hδ'0 : 0 < δ' := mul_pos (mul_pos three_pos hC1) hδ
  have hδ'14 : δ' ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
    have h16 : ((1 / 2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← h16]
    exact Real.rpow_le_rpow hδ'0.le (hC1δ.trans_eq (by norm_num)) (by norm_num)
  have hpinch : ∀ r ∈ Icc δ 1,
      |(V'.weight (closedBall 0 1)).toReal / ω -
          (V'.weight (closedBall 0 δ)).toReal / (ω * δ ^ n)| +
        r ^ (1 - (n : ℝ)) * ∫ x in closedBall (0 : Amb n ℓ) r, ‖R • H (0 + R • x)‖ ∂V'.weight ≤
        δ' := by
    have hterm1 : |(V'.weight (closedBall 0 1)).toReal / ω -
        (V'.weight (closedBall 0 δ)).toReal / (ω * δ ^ n)| ≤ 2 * (C1 * δ) := by
      have hRδρ : R * δ < ρ := by
        linarith only [mul_le_mul_of_nonneg_left hδ1 hR.le, hRρ]
      have e1 : (V'.weight (closedBall 0 1)).toReal / ω =
          (V.weight (closedBall 0 R)).toReal / (ω * R ^ n) := by
        rw [hball, smul_zero, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal (pow_pos hR n).le, inv_mul_eq_div, div_div, mul_comm (R ^ n)]
      have e2 : (V'.weight (closedBall 0 δ)).toReal / (ω * δ ^ n) =
          (V.weight (closedBall 0 (R * δ))).toReal / (ω * (R * δ) ^ n) := by
        rw [hball, smul_zero, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal (pow_pos hR n).le, mul_pow R δ, inv_mul_eq_div, div_div,
          mul_left_comm (R ^ n)]
      rw [e1, e2]
      have h1 := hm1 R hR hRρ
      have h2 := hm1 (R * δ) (mul_pos hR hδ) hRδρ
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    intro r hr
    have hr0 : 0 < r := hδ.trans_le hr.1
    have hRr : 0 < R * r := mul_pos hR hr0
    have hRrρ : R * r < ρ := by linarith only [mul_le_mul_of_nonneg_left hr.2 hR.le, hRρ]
    have hint2 : ∫ x in closedBall (0 : Amb n ℓ) r, ‖R • H (0 + R • x)‖ ∂V'.weight ≤
        (1 + 2 * ω) * δ * r ^ (n - 1) := by
      have hlint : ∫⁻ x in closedBall (0 : Amb n ℓ) r, ‖R • H (0 + R • x)‖ₑ ∂V'.weight ≤
          ENNReal.ofReal ((1 + 2 * ω) * δ * r ^ (n - 1)) := by
        rw [hint r]
        calc (ENNReal.ofReal (R ^ n))⁻¹ *
              (ENNReal.ofReal R * ∫⁻ x in closedBall (0 : Amb n ℓ) (R * r), ‖H x‖ₑ ∂V.weight)
            ≤ (ENNReal.ofReal (R ^ n))⁻¹ *
              (ENNReal.ofReal R * ENNReal.ofReal ((1 + 2 * ω) * δ * (R * r) ^ (n - 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1b (R * r) hRr hRrρ)
                zero_le) zero_le
          _ = ENNReal.ofReal ((1 + 2 * ω) * δ * r ^ (n - 1)) := by
              rw [← ENNReal.ofReal_inv_of_pos (pow_pos hR n), ← ENNReal.ofReal_mul hR.le,
                ← ENNReal.ofReal_mul (inv_pos.2 (pow_pos hR n)).le]
              congr 1
              rw [mul_pow R r, ← pow_sub_one_mul (Nat.one_le_iff_ne_zero.mp hn) R]
              field_simp
      calc ∫ x in closedBall (0 : Amb n ℓ) r, ‖R • H (0 + R • x)‖ ∂V'.weight
          ≤ (∫⁻ x in closedBall (0 : Amb n ℓ) r,
              ENNReal.ofReal ‖‖R • H (0 + R • x)‖‖ ∂V'.weight).toReal :=
            (Real.le_norm_self _).trans (norm_integral_le_lintegral_norm _)
        _ = (∫⁻ x in closedBall (0 : Amb n ℓ) r, ‖R • H (0 + R • x)‖ₑ ∂V'.weight).toReal := by
            simp_rw [norm_norm, ofReal_norm]
        _ ≤ (1 + 2 * ω) * δ * r ^ (n - 1) :=
            ENNReal.toReal_le_of_le_ofReal (by positivity) hlint
    have hrr : r ^ (1 - (n : ℝ)) * r ^ (n - 1) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr0, Nat.cast_sub hn, Nat.cast_one,
        show (1 - (n : ℝ)) + ((n : ℝ) - 1) = 0 by ring, Real.rpow_zero]
    have hterm2 : r ^ (1 - (n : ℝ)) *
        ∫ x in closedBall (0 : Amb n ℓ) r, ‖R • H (0 + R • x)‖ ∂V'.weight ≤ (1 + 2 * ω) * δ := by
      calc _ ≤ r ^ (1 - (n : ℝ)) * ((1 + 2 * ω) * δ * r ^ (n - 1)) :=
            mul_le_mul_of_nonneg_left hint2 (Real.rpow_nonneg hr0.le _)
        _ = (1 + 2 * ω) * δ := by rw [mul_left_comm, hrr, mul_one]
    calc _ ≤ 2 * (C1 * δ) + (1 + 2 * ω) * δ := add_le_add hterm1 hterm2
      _ ≤ δ' := by linarith only [mul_le_mul_of_nonneg_right hC1big hδ.le, hδ'_def]
  have hmass' : V'.weight (closedBall 0 1) ≤ ENNReal.ofReal (2 * ω) := by
    rw [hball, smul_zero, mul_one]
    calc (ENNReal.ofReal (R ^ n))⁻¹ * V.weight (closedBall 0 R)
        ≤ (ENNReal.ofReal (R ^ n))⁻¹ * ENNReal.ofReal (2 * ω * R ^ n) :=
          mul_le_mul_of_nonneg_left (hup2 R hR hRρ) zero_le
      _ = ENNReal.ofReal (2 * ω) := by
          rw [ENNReal.ofReal_mul (mul_pos two_pos hω).le, mul_left_comm,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (pow_pos hR n)).ne' ENNReal.ofReal_ne_top,
            mul_one]
  have hκ8 : κ / 8 ∈ Ioc 0 θ₀ := ⟨by positivity, by linarith only [hκ, hκ0]⟩
  obtain ⟨hcon, -⟩ := hC9 δ θ₀ δ' hδ (by linarith only [hδ8]) hθ₀ (by linarith only [hθ₀8])
    hδ'0 (by linarith only [hC1δ]) ξ hξ _ hU' hB1 V' H' hpinch hmass' (κ / 8) hκ8 τ
    ⟨hτ2, hτ1⟩
  have hs0 : 0 < R * (κ / 16) := mul_pos hR (by positivity)
  have hLHS : ENNReal.ofReal target ≤
      V'.weight (closedBall ξ ((1 - δ' ^ (1 / 4 : ℝ)) * (κ / 8))) := by
    have hs : ‖y‖ + 2 * (R * (κ / 16)) ≤ ρ := by
      rw [hyR]; linarith only [mul_le_mul_of_nonneg_left hκ hR.le, mul_nonneg hθ₀.le hR.le, hRρ]
    calc ENNReal.ofReal target
        = (ENNReal.ofReal (R ^ n))⁻¹ * ENNReal.ofReal (ω * (R * (κ / 16)) ^ n / 2) := by
          rw [← ENNReal.ofReal_inv_of_pos (pow_pos hR n),
            ← ENNReal.ofReal_mul (inv_pos.2 (pow_pos hR n)).le]
          congr 1
          rw [htarget_def, mul_pow R, mul_left_comm ω, mul_div_assoc (R ^ n),
            inv_mul_cancel_left₀ (pow_ne_zero n hRne)]
      _ ≤ (ENNReal.ofReal (R ^ n))⁻¹ * V.weight (closedBall y (R * (κ / 16))) :=
          mul_le_mul_of_nonneg_left (h1d y hyV _ hs0 hs) zero_le
      _ = V'.weight (closedBall ξ (κ / 16)) := by rw [hball, hRξ]
      _ ≤ V'.weight (closedBall ξ ((1 - δ' ^ (1 / 4 : ℝ)) * (κ / 8))) := by
          apply measure_mono
          apply closedBall_subset_closedBall
          linarith only [mul_le_mul_of_nonneg_right hδ'14 (by positivity : (0 : ℝ) ≤ κ / 8)]
  have hpos : V.weight (closedBall (τ • y) (R * (τ * (κ / 8)))) ≠ 0 := by
    intro h0
    have hzero : V'.weight (closedBall (τ • ξ) (τ * (κ / 8))) = 0 := by
      rw [hball, smul_comm, hRξ, h0, mul_zero]
    rw [hzero, mul_zero, zero_add] at hcon
    have herr : C9 * δ' ^ (1 / 4 : ℝ) * |Real.log δ| < target :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C9 0)
        (Real.rpow_nonneg hδ'0.le _)) (abs_nonneg _)).trans_lt (hδ5' δ hδ hδδ5)
    have h := hLHS.trans hcon
    rw [ENNReal.ofReal_le_ofReal_iff'] at h
    rcases h with h | h <;> linarith only [h, herr, htarget]
  obtain ⟨z, hzB, hzμ⟩ := Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.2 hpos)
  rw [mem_closedBall, dist_eq_norm] at hzB
  have hzn : ‖z‖ ≤ τ * R := by
    have h1 : ‖z‖ ≤ ‖z - τ • y‖ + ‖τ • y‖ := by
      calc ‖z‖ = ‖(z - τ • y) + τ • y‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - τ • y‖ + ‖τ • y‖ := norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg hτ0.le, hyR] at h1
    linarith only [h1, hzB, mul_le_mul_of_nonneg_left (show κ / 8 ≤ θ₀ by linarith only [hκ, hκ0])
      (mul_nonneg hτ0.le hR.le)]
  have hzV : z ∈ V.supportInDomain := by
    refine ⟨hBU ?_, hzμ⟩
    rw [mem_closedBall, dist_zero_right]
    linarith only [hzn, hτR, mul_le_mul_of_nonneg_right hc1 hρ.le, hρ]
  have hzT := hT z ⟨hzV, by rw [mem_closedBall, dist_zero_right]; linarith only [hzn, hτR, hcρ]⟩
  have hhom : τ * infDist y (T : Set (Amb n ℓ)) ≤ infDist (τ • y) (T : Set (Amb n ℓ)) := by
    rw [le_infDist ⟨0, T.zero_mem⟩]
    intro w hw
    have hw' : τ⁻¹ • w ∈ (T : Set (Amb n ℓ)) := T.smul_mem τ⁻¹ hw
    calc τ * infDist y (T : Set (Amb n ℓ)) ≤ τ * dist y (τ⁻¹ • w) :=
          mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hw') hτ0.le
      _ = dist (τ • y) (τ • (τ⁻¹ • w)) := by rw [dist_smul₀, Real.norm_of_nonneg hτ0.le]
      _ = dist (τ • y) w := by rw [smul_inv_smul₀ hτ0.ne']
  have htri : infDist (τ • y) (T : Set (Amb n ℓ)) ≤
      infDist z (T : Set (Amb n ℓ)) + dist (τ • y) z := infDist_le_infDist_add_dist
  rw [dist_comm, dist_eq_norm] at htri
  have hD : τ * infDist y (T : Set (Amb n ℓ)) ≤ τ * (5 / 8 * κ * R) := by
    linarith only [hhom, htri, hzT, hzB, mul_le_mul_of_nonneg_left hzn (half_pos hκ0).le]
  have hD' : infDist y (T : Set (Amb n ℓ)) ≤ 5 / 8 * κ * R := le_of_mul_le_mul_left hD hτ0
  rw [hyR]
  linarith only [hD', mul_le_mul_of_nonneg_left hθ₀8 (mul_pos hκ0 hR).le, mul_pos hκ0 hR]

end DifferentialGeometry.Analysis.GeometricMeasure.Allard
