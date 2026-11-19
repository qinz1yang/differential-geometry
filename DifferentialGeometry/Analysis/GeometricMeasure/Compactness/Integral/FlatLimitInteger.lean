/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Compactness.Integral.FibreDensitySumBound
public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.Rectifiability

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal CompactlySupported Pointwise

namespace DifferentialGeometry.Analysis.GeometricMeasure.Compactness

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

private theorem starProjection_symm {N n : ℕ} (P : Grassmannian n (EuclideanSpace ℝ (Fin N)))
    (u v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (P.starProjection u) v = inner ℝ u (P.starProjection v) :=
  P.toSubmodule.inner_starProjection_left_eq_right u v

private theorem starProjection_idem {N n : ℕ} (P : Grassmannian n (EuclideanSpace ℝ (Fin N)))
    (v : EuclideanSpace ℝ (Fin N)) : P.starProjection (P.starProjection v) = P.starProjection v :=
  P.toSubmodule.starProjection_eq_self_iff.2 (P.toSubmodule.orthogonalProjectionOnto v).2

private theorem densityQuotient_eq {N : ℕ} (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x r =
      μ (closedBall x r) / (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n) := by
  rw [dimensionalDensityQuotient, univ_inter, ENNReal.rpow_natCast]
  rfl

private theorem hasDensity_of_ball_mass_bounds :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (a : ℝ≥0∞), (∀ c : ℝ≥0∞, c < a * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) → ∀ᶠ t in 𝓝[>] (0 : ℝ), c * ENNReal.ofReal t ^ n ≤ μ (closedBall x t)) → (∀ c : ℝ≥0∞, a * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) < c → ∀ᶠ t in 𝓝[>] (0 : ℝ), μ (closedBall x t) ≤ c * ENNReal.ofReal t ^ n) → HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x a := by
  intro N n μ x a hlower hupper
  have hω₀ : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 :=
    (realUnitBallVolume_pos (Nat.cast_nonneg n)).ne'
  have hω : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := realUnitBallVolume_ne_top _ _
  rw [HasDimensionalDensityAt, tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨b', hbb', hb'a⟩ := exists_between hb
    filter_upwards [hlower _ (ENNReal.mul_lt_mul_left hω₀ hω hb'a), self_mem_nhdsWithin]
      with t hmass ht
    have hD₀ : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal t ^ n ≠ 0 :=
      mul_ne_zero hω₀ (pow_ne_zero n (ENNReal.ofReal_pos.mpr ht).ne')
    have hD : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal t ^ n ≠ ∞ :=
      ENNReal.mul_ne_top hω (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    calc b < b' := hbb'
      _ ≤ dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x t := by
        rw [densityQuotient_eq, ENNReal.le_div_iff_mul_le (Or.inl hD₀) (Or.inl hD), ← mul_assoc]
        exact hmass
  · obtain ⟨b', hab', hb'b⟩ := exists_between hb
    filter_upwards [hupper _ (ENNReal.mul_lt_mul_left hω₀ hω hab')] with t hmass
    calc dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x t ≤ b' := by
          rw [densityQuotient_eq]
          exact ENNReal.div_le_of_le_mul (by rwa [← mul_assoc])
      _ < b := hb'b

private theorem plane_measure_ball :
    ∀ (N n : ℕ) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (a : EuclideanSpace ℝ (Fin N)) (r : ℝ), a ∈ T.toSubmodule → 0 < r → (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ((T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall a r) = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n ∧ (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ((T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ ball a r) = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n := by
  intro N n T a r ha hr
  let B : OrthonormalBasis (Fin n) ℝ T.toSubmodule :=
    (stdOrthonormalBasis ℝ T.toSubmodule).reindex (finCongr (T.finrank_eq))
  let L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    T.toSubmodule.subtypeₗᵢ.comp B.repr.symm.toLinearIsometry
  have hLrepr : ∀ v : T.toSubmodule, L (B.repr v) = v := fun v ↦ by simp [L]
  let ι : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) := fun x ↦ a + L x
  have hι : Isometry ι := Isometry.of_dist_eq fun x y ↦ by
    simp only [ι, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, L.norm_map]
  have hι0 : ι 0 = a := by simp [ι]
  have hrange : range ι = (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨B.repr ⟨y - a, T.toSubmodule.sub_mem hy ha⟩, by simp [ι, hLrepr]⟩⟩
    rintro ⟨x, rfl⟩
    exact T.toSubmodule.add_mem ha (B.repr.symm x).2
  have hvol : ∀ S : Set (EuclideanSpace ℝ (Fin n)),
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (ι '' S) = volume S := fun S ↦ by
    rw [hι.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  constructor
  · rw [← hrange, inter_comm, ← hι0, ← image_preimage_eq_inter_range, hι.preimage_closedBall,
      hvol, Measure.addHaar_closedBall _ _ hr.le, finrank_euclideanSpace_fin, ← volume_ball_zero_one_eq_realUnitBallVolume n,
      ENNReal.ofReal_pow hr.le, mul_comm]
  · rw [← hrange, inter_comm, ← hι0, ← image_preimage_eq_inter_range, hι.preimage_ball, hvol,
      Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace_fin, ← volume_ball_zero_one_eq_realUnitBallVolume n,
      ENNReal.ofReal_pow hr.le, mul_comm]

private theorem tendsto_weight_integral :
    ∀ (N n : ℕ) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ₀ : ℝ) (W : ℕ → Varifold n (ball (0 : EuclideanSpace ℝ (Fin N)) 5)), (∀ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), tsupport f ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 5 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) → Tendsto (fun k ↦ ∫ z, f z ∂(W k).toMeasure) atTop (𝓝 (θ₀ * ∫ z, f z ∂(planeVarifoldMeasure P)))) → ∀ g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 5 → Tendsto (fun k ↦ ∫ x, g x ∂(W k).weight) atTop (𝓝 (θ₀ * ∫ x in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))))) := by
  intro N n P θ₀ W hconv g hg hgc hg5
  have hFsupp : tsupport (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ g z.1) ⊆
      tsupport g ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) :=
    closure_minimal (fun z hz ↦ ⟨subset_tsupport g hz, mem_univ _⟩)
      ((isClosed_tsupport g).prod isClosed_univ)
  let f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ) :=
    { toFun := fun z ↦ g z.1
      continuous_toFun := hg.comp continuous_fst
      hasCompactSupport' :=
        (hgc.isCompact.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport _) hFsupp }
  have hlim := hconv f (hFsupp.trans (Set.prod_mono hg5 subset_rfl))
  have hleft : ∀ k, ∫ z, f z ∂(W k).toMeasure = ∫ x, g x ∂(W k).weight := fun k ↦ by
    rw [Varifold.weight, integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]
    rfl
  have hright : ∫ z, f z ∂(planeVarifoldMeasure P) =
      ∫ x in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
    rw [planeVarifoldMeasure, integral_map measurable_prodMk_right.aemeasurable
      (map_continuous f).aestronglyMeasurable]
    rfl
  simpa only [hleft, hright] using hlim

private theorem exists_tilt_cutoff :
    ∀ (N n : ℕ) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (χ : EuclideanSpace ℝ (Fin N) → ℝ), Continuous χ → HasCompactSupport χ → ∃ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), (∀ (z : EuclideanSpace ℝ (Fin N)) (S : Grassmannian n (EuclideanSpace ℝ (Fin N))), f (z, S) = χ z * ‖S.starProjection - P.starProjection‖) ∧ tsupport f ⊆ tsupport χ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
  intro N n P χ hχ hχcs
  have ht : Continuous fun S : Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
      ‖S.starProjection - P.starProjection‖ :=
    (Grassmannian.continuous_starProjection.sub continuous_const).norm
  let F : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) → ℝ := fun z ↦ χ z.1 * ‖z.2.starProjection - P.starProjection‖
  have hF : Continuous F := (hχ.comp continuous_fst).mul (ht.comp continuous_snd)
  have hFsupp : tsupport F ⊆ tsupport χ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
    refine closure_minimal (fun z hz ↦ ⟨subset_tsupport χ fun h ↦ hz ?_, mem_univ _⟩)
      ((isClosed_tsupport χ).prod isClosed_univ)
    simp only [F, h, zero_mul]
  have hFcs : HasCompactSupport F :=
    (hχcs.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport F) hFsupp
  exact ⟨⟨⟨F, hF⟩, hFcs⟩, fun z S ↦ rfl, hFsupp⟩

private theorem ball_sandwich :
    ∀ (N n : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (f : C_c(EuclideanSpace ℝ (Fin N), ℝ)) (r₀ a R r : ℝ), NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) → (∀ y ∈ M, 0 ≤ θ y) → IntegrableOn θ (M ∩ closedBall x r₀) μHE[n] → (∀ y, 0 ≤ f y) → (∀ y, f y ≤ 1) → (∀ y, ‖y‖ ≤ a → f y = 1) → (∀ y, R < ‖y‖ → f y = 0) → 0 < r → r * R ≤ r₀ → (((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M).withDensity fun y ↦ ENNReal.ofReal (θ y)) (closedBall x (r * a)) ≤ ENNReal.ofReal (r ^ n * ∫ y in blowUp x r '' M, f y * θ (x + r • y) ∂μHE[n]) ∧ ENNReal.ofReal (r ^ n * ∫ y in blowUp x r '' M, f y * θ (x + r • y) ∂μHE[n]) ≤ (((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M).withDensity fun y ↦ ENNReal.ofReal (θ y)) (closedBall x (r * R)) := by
  intro N n M θ x f r₀ a R r hM hθ hint hf0 hf1 hfa hfR hr hrR
  have hnorm : ∀ z, ‖blowUp x r z‖ = dist z x / r := by
    intro z
    rw [blowUp, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, dist_eq_norm,
      inv_mul_eq_div]
  have hone : ∀ z ∈ closedBall x (r * a), f (blowUp x r z) = 1 := by
    intro z hz
    refine hfa _ ?_
    rw [hnorm, div_le_iff₀ hr, mul_comm a r]
    exact hz
  have hzero : ∀ z ∉ closedBall x (r * R), f (blowUp x r z) = 0 := by
    intro z hz
    refine hfR _ ?_
    rw [hnorm, lt_div_iff₀ hr, mul_comm R r]
    exact not_le.1 hz
  have hball : ∀ s : ℝ, (((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M).withDensity
      fun y ↦ ENNReal.ofReal (θ y)) (closedBall x s) =
      ∫⁻ z in M, (closedBall x s).indicator (fun y ↦ ENNReal.ofReal (θ y)) z ∂μHE[n] := by
    intro s
    rw [withDensity_apply _ measurableSet_closedBall, lintegral_indicator measurableSet_closedBall]
  have hlow_pt : ∀ z, (closedBall x (r * a)).indicator (fun y ↦ ENNReal.ofReal (θ y)) z ≤
      ENNReal.ofReal (f (blowUp x r z)) * ENNReal.ofReal (θ z) := by
    intro z
    by_cases hz : z ∈ closedBall x (r * a)
    · rw [indicator_of_mem hz, hone z hz, ENNReal.ofReal_one, one_mul]
    · rw [indicator_of_notMem hz]
      exact zero_le
  have hup_pt : ∀ z, ENNReal.ofReal (f (blowUp x r z)) * ENNReal.ofReal (θ z) ≤
      (closedBall x (r * R)).indicator (fun y ↦ ENNReal.ofReal (θ y)) z := by
    intro z
    by_cases hz : z ∈ closedBall x (r * R)
    · rw [indicator_of_mem hz]
      exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (hf1 _))
    · rw [indicator_of_notMem hz, hzero z hz, ENNReal.ofReal_zero, zero_mul]
  have hlow : (((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M).withDensity
      fun y ↦ ENNReal.ofReal (θ y)) (closedBall x (r * a)) ≤
      ∫⁻ z in M, ENNReal.ofReal (f (blowUp x r z)) * ENNReal.ofReal (θ z) ∂μHE[n] := by
    rw [hball]
    exact lintegral_mono hlow_pt
  have hup : ∫⁻ z in M, ENNReal.ofReal (f (blowUp x r z)) * ENNReal.ofReal (θ z)
      ∂μHE[n] ≤ (((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M).withDensity
      fun y ↦ ENNReal.ofReal (θ y)) (closedBall x (r * R)) := by
    rw [hball]
    exact lintegral_mono hup_pt
  have hfin : ∫⁻ z in M, ENNReal.ofReal (f (blowUp x r z)) * ENNReal.ofReal (θ z)
      ∂μHE[n] ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (hup.trans (measure_mono (closedBall_subset_closedBall hrR)))
    rw [withDensity_apply _ measurableSet_closedBall,
      Measure.restrict_restrict measurableSet_closedBall, Set.inter_comm]
    exact (Integrable.lintegral_lt_top hint).ne
  have hback : ∀ z, x + r • blowUp x r z = z := by
    intro z
    rw [blowUp, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hI : r ^ n * ∫ y in blowUp x r '' M, f y * θ (x + r • y) ∂μHE[n] =
      ∫ z in M, f (blowUp x r z) * θ z ∂μHE[n] := by
    rw [Rectifiable.setIntegral_blowUp_image N n x r M
      (fun y ↦ f y * θ (x + r • y)) hr]
    simp only [hback]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  have hg0 : 0 ≤ᵐ[(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M]
      fun z ↦ f (blowUp x r z) * θ z := by
    filter_upwards [ae_restrict_mem₀ hM] with z hz
    exact mul_nonneg (hf0 _) (hθ z hz)
  have hind : (closedBall x r₀).indicator (fun z ↦ f (blowUp x r z) * θ z) =
      fun z ↦ f (blowUp x r z) * θ z := by
    funext z
    by_cases hz : z ∈ closedBall x r₀
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz,
        hzero z fun h ↦ hz (closedBall_subset_closedBall hrR h), zero_mul]
  have hgm : AEStronglyMeasurable (fun z ↦ f (blowUp x r z) * θ z)
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M) := by
    rw [← hind, aestronglyMeasurable_indicator_iff measurableSet_closedBall,
      Measure.restrict_restrict measurableSet_closedBall, Set.inter_comm]
    have hcont : Continuous fun z ↦ f (blowUp x r z) :=
      (map_continuous f).comp ((continuous_id.sub continuous_const).const_smul r⁻¹)
    exact hcont.aestronglyMeasurable.mul hint.aestronglyMeasurable
  have hJ : ∫⁻ z in M, ENNReal.ofReal (f (blowUp x r z) * θ z) ∂μHE[n] =
      ∫⁻ z in M, ENNReal.ofReal (f (blowUp x r z)) * ENNReal.ofReal (θ z) ∂μHE[n] :=
    lintegral_congr fun z ↦ ENNReal.ofReal_mul (hf0 _)
  rw [hI, integral_eq_lintegral_of_nonneg_ae hg0 hgm, hJ, ENNReal.ofReal_toReal hfin]
  exact ⟨hlow, hup⟩

private theorem exists_plane_cutoff :
    ∀ (N n : ℕ) (P : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (a R : ℝ), Module.finrank ℝ P = n → 0 < a → a < R → ∃ f : C_c(EuclideanSpace ℝ (Fin N), ℝ), (∀ y, 0 ≤ f y) ∧ (∀ y, f y ≤ 1) ∧ (∀ y, ‖y‖ ≤ a → f y = 1) ∧ (∀ y, R < ‖y‖ → f y = 0) ∧ (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * a ^ n ≤ ∫ y in (P : Set (EuclideanSpace ℝ (Fin N))), f y ∂μHE[n] ∧ ∫ y in (P : Set (EuclideanSpace ℝ (Fin N))), f y ∂μHE[n] ≤ (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * R ^ n := by
  intro N n P a R hP ha haR
  have hRa : 0 < R - a := sub_pos.mpr haR
  have hR : 0 ≤ R := ha.le.trans haR.le
  set g : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ min 1 (max 0 ((R - ‖y‖) / (R - a))) with hg_def
  have hg_cont : Continuous g := by
    simp only [hg_def]
    fun_prop
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦ le_min zero_le_one (le_max_left _ _)
  have hg_le_one : ∀ y, g y ≤ 1 := fun y ↦ min_le_left _ _
  have hg_one : ∀ y, ‖y‖ ≤ a → g y = 1 := by
    intro y hy
    have h1 : 1 ≤ (R - ‖y‖) / (R - a) := by
      rw [le_div_iff₀ hRa]
      linarith
    simp only [hg_def]
    exact min_eq_left (h1.trans (le_max_right _ _))
  have hg_zero : ∀ y, R ≤ ‖y‖ → g y = 0 := by
    intro y hy
    have h1 : (R - ‖y‖) / (R - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hRa.le
    simp only [hg_def]
    rw [max_eq_left h1, min_eq_right zero_le_one]
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R) fun y hy ↦ ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hy
    exact hg_zero y hy.le
  let f : C_c(EuclideanSpace ℝ (Fin N), ℝ) := ⟨⟨g, hg_cont⟩, hg_supp⟩
  have hf : ∀ y, f y = g y := fun y ↦ rfl
  have hω : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := by
    exact realUnitBallVolume_ne_top _ _
  have hball : ∀ s : ℝ, 0 ≤ s →
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (P : Set (EuclideanSpace ℝ (Fin N)))) (closedBall 0 s) =
        realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal s ^ n := by
    intro s hs
    rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
    exact plane_measure_closedBall N n ⟨P, hP⟩ s hs
  have hind_int : ∀ s : ℝ, 0 ≤ s →
      Integrable ((closedBall (0 : EuclideanSpace ℝ (Fin N)) s).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ))
        ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (P : Set (EuclideanSpace ℝ (Fin N)))) := by
    intro s hs
    rw [integrable_indicator_iff measurableSet_closedBall]
    refine integrableOn_const ?_
    rw [hball s hs]
    exact ENNReal.mul_ne_top hω (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hind_integral : ∀ s : ℝ, 0 ≤ s →
      ∫ y in (P : Set (EuclideanSpace ℝ (Fin N))),
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) s).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) y ∂μHE[n] =
        (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * s ^ n := by
    intro s hs
    rw [integral_indicator_one measurableSet_closedBall, measureReal_def, hball s hs,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs]
  have hlow : ∀ y, (closedBall (0 : EuclideanSpace ℝ (Fin N)) a).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) y ≤ f y := by
    intro y
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) a
    · rw [indicator_of_mem hy, hf, hg_one y (by rwa [mem_closedBall, dist_zero_right] at hy)]
      rfl
    · rw [indicator_of_notMem hy, hf]
      exact hg_nonneg y
  have hup : ∀ y, f y ≤ (closedBall (0 : EuclideanSpace ℝ (Fin N)) R).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) y := by
    intro y
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R
    · rw [indicator_of_mem hy, hf]
      exact hg_le_one y
    · rw [indicator_of_notMem hy, hf]
      rw [mem_closedBall, dist_zero_right, not_le] at hy
      exact (hg_zero y hy.le).le
  have hf_int : Integrable (fun y ↦ f y)
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (P : Set (EuclideanSpace ℝ (Fin N)))) := by
    refine Integrable.mono' (hind_int R hR) f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    have hfy : 0 ≤ f y := hg_nonneg y
    rw [Real.norm_eq_abs, abs_of_nonneg hfy]
    exact hup y
  refine ⟨f, hg_nonneg, hg_le_one, hg_one, fun y hy ↦ hg_zero y hy.le, ?_, ?_⟩
  · rw [← hind_integral a ha.le]
    exact integral_mono (hind_int a ha.le) hf_int hlow
  · rw [← hind_integral R hR]
    exact integral_mono hf_int (hind_int R hR) hup

private theorem eventually_ball_mass_ge :
    ∀ (N n : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (r₀ : ℝ), NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) → (∀ y ∈ M, 0 ≤ θ y) → 0 < r₀ → IntegrableOn θ (M ∩ closedBall x r₀) μHE[n] → HasWeightedApproximateTangentSpaceAt n M θ x P → ∀ c : ℝ≥0∞, c < ENNReal.ofReal (θ x) * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) → ∀ᶠ t in 𝓝[>] (0 : ℝ), c * ENNReal.ofReal t ^ n ≤ (((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M).withDensity fun y ↦ ENNReal.ofReal (θ y)) (closedBall x t) := by
  intro N n M θ x P r₀ hM hθ hr₀ hint hP c hc
  have hω0 : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 := (realUnitBallVolume_pos (Nat.cast_nonneg n)).ne'
  have hωtop : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := realUnitBallVolume_ne_top _ _
  have hω : 0 < (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal := ENNReal.toReal_pos hω0 hωtop
  have hθx : 0 < θ x := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h), zero_mul] at hc
    exact ENNReal.not_lt_zero hc
  rw [← ENNReal.ofReal_toReal hωtop, ← ENNReal.ofReal_mul hθx.le] at hc
  obtain ⟨c', hc'0, rfl⟩ : ∃ c' : ℝ, 0 ≤ c' ∧ c = ENNReal.ofReal c' :=
    ⟨c.toReal, ENNReal.toReal_nonneg,
      (ENNReal.ofReal_toReal (hc.trans ENNReal.ofReal_lt_top).ne).symm⟩
  rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hθx hω)] at hc
  have hcont : Tendsto (fun κ : ℝ ↦ θ x * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * κ ^ n) (𝓝[<] 1)
      (𝓝 (θ x * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal)) := by
    have h := ((continuous_pow n).tendsto (1 : ℝ)).const_mul (θ x * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal)
    rw [one_pow, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨κ, hκ, hκ01⟩ := ((hcont.eventually_const_lt hc).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  obtain ⟨f, hf0, hf1, hfκ, hf1', hfP, -⟩ :=
    exists_plane_cutoff N n P κ 1 hP.1 hκ01.1 hκ01.2
  have hlt : c' < θ x * ∫ y in (P : Set (EuclideanSpace ℝ (Fin N))), f y ∂μHE[n] :=
    hκ.trans_le (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfP hθx.le)
  filter_upwards [(hP.2 f).eventually_const_lt hlt, Ioc_mem_nhdsGT hr₀] with t ht htr
  have hsand := (ball_sandwich N n M θ x f r₀ κ 1 t hM hθ hint hf0 hf1
    hfκ hf1' htr.1 ((mul_one t).le.trans htr.2)).2
  rw [mul_one] at hsand
  calc ENNReal.ofReal c' * ENNReal.ofReal t ^ n = ENNReal.ofReal (t ^ n * c') := by
        rw [← ENNReal.ofReal_pow htr.1.le, ← ENNReal.ofReal_mul hc'0, mul_comm c']
    _ ≤ ENNReal.ofReal (t ^ n *
          ∫ y in blowUp x t '' M, f y * θ (x + t • y) ∂μHE[n]) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht.le (pow_nonneg htr.1.le n))
    _ ≤ _ := hsand

private theorem eventually_ball_mass_le :
    ∀ (N n : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (r₀ : ℝ), NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) → (∀ y ∈ M, 0 ≤ θ y) → x ∈ M → 0 < r₀ → IntegrableOn θ (M ∩ closedBall x r₀) μHE[n] → HasWeightedApproximateTangentSpaceAt n M θ x P → ∀ c : ℝ≥0∞, ENNReal.ofReal (θ x) * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) < c → ∀ᶠ t in 𝓝[>] (0 : ℝ), (((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M).withDensity fun y ↦ ENNReal.ofReal (θ y)) (closedBall x t) ≤ c * ENNReal.ofReal t ^ n := by
  intro N n M θ x P r₀ hM hθ hx hr₀ hint hP c hc
  have hω : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := by
    exact realUnitBallVolume_ne_top _ _
  have hθx : 0 ≤ θ x := hθ x hx
  by_cases hctop : c = ∞
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hctop, ENNReal.top_mul (pow_ne_zero n (ENNReal.ofReal_pos.2 (mem_Ioi.1 ht)).ne')]
    exact le_top
  have hc' : θ x * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal < c.toReal := by
    refine (ENNReal.ofReal_lt_ofReal_iff'.1 ?_).1
    rwa [ENNReal.ofReal_mul hθx, ENNReal.ofReal_toReal hω, ENNReal.ofReal_toReal hctop]
  have hlim : Tendsto (fun κ : ℝ ↦ θ x * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * κ⁻¹ ^ n) (𝓝[<] 1)
      (𝓝 (θ x * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal)) := by
    have h : Tendsto (fun κ : ℝ ↦ θ x * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * κ⁻¹ ^ n) (𝓝 1)
        (𝓝 (θ x * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * (1 : ℝ)⁻¹ ^ n)) :=
      tendsto_const_nhds.mul ((tendsto_inv₀ one_ne_zero).pow n)
    rw [inv_one, one_pow, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨κ, hκc, hκ0, hκ1⟩ :=
    ((hlim.eventually_lt_const hc').and (Ioo_mem_nhdsLT zero_lt_one)).exists
  obtain ⟨f, hf0, hf1, hfa, hfR, -, hfP⟩ := exists_plane_cutoff N n P 1 κ⁻¹
    hP.1 zero_lt_one ((one_lt_inv₀ hκ0).2 hκ1)
  have hfc : θ x * ∫ y in (P : Set (EuclideanSpace ℝ (Fin N))), f y ∂μHE[n] < c.toReal := by
    refine (mul_le_mul_of_nonneg_left hfP hθx).trans_lt ?_
    rwa [← mul_assoc]
  filter_upwards [(hP.2 f).eventually_lt_const hfc, Ioc_mem_nhdsGT (mul_pos hκ0 hr₀)]
    with t hIt ht
  have htR : t * κ⁻¹ ≤ r₀ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hκ0, mul_comm r₀ κ]
    exact ht.2
  have hsand := (ball_sandwich N n M θ x f r₀ 1 κ⁻¹ t hM hθ hint hf0 hf1
    hfa hfR ht.1 htR).1
  rw [mul_one] at hsand
  refine hsand.trans ((ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hIt.le (pow_nonneg ht.1.le n))).trans_eq ?_)
  rw [mul_comm (t ^ n), ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hctop,
    ENNReal.ofReal_pow ht.1.le]

private theorem hasDensity_of_hasWeightedApproximateTangentSpaceAt :
    ∀ (N n : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (r₀ : ℝ), NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) → (∀ y ∈ M, 0 ≤ θ y) → x ∈ M → 0 < r₀ → IntegrableOn θ (M ∩ closedBall x r₀) μHE[n] → HasWeightedApproximateTangentSpaceAt n M θ x P → HasDimensionalDensityAt (((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M).withDensity fun y ↦ ENNReal.ofReal (θ y)).toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x (ENNReal.ofReal (θ x)) := by
  intro N n M θ x P r₀ hM hθ hx hr₀ hint hP
  exact hasDensity_of_ball_mass_bounds N n _ x _
    (eventually_ball_mass_ge N n M θ x P r₀ hM hθ hr₀ hint hP)
    (eventually_ball_mass_le N n M θ x P r₀ hM hθ hx hr₀ hint hP)

private theorem weight_eq_withDensity {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    {V : Varifold n U} {M : Set (EuclideanSpace ℝ (Fin N))} {θ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV : V.isVarifoldOf M θ) :
    V.weight = ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M).withDensity
      (fun x ↦ ENNReal.ofReal (θ x)) := by
  obtain ⟨-, -, P, hP, -, hVeq⟩ := hV
  rw [Varifold.weight, hVeq, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
    (aemeasurable_id'.prodMk hP)]
  exact Measure.map_id

theorem integral_density_integer :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U), V.isIntegral → ∀ᵐ x ∂V.weight, ∃ k : ℕ, 1 ≤ k ∧ HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x (k : ℝ≥0∞) := by
  intro N n U V hV
  obtain ⟨M, θ, hVM, hint⟩ := hV
  have hweight := weight_eq_withDensity hVM
  obtain ⟨-, ⟨hMU, hMnull, hθpos, -, hθint⟩, P, -, htan, -⟩ := hVM
  have hkey : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M), ∃ k : ℕ, 1 ≤ k ∧
      HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x
        (k : ℝ≥0∞) := by
    filter_upwards [htan, hint, ae_restrict_mem₀ hMnull] with x hS hk hxM
    obtain ⟨k, hk⟩ := hk
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp V.isOpen_domain x (hMU hxM)
    have hcl : closedBall x (ε / 2) ⊆ U :=
      (closedBall_subset_ball (by linarith)).trans hball
    have hdens := hasDensity_of_hasWeightedApproximateTangentSpaceAt N n M θ x
      (P x).toSubmodule (ε / 2) hMnull (fun y hy ↦ (hθpos y hy).le) hxM (by linarith)
      (hθint _ (isCompact_closedBall x (ε / 2)) hcl) hS
    rw [← hweight] at hdens
    refine ⟨k, ?_, ?_⟩
    · have hpos := hθpos x hxM
      rw [hk] at hpos
      exact_mod_cast hpos
    · rwa [hk, ENNReal.ofReal_natCast] at hdens
  have hac : V.weight ≪ (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M := by
    rw [hweight]
    exact withDensity_absolutelyContinuous _ _
  exact hac.ae_le hkey

private theorem exists_open_cover_finite_measure :
    ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (U : Set (EuclideanSpace ℝ (Fin N))), IsOpen U →
      (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K ≠ ∞) →
      ∃ W : ℕ → Set (EuclideanSpace ℝ (Fin N)), (∀ i, IsOpen (W i) ∧ W i ⊆ U ∧ μ (W i) ≠ ∞) ∧ U ⊆ ⋃ i, W i := by
  intro N μ U hU hfin
  have hr : ∀ y : U, ∃ r : ℝ, 0 < r ∧ closedBall (y : EuclideanSpace ℝ (Fin N)) r ⊆ U := fun y => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU y y.2
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  choose r hr0 hrU using hr
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y : U => ball (y : EuclideanSpace ℝ (Fin N)) (r y)) (fun _ => isOpen_ball)
  have : Countable T := hTc.to_subtype
  obtain ⟨f, hf⟩ := exists_surjective_nat (Option T)
  refine ⟨fun i => (f i).elim ∅ (fun y => ball ((y : U) : EuclideanSpace ℝ (Fin N)) (r y)), ?_, ?_⟩
  · intro i
    cases h : f i with
    | none => simp [h]
    | some y =>
      simp only [h, Option.elim_some]
      refine ⟨isOpen_ball, ball_subset_closedBall.trans (hrU y), ?_⟩
      exact ne_top_of_le_ne_top (hfin _ (isCompact_closedBall _ _) (hrU y))
        (measure_mono ball_subset_closedBall)
  · intro x hx
    have hx' : x ∈ ⋃ y : U, ball (y : EuclideanSpace ℝ (Fin N)) (r y) :=
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr0 _)⟩
    rw [← hT] at hx'
    obtain ⟨y, hyT, hxy⟩ := mem_iUnion₂.1 hx'
    obtain ⟨i, hi⟩ := hf (some ⟨y, hyT⟩)
    refine mem_iUnion.2 ⟨i, ?_⟩
    simp only [hi, Option.elim_some]
    exact hxy

private theorem exists_open_superset_measure_lt :
    ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (W A : Set (EuclideanSpace ℝ (Fin N))) (ε : ℝ≥0∞), IsOpen W →
      μ W ≠ ∞ → A ⊆ W → μ A < ε →
      ∃ O : Set (EuclideanSpace ℝ (Fin N)), IsOpen O ∧ A ⊆ O ∧ O ⊆ W ∧ μ O < ε := by
  intro N μ W A ε hW hWfin hAW hAε
  have : IsFiniteMeasure (μ.restrict W) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hWfin.lt_top⟩
  obtain ⟨O', hAO', hO', hO'ε⟩ :=
    Set.exists_isOpen_lt_of_lt A ε ((Measure.restrict_apply_le W A).trans_lt hAε)
  refine ⟨O' ∩ W, hO'.inter hW, subset_inter hAO' hAW, inter_subset_right, ?_⟩
  rwa [Measure.restrict_apply hO'.measurableSet] at hO'ε

private theorem hausdorff_null_of_weight_null :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (U Z : Set (EuclideanSpace ℝ (Fin N))), IsOpen U → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K ≠ ∞) → Z ⊆ U → μ Z = 0 → (∀ x ∈ Z, 0 < limsup (dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x) (𝓝[>] 0)) → (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) Z = 0 := by
  intro N n μ U Z hU hfin hZU hZ hpos
  have hcar : borel (EuclideanSpace ℝ (Fin N)) ≤ μ.toOuterMeasure.caratheodory := by
    rw [← BorelSpace.measurable_eq]
    exact le_toOuterMeasure_caratheodory μ
  obtain ⟨W, hW, hUW⟩ := exists_open_cover_finite_measure N μ U hU hfin
  have hcover : Z ⊆ ⋃ i, ⋃ k : ℕ,
      {x | x ∈ Z ∧ x ∈ W i ∧ ((k : ℝ≥0∞) + 1)⁻¹ ≤ limsup (dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x) (𝓝[>] 0)} := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hUW (hZU hx))
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (hpos x hx).ne'
    exact mem_iUnion₂.2 ⟨i, k, hx, hi, (ENNReal.inv_le_inv.2 le_self_add).trans hk.le⟩
  refine measure_mono_null hcover (measure_iUnion_null fun i ↦ measure_iUnion_null fun k ↦ ?_)
  set A := {x | x ∈ Z ∧ x ∈ W i ∧ ((k : ℝ≥0∞) + 1)⁻¹ ≤ limsup (dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x) (𝓝[>] 0)}
  have key : ∀ ε : ℝ≥0∞, 0 < ε →
      ((k : ℝ≥0∞) + 1)⁻¹ * (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) A < ε := by
    intro ε hε
    obtain ⟨O, hO, hAO, -, hOε⟩ := exists_open_superset_measure_lt N μ
      (W i) A ε (hW i).1 (hW i).2.2 (fun x hx ↦ hx.2.1)
      ((measure_mono_null (fun x hx ↦ hx.1) hZ).trans_lt hε)
    have hden : ∀ x ∈ A, ((k : ℝ≥0∞) + 1)⁻¹ ≤
        dimensionalUpperDensity μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) O x := by
      intro x hx
      obtain ⟨η, hη, hηO⟩ := Metric.isOpen_iff.1 hO x (hAO hx)
      refine hx.2.2.trans_eq (limsup_congr ?_)
      filter_upwards [Ioo_mem_nhdsGT hη] with ρ hρ
      rw [dimensionalDensityQuotient, dimensionalDensityQuotient, univ_inter,
        inter_eq_right.2 ((closedBall_subset_ball hρ.2).trans hηO)]
    have h33 := mul_hausdorffOuterMeasure_le_of_le_dimensionalUpperDensity μ.toOuterMeasure
      hcar (Nat.cast_nonneg n) A O _ hden
    rw [← normalizedHausdorffMeasureReal_toOuterMeasure (Nat.cast_nonneg n),
      HausdorffMeasure.normalizedHausdorffMeasureReal_nat_eq_euclideanHausdorffMeasure,
      Measure.toOuterMeasure_apply] at h33
    exact h33.trans_lt hOε
  have h0 : ((k : ℝ≥0∞) + 1)⁻¹ * (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) A = 0 := by
    by_contra hne
    exact lt_irrefl _ (key _ (pos_iff_ne_zero.2 hne))
  exact (mul_eq_zero.1 h0).resolve_left (ENNReal.inv_ne_zero.2 (by simp))

theorem canonical_tangent_representation :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U), V.hasLocallyBoundedFirstVariation → (∀ᵐ x ∂V.weight, ∃ θ : ℝ≥0∞, HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x θ ∧ 0 < θ) → ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, ({x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'} ⊆ U ∧ NullMeasurableSet {x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'} μHE[n] ∧ CountablyRectifiable n {x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'} ∧ (∀ x ∈ {x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'}, 0 < θ x) ∧ (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → IntegrableOn θ ({x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'} ∩ K) μHE[n]) ∧ ∀ A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))), MeasurableSet A → V.toMeasure A = ∫⁻ x in {x | x ∈ {x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'} ∧ ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin N)), HasWeightedApproximateTangentSpaceAt n {x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'} θ x S.toSubmodule ∧ (x, S) ∈ A}, ENNReal.ofReal (θ x) ∂μHE[n]) ∧ (∀ x ∈ {x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'}, (∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), V.hasTangentPlane x T (θ x)) ∧ HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x (ENNReal.ofReal (θ x))) ∧ ∀ Z ⊆ {x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'}, V.weight Z = 0 → (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) Z = 0 := by
  intro N n U V hV hdens
  have hae : ∀ᵐ x ∂V.weight, ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ),
      V.hasTangentPlane x T θ := by
    by_cases hnN : n ≤ N
    · exact (Allard.isRectifiable_and_ae_hasTangentPlane_of_density_pos N n U V hnN hV hdens).2
    · have hempty : IsEmpty (Grassmannian n (EuclideanSpace ℝ (Fin N))) :=
        ⟨fun S ↦ hnN (S.finrank_eq ▸ (Submodule.finrank_le S.toSubmodule).trans_eq
          (finrank_euclideanSpace_fin))⟩
      have h0 : V.weight = 0 := by
        rw [Varifold.weight, Measure.eq_zero_of_isEmpty V.toMeasure, Measure.map_zero]
      rw [h0, ae_zero]
      exact eventually_bot
  obtain ⟨θ, hθT, hθM⟩ := Rectifiable.measure_eq_lintegral_of_ae_hasTangentPlane N n U V hae
  have hden : ∀ x ∈ {x | x ∈ V.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ),
      V.hasTangentPlane x T θ'}, HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x (ENNReal.ofReal (θ x)) := by
    intro x hx
    obtain ⟨T, hT⟩ := hθT x hx
    exact Rectifiable.hasDensity_of_hasTangentPlane N n U V x T (θ x) hT
  refine ⟨θ, hθM, fun x hx ↦ ⟨hθT x hx, hden x hx⟩, fun Z hZM hZ ↦ ?_⟩
  refine hausdorff_null_of_weight_null N n V.weight U Z V.isOpen_domain
    V.weight_finite_on_compact (hZM.trans hθM.1) hZ fun x hx ↦ ?_
  rw [Filter.Tendsto.limsup_eq (hden x (hZM hx))]
  exact ENNReal.ofReal_pos.2 (hθM.2.2.2.1 x (hZM hx))

private theorem integral_canonical_domination :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (W : Varifold n U), W.isIntegral → W.hasLocallyBoundedFirstVariation → ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, ({x | x ∈ W.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), W.hasTangentPlane x T θ'} ⊆ U ∧ NullMeasurableSet {x | x ∈ W.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), W.hasTangentPlane x T θ'} μHE[n] ∧ CountablyRectifiable n {x | x ∈ W.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), W.hasTangentPlane x T θ'} ∧ (∀ x ∈ {x | x ∈ W.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), W.hasTangentPlane x T θ'}, 0 < θ x) ∧ (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → IntegrableOn θ ({x | x ∈ W.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), W.hasTangentPlane x T θ'} ∩ K) μHE[n]) ∧ ∀ A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))), MeasurableSet A → W.toMeasure A = ∫⁻ x in {x | x ∈ {x | x ∈ W.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), W.hasTangentPlane x T θ'} ∧ ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin N)), HasWeightedApproximateTangentSpaceAt n {x | x ∈ W.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), W.hasTangentPlane x T θ'} θ x S.toSubmodule ∧ (x, S) ∈ A}, ENNReal.ofReal (θ x) ∂μHE[n]) ∧ (∀ x ∈ {x | x ∈ W.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), W.hasTangentPlane x T θ'}, (∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), W.hasTangentPlane x T (θ x)) ∧ HasDimensionalDensityAt W.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x (ENNReal.ofReal (θ x))) ∧ (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) {x | x ∈ {x | x ∈ W.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), W.hasTangentPlane x T θ'} ∧ ¬ ∃ m : ℕ, 1 ≤ m ∧ θ x = m} = 0 ∧ ∀ (K : Set (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → ℝ≥0∞), IsCompact K → K ⊆ U → Measurable u → (∀ x, x ∉ K → u x = 0) → ∫⁻ x, u x ∂W.weight ≤ ∫⁻ x in {x | x ∈ W.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), W.hasTangentPlane x T θ'} ∩ K, u x * ENNReal.ofReal (θ x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
  intro N n U W hint hlbfv
  have hdens := integral_density_integer N n U W hint
  have hpos : ∀ᵐ x ∂W.weight, ∃ θ : ℝ≥0∞, HasDimensionalDensityAt W.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x θ ∧ 0 < θ := by
    filter_upwards [hdens] with x hx
    obtain ⟨k, hk1, hk⟩ := hx
    exact ⟨k, hk, by exact_mod_cast hk1⟩
  obtain ⟨θ, hvarOf, htan, hnull⟩ := canonical_tangent_representation N n U W hlbfv hpos
  refine ⟨θ, hvarOf, htan, ?_, ?_⟩
  · apply hnull
    · intro x hx; exact hx.1
    · apply measure_eq_zero_iff_ae_notMem.2
      filter_upwards [hdens] with x hx hxZ
      obtain ⟨k, hk1, hk⟩ := hx
      obtain ⟨hxM, hnot⟩ := hxZ
      have hθx := (htan x hxM).2
      have heq : ENNReal.ofReal (θ x) = (k : ℝ≥0∞) := tendsto_nhds_unique hθx hk
      have hθpos : 0 < θ x := hvarOf.2.2.2.1 x hxM
      apply hnot
      refine ⟨k, hk1, ?_⟩
      have := congrArg ENNReal.toReal heq
      rwa [ENNReal.toReal_ofReal hθpos.le, ENNReal.toReal_natCast] at this
  · intro K u hK hKU hu huK
    have hθint := hvarOf.2.2.2.2.1 K hK hKU
    have hθae : AEMeasurable (fun x => ENNReal.ofReal (θ x))
        ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict
          ({x | x ∈ W.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ),
            W.hasTangentPlane x T θ'} ∩ K)) :=
      hθint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
    have hle : W.weight.restrict K ≤ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict
        ({x | x ∈ W.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ),
          W.hasTangentPlane x T θ'} ∩ K)).withDensity (fun x => ENNReal.ofReal (θ x)) := by
      refine Measure.le_iff.2 (fun B hB => ?_)
      rw [Measure.restrict_apply hB, withDensity_apply _ hB, Measure.restrict_restrict hB,
        Varifold.weight_apply W (hB.inter hKmeas),
        hvarOf.2.2.2.2.2 _ ((hB.inter hKmeas).prod MeasurableSet.univ)]
      apply lintegral_mono_set
      intro x hx
      obtain ⟨hxM, S, _, hxS⟩ := hx
      exact ⟨hxS.1.1, hxM, hxS.1.2⟩
    have hsupp : Function.support u ⊆ K := by
      intro x hx
      by_contra hxK
      exact hx (huK x hxK)
    calc ∫⁻ x, u x ∂W.weight = ∫⁻ x in K, u x ∂W.weight :=
          (setLIntegral_eq_of_support_subset hsupp).symm
      _ ≤ ∫⁻ x, u x ∂(((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict
          ({x | x ∈ W.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ),
            W.hasTangentPlane x T θ'} ∩ K)).withDensity (fun x => ENNReal.ofReal (θ x))) :=
          lintegral_mono' hle le_rfl
      _ = ∫⁻ x in {x | x ∈ W.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ),
            W.hasTangentPlane x T θ'} ∩ K, ENNReal.ofReal (θ x) * u x
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) :=
          lintegral_withDensity_eq_lintegral_mul₀ hθae hu.aemeasurable
      _ = _ := by simp_rw [mul_comm]

private theorem eventually_weight_lt_of_isCompact :
    ∀ (N n : ℕ) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ₀ : ℝ) (W : ℕ → Varifold n (ball (0 : EuclideanSpace ℝ (Fin N)) 5)), 0 < θ₀ → (∀ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), tsupport f ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 5 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) → Tendsto (fun k ↦ ∫ z, f z ∂(W k).toMeasure) atTop (𝓝 (θ₀ * ∫ z, f z ∂(planeVarifoldMeasure P)))) → ∀ (K O : Set (EuclideanSpace ℝ (Fin N))) (c : ℝ≥0∞), IsCompact K → IsOpen O → K ⊆ O → O ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 5 → ENNReal.ofReal θ₀ * (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ((P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ O) < c → ∀ᶠ k in atTop, (W k).weight K < c := by
  intro N n P θ₀ W hθ₀ hconv K O c hK hO hKO hO5 hc
  obtain ⟨g, hgK, hgc, hgO, hg01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hO hKO
  set A := (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ((P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ O)
  have hA : A ≠ ∞ := by
    intro hAtop
    rw [hAtop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hθ₀).ne'] at hc
    exact not_top_lt hc
  set I := ∫ x in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))
  have hlim : Tendsto (fun k ↦ ∫ x, g x ∂(W k).weight) atTop (𝓝 (θ₀ * I)) :=
    tendsto_weight_integral N n P θ₀ W hconv g g.continuous hgc
      (hgO.trans hO5)
  have hOA : ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N)))) O = A := by
    rw [Measure.restrict_apply hO.measurableSet, inter_comm]
  have hgO1 : ∀ x, g x ≤ O.indicator 1 x := by
    intro x
    by_cases hx : x ∈ O
    · rw [indicator_of_mem hx]
      exact (hg01 x).2
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgO h)]
  have hIA : I ≤ A.toReal :=
    calc I ≤ ∫ x in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), O.indicator 1 x
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) :=
          integral_mono_of_nonneg (Eventually.of_forall fun x ↦ (hg01 x).1)
            ((integrable_indicator_iff hO.measurableSet).2 (integrableOn_const (hOA ▸ hA)))
            (Eventually.of_forall hgO1)
      _ = A.toReal := by rw [integral_indicator_one hO.measurableSet, Measure.real, hOA]
  have hIc : ENNReal.ofReal (θ₀ * I) < c :=
    calc ENNReal.ofReal (θ₀ * I) ≤ ENNReal.ofReal (θ₀ * A.toReal) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hIA hθ₀.le)
      _ = ENNReal.ofReal θ₀ * A := by rw [ENNReal.ofReal_mul hθ₀.le, ENNReal.ofReal_toReal hA]
      _ < c := hc
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal (∫ x, g x ∂(W k).weight) < c :=
    ((ENNReal.continuous_ofReal.tendsto _).comp hlim).eventually_lt_const hIc
  have hKg : ∀ k, (W k).weight K ≤ ENNReal.ofReal (∫ x, g x ∂(W k).weight) := by
    intro k
    have hint : Integrable g (W k).weight :=
      (integrableOn_iff_integrable_of_support_subset (subset_tsupport g)).1
        (Measure.integrableOn_of_bounded ((W k).weight_finite_on_compact _ hgc (hgO.trans hO5))
          g.continuous.aestronglyMeasurable (M := 1)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hg01 x).1]
            exact (hg01 x).2))
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x ↦ (hg01 x).1),
      ← lintegral_indicator_one (μ := (W k).weight) hK.measurableSet]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, hgK hx]
      simp
    · rw [indicator_of_notMem hx]
      exact zero_le
  exact hev.mono fun k hk ↦ (hKg k).trans_lt hk

private theorem eventually_weight_closedBall_le :
    ∀ (N n : ℕ) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ₀ : ℝ) (W : ℕ → Varifold n (ball (0 : EuclideanSpace ℝ (Fin N)) 5)), 0 < θ₀ → (∀ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), tsupport f ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 5 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) → Tendsto (fun k ↦ ∫ z, f z ∂(W k).toMeasure) atTop (𝓝 (θ₀ * ∫ z, f z ∂(planeVarifoldMeasure P)))) → ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ a ∈ (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), ‖a‖ ≤ 1 → (W k).weight (closedBall a 1) ≤ ENNReal.ofReal ((θ₀ + η) * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal) := by
  intro N n P θ₀ W hθ₀ hconv η hη
  have hωne : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := by
    exact realUnitBallVolume_ne_top _ _
  have hωpos : 0 < (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal := by
    refine ENNReal.toReal_pos ?_ hωne
    exact (realUnitBallVolume_pos (Nat.cast_nonneg n)).ne'
  set ω := (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal with hω
  have hωeq : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) = ENNReal.ofReal ω := (ENNReal.ofReal_toReal hωne).symm
  obtain ⟨η', hη'0, hη'1, hη'b⟩ :
      ∃ η' : ℝ, 0 < η' ∧ η' < 1 ∧ θ₀ * (1 + 2 * η') ^ n < θ₀ + η := by
    have hcont : Continuous fun s : ℝ ↦ θ₀ * (1 + 2 * s) ^ n := by fun_prop
    have h0 : θ₀ * (1 + 2 * 0) ^ n < θ₀ + η := by simpa using hη
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), θ₀ * (1 + 2 * s) ^ n < θ₀ + η :=
      (tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)).eventually (gt_mem_nhds h0)
    obtain ⟨s, hs, hs01⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨s, hs01.1, hs01.2, hs⟩
  have hD : IsCompact ((P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 1) :=
    (isCompact_closedBall 0 1).inter_left (Submodule.closed_of_finiteDimensional _)
  obtain ⟨t, htD, htfin, hcover⟩ := finite_cover_balls_of_compact hD hη'0
  have hl : ∀ al ∈ t, ∀ᶠ k in atTop,
      (W k).weight (closedBall al (1 + η')) < ENNReal.ofReal ((θ₀ + η) * ω) := by
    intro al hal
    obtain ⟨halP, hal1⟩ := htD hal
    rw [mem_closedBall, dist_zero_right] at hal1
    have hO5 : ball al (1 + 2 * η') ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 5 := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball, dist_zero_right]
      calc ‖z‖ = ‖(z - al) + al‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - al‖ + ‖al‖ := norm_add_le _ _
        _ < 5 := by linarith
    have hmass : ENNReal.ofReal θ₀ * (μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))
        ((P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ ball al (1 + 2 * η')) <
          ENNReal.ofReal ((θ₀ + η) * ω) := by
      rw [(plane_measure_ball N n P al (1 + 2 * η') halP (by linarith)).2,
        hωeq, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul hωpos.le,
        ← ENNReal.ofReal_mul hθ₀.le, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      calc θ₀ * (ω * (1 + 2 * η') ^ n) = θ₀ * (1 + 2 * η') ^ n * ω := by ring
        _ < (θ₀ + η) * ω := mul_lt_mul_of_pos_right hη'b hωpos
    exact eventually_weight_lt_of_isCompact N n P θ₀ W hθ₀ hconv _ _ _
      (isCompact_closedBall _ _) isOpen_ball (closedBall_subset_ball (by linarith)) hO5 hmass
  filter_upwards [(eventually_all_finite htfin).2 hl] with k hk a ha ha1
  obtain ⟨al, hal, hadist⟩ :=
    mem_iUnion₂.1 (hcover ⟨ha, by rwa [mem_closedBall, dist_zero_right]⟩)
  rw [mem_ball] at hadist
  exact (measure_mono (closedBall_subset_closedBall' (by linarith))).trans (hk al hal).le

private theorem eventually_tilt_excess_lt :
    ∀ (N n : ℕ) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ₀ : ℝ) (W : ℕ → Varifold n (ball (0 : EuclideanSpace ℝ (Fin N)) 5)), (∀ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), tsupport f ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 5 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) → Tendsto (fun k ↦ ∫ z, f z ∂(W k).toMeasure) atTop (𝓝 (θ₀ * ∫ z, f z ∂(planeVarifoldMeasure P)))) → ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, (∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin N)) 3 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖ ∂(W k).toMeasure) < ENNReal.ofReal η := by
  intro N n P θ₀ W hconv η hη
  set χ : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ max 0 (min 1 (4 - ‖z‖))
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hχ_nonneg : ∀ z, 0 ≤ χ z := fun z ↦ le_max_left _ _
  have hχ_one : ∀ z, ‖z‖ ≤ 3 → χ z = 1 := by
    intro z hz
    change max 0 (min 1 (4 - ‖z‖)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ_supp : tsupport χ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) 4 := by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    exact hz (max_eq_left ((min_le_right _ _).trans (by linarith [not_le.1 h])))
  have hχ_cs : HasCompactSupport χ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 4).of_isClosed_subset (isClosed_tsupport χ) hχ_supp
  obtain ⟨f, hf, hf_supp⟩ := exists_tilt_cutoff N n P χ hχ_cont hχ_cs
  have hf_supp4 : tsupport f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) 4 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) :=
    hf_supp.trans (prod_mono hχ_supp subset_rfl)
  have hf_supp5 : tsupport f ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 5 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) :=
    hf_supp4.trans (prod_mono (closedBall_subset_ball (by norm_num)) subset_rfl)
  have hplane : ∫ z, f z ∂(planeVarifoldMeasure P) = 0 := by
    rw [planeVarifoldMeasure, integral_map measurable_prodMk_right.aemeasurable
      (map_continuous f).aestronglyMeasurable]
    simp [hf]
  have hlim : Tendsto (fun k ↦ ENNReal.ofReal (∫ z, f z ∂(W k).toMeasure)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hconv f hf_supp5)
    rwa [hplane, mul_zero, ENNReal.ofReal_zero] at this
  filter_upwards [hlim.eventually_lt_const (ENNReal.ofReal_pos.2 hη)] with k hk
  refine lt_of_le_of_lt ?_ hk
  have hf_nonneg : ∀ z, 0 ≤ f z := fun ⟨z, S⟩ ↦ by
    rw [hf]
    exact mul_nonneg (hχ_nonneg z) (norm_nonneg _)
  obtain ⟨C, hC⟩ := (map_continuous f).norm.bddAbove_range_of_hasCompactSupport
    f.hasCompactSupport.norm
  have hf_int : Integrable f (W k).toMeasure := by
    refine (integrableOn_iff_integrable_of_support_subset
      ((subset_tsupport f).trans hf_supp4)).1 ?_
    exact Measure.integrableOn_of_bounded (M := C)
      ((W k).finite_on_compact _ (isCompact_closedBall 0 4) (closedBall_subset_ball (by norm_num)))
      (map_continuous f).aestronglyMeasurable (ae_of_all _ fun z ↦ hC ⟨z, rfl⟩)
  rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg)]
  calc ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin N)) 3 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
        ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖
          ∂(W k).toMeasure
      = ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin N)) 3 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
          ENNReal.ofReal (f z) ∂(W k).toMeasure := by
        refine setLIntegral_congr_fun (measurableSet_ball.prod MeasurableSet.univ) ?_
        rintro ⟨z, S⟩ ⟨hz, -⟩
        dsimp only
        rw [hf, hχ_one z (mem_ball_zero_iff.1 hz).le, one_mul]
    _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂(W k).toMeasure := setLIntegral_le_lintegral _ _

private theorem tangent_tilt_le :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (W : Varifold n U) (P T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (y : EuclideanSpace ℝ (Fin N)) (θ ε : ℝ), W.hasTangentPlane y T θ → 1 ≤ θ → 0 ≤ ε → (∀ ρ : ℝ, 0 < ρ → ρ < 1 → (∫⁻ z in closedBall y ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖ ∂W.toMeasure) ≤ ENNReal.ofReal (ε * ρ ^ n)) → ∀ v : EuclideanSpace ℝ (Fin N), ‖T.starProjection v - P.starProjection v‖ ≤ ε / (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * ‖v‖ := by
  intro N n U W P T y θ ε hT hθ1 hε htilt v
  have hωne : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := by
    exact realUnitBallVolume_ne_top _ _
  have hωpos : 0 < (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal := by
    exact ENNReal.toReal_pos (realUnitBallVolume_pos (Nat.cast_nonneg n)).ne' (realUnitBallVolume_ne_top _ _)
  set ω := (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal
  set t : Grassmannian n (EuclideanSpace ℝ (Fin N)) → ℝ := fun S ↦ ‖S.starProjection - P.starProjection‖
  have ht0 : ∀ S, 0 ≤ t S := fun S ↦ norm_nonneg _
  have h0T : (0 : EuclideanSpace ℝ (Fin N)) ∈ T.toSubmodule := T.toSubmodule.zero_mem
  have hTmeas : MeasurableSet (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) :=
    (Submodule.closed_of_finiteDimensional _).measurableSet
  have hκ : ∀ κ : ℝ, 0 < κ → κ < 1 → t T * (ω * κ ^ n) ≤ ε := by
    intro κ hκ0 hκ1
    set χ : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ max 0 (min 1 ((1 - ‖z‖) / (1 - κ))) with hχdef
    have hκ' : 0 < 1 - κ := by linarith
    have hχcont : Continuous χ := by
      simp only [hχdef]
      fun_prop
    have hχ0 : ∀ z, 0 ≤ χ z := fun z ↦ le_max_left _ _
    have hχ1 : ∀ z, χ z ≤ 1 := fun z ↦ max_le zero_le_one (min_le_left _ _)
    have hχzero : ∀ z, 1 ≤ ‖z‖ → χ z = 0 := by
      intro z hz
      simp only [hχdef]
      apply max_eq_left
      refine (min_le_right _ _).trans ?_
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hκ'.le
    have hχone : ∀ z, ‖z‖ ≤ κ → χ z = 1 := by
      intro z hz
      simp only [hχdef]
      rw [min_eq_left, max_eq_right zero_le_one]
      rw [le_div_iff₀ hκ']
      linarith
    have hχcs : HasCompactSupport χ :=
      HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz ↦ by
        apply hχzero
        rw [mem_closedBall, dist_zero_right, not_le] at hz
        exact hz.le
    obtain ⟨f, hf, -⟩ := exists_tilt_cutoff N n P χ hχcont hχcs
    have hbound : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∫ z, f z ∂(ENNReal.ofReal (ρ⁻¹ ^ n) •
        W.toMeasure.map (rescalePointMap (n := n) y ρ)) ≤ ε := by
      intro ρ hρ0 hρ1
      unfold rescalePointMap
      rw [integral_smul_measure, integral_map (μ := W.toMeasure)
        (φ := fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ (ρ⁻¹ • (z.1 - y), z.2)) (by fun_prop)
        (map_continuous f).aestronglyMeasurable]
      set h : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) → ℝ := fun z ↦ f (ρ⁻¹ • (z.1 - y), z.2) with hhdef
      have hh0 : ∀ z, 0 ≤ h z := by
        intro z
        simp only [hhdef, hf]
        exact mul_nonneg (hχ0 _) (ht0 _)
      have hhle : ∀ z, ENNReal.ofReal (h z) ≤
          (closedBall y ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))).indicator
            (fun z ↦ ENNReal.ofReal (t z.2)) z := by
        intro z
        by_cases hz : z ∈ closedBall y ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))
        · rw [indicator_of_mem hz]
          apply ENNReal.ofReal_le_ofReal
          simp only [hhdef, hf]
          exact mul_le_of_le_one_left (ht0 _) (hχ1 _)
        · rw [indicator_of_notMem hz]
          have hzy : ρ < ‖z.1 - y‖ := by
            simp only [mem_prod, mem_closedBall, mem_univ, and_true, not_le, dist_eq_norm] at hz
            exact hz
          have hχz : χ (ρ⁻¹ • (z.1 - y)) = 0 := by
            apply hχzero
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ0, inv_mul_eq_div,
              le_div_iff₀ hρ0, one_mul]
            exact hzy.le
          simp only [hhdef, hf, hχz, zero_mul, ENNReal.ofReal_zero, le_refl]
      have hlint : ∫⁻ z, ENNReal.ofReal (h z) ∂W.toMeasure ≤ ENNReal.ofReal (ε * ρ ^ n) := by
        calc ∫⁻ z, ENNReal.ofReal (h z) ∂W.toMeasure
            ≤ ∫⁻ z, (closedBall y ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))).indicator
                (fun z ↦ ENNReal.ofReal (t z.2)) z ∂W.toMeasure := lintegral_mono hhle
          _ = ∫⁻ z in closedBall y ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
                ENNReal.ofReal (t z.2) ∂W.toMeasure :=
              lintegral_indicator (measurableSet_closedBall.prod MeasurableSet.univ) _
          _ ≤ ENNReal.ofReal (ε * ρ ^ n) := htilt ρ hρ0 hρ1
      have hhcont : Continuous h := f.continuous.comp (by fun_prop)
      have hint_eq : ∫ z, h z ∂W.toMeasure = (∫⁻ z, ENNReal.ofReal (h z) ∂W.toMeasure).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hh0) hhcont.aestronglyMeasurable
      have hint_le : ∫ z, h z ∂W.toMeasure ≤ ε * ρ ^ n := by
        rw [hint_eq]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      calc ρ⁻¹ ^ n * ∫ z, h z ∂W.toMeasure ≤ ρ⁻¹ ^ n * (ε * ρ ^ n) := by gcongr
        _ = ε := by
          have hρn : ρ ^ n ≠ 0 := pow_ne_zero n hρ0.ne'
          rw [inv_pow, mul_comm ε, ← mul_assoc, inv_mul_cancel₀ hρn, one_mul]
    have hle : θ * ∫ z, f z ∂(planeVarifoldMeasure T) ≤ ε := by
      apply le_of_tendsto ((hasTangentPlane_iff.1 hT).2.2 f)
      filter_upwards [Ioo_mem_nhdsGT one_pos] with ρ hρ
      exact hbound ρ hρ.1 hρ.2
    have hplane : ∫ z, f z ∂(planeVarifoldMeasure T) =
        t T * ∫ z in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), χ z ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
      unfold planeVarifoldMeasure
      rw [integral_map
        (μ := (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))))
        (φ := fun z : EuclideanSpace ℝ (Fin N) ↦ (z, T)) (by fun_prop) (map_continuous f).aestronglyMeasurable]
      simp only [hf]
      rw [integral_mul_const, mul_comm]
    have hballfin : (μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))
        ((T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 1) ≠ ∞ := by
      rw [(plane_measure_ball N n T 0 1 h0T one_pos).1]
      exact ENNReal.mul_ne_top hωne (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    have hχle_ind : ∀ z, χ z ≤ (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).indicator 1 z := by
      intro z
      by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
      · rw [indicator_of_mem hz]
        exact hχ1 z
      · rw [indicator_of_notMem hz]
        rw [mem_closedBall, dist_zero_right, not_le] at hz
        rw [hχzero z hz.le]
    have hχint : IntegrableOn χ (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) μHE[n] := by
      have hfin : ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))))
          (closedBall 0 1) ≠ ∞ := by
        rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
        exact hballfin
      refine Integrable.mono' (g := (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).indicator 1) ?_
        hχcont.aestronglyMeasurable ?_
      · exact (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hfin)
      · exact Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 z)]
          exact hχle_ind z
    have hχlow : ω * κ ^ n ≤
        ∫ z in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), χ z ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
      have hle' : ∀ z, (closedBall (0 : EuclideanSpace ℝ (Fin N)) κ).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) z
          ≤ χ z := by
        intro z
        by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) κ
        · rw [indicator_of_mem hz, hχone z (by simpa [mem_closedBall, dist_zero_right] using hz)]
          rfl
        · rw [indicator_of_notMem hz]
          exact hχ0 z
      have h1 : ∫ z in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) κ).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) z
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ≤
          ∫ z in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), χ z ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun z ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) z)
          hχint (Eventually.of_forall hle')
      have h2 : ∫ z in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) κ).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) z
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) = ω * κ ^ n := by
        rw [integral_indicator_one measurableSet_closedBall, Measure.real,
          Measure.restrict_apply measurableSet_closedBall, inter_comm,
          (plane_measure_ball N n T 0 κ h0T hκ0).1,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hκ0.le]
      linarith
    rw [hplane] at hle
    have hint0 : 0 ≤ ∫ z in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), χ z
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) :=
      setIntegral_nonneg hTmeas fun z _ ↦ hχ0 z
    have hA : t T * (ω * κ ^ n) ≤ t T *
        ∫ z in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), χ z ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) :=
      mul_le_mul_of_nonneg_left hχlow (ht0 T)
    have hB : t T * ∫ z in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), χ z ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))
        ≤ θ * (t T * ∫ z in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), χ z
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))) :=
      le_mul_of_one_le_left (mul_nonneg (ht0 T) hint0) hθ1
    linarith
  have hmain : t T * ω ≤ ε := by
    have hc : Continuous fun κ : ℝ ↦ t T * (ω * κ ^ n) := by fun_prop
    have hlim : Tendsto (fun κ : ℝ ↦ t T * (ω * κ ^ n)) (𝓝[<] 1) (𝓝 (t T * ω)) := by
      have := hc.tendsto 1
      simp only [one_pow, mul_one] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT one_pos] with κ hκ'
    exact hκ κ hκ'.1 hκ'.2
  have hop : T.starProjection v - P.starProjection v =
      ((T.starProjection - P.starProjection)) v := by
    simp [Grassmannian.starProjection]
  rw [hop]
  calc ‖((T.starProjection - P.starProjection)) v‖
      ≤ t T * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ε / ω * ‖v‖ := by
        gcongr
        rw [le_div_iff₀ hωpos]
        exact hmain

private theorem besicovitch_cover_measure_le :
    ∀ N : ℕ, ∃ C : ℕ, ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin N))) (A O : Set (EuclideanSpace ℝ (Fin N))) (R : ℝ)
      (t : ℝ≥0∞), (∀ x ∈ A, ∃ σ : ℝ, 0 < σ ∧ σ ≤ R ∧ closedBall x σ ⊆ O ∧
        μ (closedBall x σ) ≤ t * ν (closedBall x σ)) →
      μ A ≤ (C : ℝ≥0∞) * t * ν O := by
  intro N
  obtain ⟨C, τ, hτ, hC⟩ := HasBesicovitchCovering.no_satelliteConfig (α := EuclideanSpace ℝ (Fin N))
  refine ⟨C, fun μ ν A O R t h ↦ ?_⟩
  choose σ hσ0 hσR hσO hσ using h
  obtain ⟨s, hdisj, hcov⟩ := Besicovitch.exist_disjoint_covering_families hτ hC
    { c := ((↑) : A → EuclideanSpace ℝ (Fin N)), r := fun x ↦ σ x x.2, rpos := fun x ↦ hσ0 x x.2,
      r_bound := R, r_le := fun x ↦ hσR x x.2 }
  set B : A → Set (EuclideanSpace ℝ (Fin N)) := fun x ↦ closedBall (x : EuclideanSpace ℝ (Fin N)) (σ x x.2)
  have hdisj' : ∀ i, (s i).PairwiseDisjoint B := hdisj
  have hcov' : A ⊆ ⋃ i, ⋃ x ∈ s i, B x := fun y hy ↦ by
    have hy' := hcov ⟨⟨y, hy⟩, rfl⟩
    simp only [mem_iUnion] at hy' ⊢
    obtain ⟨i, x, hx, hyx⟩ := hy'
    exact ⟨i, x, hx, ball_subset_closedBall hyx⟩
  have hcount : ∀ i, (s i).Countable := fun i ↦
    (hdisj' i).countable_of_nonempty_interior fun x _ ↦
      ⟨x, ball_subset_interior_closedBall (mem_ball_self (hσ0 x x.2))⟩
  have hsub : ∀ x : A, B x ⊆ O := fun x ↦ hσO x x.2
  calc μ A ≤ μ (⋃ i, ⋃ x ∈ s i, B x) := measure_mono hcov'
    _ ≤ ∑ i, μ (⋃ x ∈ s i, B x) := measure_iUnion_fintype_le μ _
    _ ≤ ∑ i, ∑' x : s i, μ (B x) :=
        Finset.sum_le_sum fun i _ ↦ measure_biUnion_le μ (hcount i) B
    _ ≤ ∑ i, ∑' x : s i, t * ν (B x) :=
        Finset.sum_le_sum fun i _ ↦ ENNReal.tsum_le_tsum fun x ↦ hσ _ x.1.2
    _ = ∑ i, t * ν (⋃ x ∈ s i, B x) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ENNReal.tsum_mul_left,
          measure_biUnion (hcount i) (hdisj' i) fun x _ ↦ measurableSet_closedBall]
    _ ≤ ∑ _i : Fin C, t * ν O :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_right (measure_mono (iUnion₂_subset fun x _ ↦ hsub x)) t
    _ = (C : ℝ≥0∞) * t * ν O := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private theorem exists_marginal_measure :
    ∀ (N n : ℕ) (m : Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))))
      (g : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) → ℝ≥0∞), ∃ τ : Measure (EuclideanSpace ℝ (Fin N)),
      ∀ A : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet A →
        τ A = ∫⁻ z in A ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), g z ∂m := by
  intro N n m g
  refine ⟨(m.withDensity g).map Prod.fst, fun A hA ↦ ?_⟩
  rw [Measure.map_apply measurable_fst hA, ← prod_univ,
    withDensity_apply g (hA.prod MeasurableSet.univ)]

private theorem bad_set_measure_le :
    ∀ (N n : ℕ) (Λ : ℝ), 1 ≤ Λ → ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (U : Set (EuclideanSpace ℝ (Fin N))) (W : Varifold n U) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))), ball (0 : EuclideanSpace ℝ (Fin N)) 3 ⊆ U → ∀ hW : W.hasLocallyBoundedFirstVariation, W.weight (ball (0 : EuclideanSpace ℝ (Fin N)) 3) ≤ ENNReal.ofReal Λ → W.totalVariationMeasure hW (ball (0 : EuclideanSpace ℝ (Fin N)) 3) < ENNReal.ofReal (ε ^ 2) → (∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin N)) 3 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖ ∂W.toMeasure) < ENNReal.ofReal (ε ^ 2) → W.weight {y | y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 ∧ y ∈ W.weight.support ∧ ¬ ((∀ ρ : ℝ, 0 < ρ → ρ < 1 → W.totalVariationMeasure hW (closedBall y ρ) ≤ ENNReal.ofReal ε * W.weight (closedBall y ρ)) ∧ (∀ ρ : ℝ, 0 < ρ → ρ < 1 → (∫⁻ z in closedBall y ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖ ∂W.toMeasure) ≤ ENNReal.ofReal (ε * ρ ^ n)))} ≤ ENNReal.ofReal (c₀ * ε) := by
  intro N n Λ hΛ
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  obtain ⟨C, hC⟩ := besicovitch_cover_measure_le N
  refine ⟨C * (Real.exp 1 * Λ + 1), by positivity, ?_⟩
  intro ε hε0 hε1 U W P hU hW hμ hδ hT
  obtain ⟨τ, hτ⟩ := exists_marginal_measure N n W.toMeasure fun z ↦
    ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖
  obtain ⟨ν, hν⟩ : ∃ ν : Measure (EuclideanSpace ℝ (Fin N)), ∀ A, ν A =
      ENNReal.ofReal (1 / ε) * W.totalVariationMeasure hW A + ENNReal.ofReal (Real.exp 1 * Λ / ε) * τ A :=
    ⟨ENNReal.ofReal (1 / ε) • W.totalVariationMeasure hW + ENNReal.ofReal (Real.exp 1 * Λ / ε) • τ,
      fun A ↦ by rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
        smul_eq_mul]⟩
  refine le_trans (hC W.weight ν _ (ball 0 3) 1 1 ?_) ?_
  · rintro y ⟨hy, -, hbad⟩
    have hy2 : dist y 0 ≤ 2 := mem_closedBall.mp hy
    have hsub : ∀ ρ : ℝ, ρ < 1 → closedBall y ρ ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 3 := fun ρ hρ ↦
      closedBall_subset_ball' (by linarith)
    by_cases h1 : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        W.totalVariationMeasure hW (closedBall y ρ) ≤ ENNReal.ofReal ε * W.weight (closedBall y ρ)
    · have h2 := not_and.mp hbad h1
      push Not at h2
      obtain ⟨ρ, hρ0, hρ1, hlt⟩ := h2
      have hb1 : ball y 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 3 := ball_subset_ball' (by linarith)
      have hgood := (good_point_monotonicity N n U W y ε Λ hW
        (hb1.trans hU) hε0.le ((measure_mono hb1).trans hμ) h1).2.2 ρ hρ0 hρ1
      refine ⟨ρ, hρ0, hρ1.le, hsub ρ hρ1, ?_⟩
      rw [one_mul, hν]
      calc W.weight (closedBall y ρ) ≤ ENNReal.ofReal (Real.exp ε * Λ * ρ ^ n) := hgood
        _ ≤ ENNReal.ofReal (Real.exp 1 * Λ / ε * (ε * ρ ^ n)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← mul_assoc, div_mul_cancel₀ _ hε0.ne']
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε1) hΛ0) (pow_nonneg hρ0.le n)
        _ = ENNReal.ofReal (Real.exp 1 * Λ / ε) * ENNReal.ofReal (ε * ρ ^ n) :=
            ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal (Real.exp 1 * Λ / ε) * τ (closedBall y ρ) := by
            rw [hτ _ measurableSet_closedBall]
            exact mul_le_mul_right hlt.le _
        _ ≤ _ := le_add_self
    · push Not at h1
      obtain ⟨ρ, hρ0, hρ1, hlt⟩ := h1
      refine ⟨ρ, hρ0, hρ1.le, hsub ρ hρ1, ?_⟩
      rw [one_mul, hν]
      calc W.weight (closedBall y ρ)
          = ENNReal.ofReal (1 / ε) * (ENNReal.ofReal ε * W.weight (closedBall y ρ)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hε0.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (1 / ε) * W.totalVariationMeasure hW (closedBall y ρ) :=
            mul_le_mul_right hlt.le _
        _ ≤ _ := le_self_add
  · have hτ3 : τ (ball (0 : EuclideanSpace ℝ (Fin N)) 3) ≤ ENNReal.ofReal (ε ^ 2) :=
      (hτ _ measurableSet_ball).trans_le hT.le
    rw [mul_one, hν]
    calc (C : ℝ≥0∞) * (ENNReal.ofReal (1 / ε) * W.totalVariationMeasure hW (ball (0 : EuclideanSpace ℝ (Fin N)) 3) +
          ENNReal.ofReal (Real.exp 1 * Λ / ε) * τ (ball (0 : EuclideanSpace ℝ (Fin N)) 3))
        ≤ C * (ENNReal.ofReal (1 / ε) * ENNReal.ofReal (ε ^ 2) +
          ENNReal.ofReal (Real.exp 1 * Λ / ε) * ENNReal.ofReal (ε ^ 2)) :=
          mul_le_mul_right (add_le_add (mul_le_mul_right hδ.le _) (mul_le_mul_right hτ3 _)) _
      _ = ENNReal.ofReal (C * (Real.exp 1 * Λ + 1) * ε) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          field_simp
          ring

theorem integrality_lemma :
    ∀ (N n : ℕ) (Λ : ℝ), 1 ≤ Λ → ∃ δbar c₀ : ℝ, 0 < δbar ∧ 0 ≤ c₀ ∧ ∀ δ ε : ℝ, 0 < δ → δ ≤ δbar → 0 < ε → ε ≤ δ ^ 4 → ∀ (U : Set (EuclideanSpace ℝ (Fin N))) (W : Varifold n U) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))), ball (0 : EuclideanSpace ℝ (Fin N)) 3 ⊆ U → ∀ hW : W.hasLocallyBoundedFirstVariation, W.weight (ball (0 : EuclideanSpace ℝ (Fin N)) 3) ≤ ENNReal.ofReal Λ → W.totalVariationMeasure hW (ball (0 : EuclideanSpace ℝ (Fin N)) 3) < ENNReal.ofReal (ε ^ 2) → (∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin N)) 3 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖ ∂W.toMeasure) < ENNReal.ofReal (ε ^ 2) → W.weight {y | y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 ∧ y ∈ W.weight.support ∧ ¬ ((∀ ρ : ℝ, 0 < ρ → ρ < 1 → W.totalVariationMeasure hW (closedBall y ρ) ≤ ENNReal.ofReal ε * W.weight (closedBall y ρ)) ∧ (∀ ρ : ℝ, 0 < ρ → ρ < 1 → (∫⁻ z in closedBall y ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖ ∂W.toMeasure) ≤ ENNReal.ofReal (ε * ρ ^ n)))} ≤ ENNReal.ofReal (c₀ * ε) ∧ ∀ (x : EuclideanSpace ℝ (Fin N)) (s : Finset (EuclideanSpace ℝ (Fin N))) (Θ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞), x ∈ P.toSubmodule → ‖x‖ < 1 → (∀ y ∈ s, P.starProjection y = x ∧ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 ∧ y ∈ W.weight.support ∧ (∀ ρ : ℝ, 0 < ρ → ρ < 1 → W.totalVariationMeasure hW (closedBall y ρ) ≤ ENNReal.ofReal ε * W.weight (closedBall y ρ)) ∧ (∀ ρ : ℝ, 0 < ρ → ρ < 1 → (∫⁻ z in closedBall y ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖ ∂W.toMeasure) ≤ ENNReal.ofReal (ε * ρ ^ n)) ∧ ‖y - P.starProjection y‖ < ε ∧ HasDimensionalDensityAt W.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y (Θ y) ∧ 1 ≤ Θ y) → ∑ y ∈ s, Θ y ≤ ENNReal.ofReal (1 + δ) * W.weight (closedBall x 1) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) + ENNReal.ofReal δ := by
  intro N n Λ hΛ
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  obtain ⟨c₀, hc₀, hbad⟩ := bad_set_measure_le N n Λ hΛ
  have hω0 : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 :=
    (realUnitBallVolume_pos (Nat.cast_nonneg n)).ne'
  have hωtop : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := realUnitBallVolume_ne_top _ _
  obtain ⟨ω, hω_def⟩ : ∃ ω, (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal = ω := ⟨_, rfl⟩
  have hω : 0 < ω := hω_def ▸ ENNReal.toReal_pos hω0 hωtop
  have hωW : ENNReal.ofReal ω = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := hω_def ▸ ENNReal.ofReal_toReal hωtop
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ⌈3 / 2 * Λ / ω⌉₊ + 1 = m₀ := ⟨_, rfl⟩
  obtain ⟨δ', hδ'0, hfib⟩ := fibre_density_sum_bound N n Λ hΛ m₀
  refine ⟨min δ' (1 / 2), c₀, lt_min hδ'0 (by norm_num), hc₀, ?_⟩
  intro δ ε hδ0 hδle hε0 hεδ U W P hU hW hWΛ hvar htilt
  have hδ' : δ ≤ δ' := hδle.trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 / 2 := hδle.trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := hεδ.trans (pow_le_one₀ hδ0.le (by linarith))
  refine ⟨hbad ε hε0 hε1 U W P hU hW hWΛ hvar htilt, ?_⟩
  intro x s Θ _ hx hs
  have hsub : ∀ t ⊆ s, t.card ≤ m₀ → ∑ y ∈ t, Θ y ≤
      ENNReal.ofReal (1 + δ) * W.weight (closedBall x 1) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) + ENNReal.ofReal δ := by
    intro t hts htm
    refine hfib δ ε hδ0 hδ' hε0 hεδ U W P hU hW hWΛ x t Θ htm fun y hy ↦ ?_
    obtain ⟨h1, h2, -, h4, h5, h6, h7, -⟩ := hs y (hts hy)
    exact ⟨h1, h2, h4, h5, h6, h7⟩
  have hB : ENNReal.ofReal (1 + δ) * W.weight (closedBall x 1) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) +
      ENNReal.ofReal δ < m₀ := by
    have hμ : W.weight (closedBall x 1) ≤ ENNReal.ofReal Λ :=
      (measure_mono (closedBall_subset_ball' (by rw [dist_zero_right]; linarith))).trans hWΛ
    have hceil : 3 / 2 * Λ / ω ≤ ⌈3 / 2 * Λ / ω⌉₊ := Nat.le_ceil _
    calc ENNReal.ofReal (1 + δ) * W.weight (closedBall x 1) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) + ENNReal.ofReal δ
        ≤ ENNReal.ofReal (3 / 2) * ENNReal.ofReal Λ / ENNReal.ofReal ω +
            ENNReal.ofReal (1 / 2) := by
          rw [hωW]
          gcongr
          all_goals first | exact hμ | linarith
      _ = ENNReal.ofReal (3 / 2 * Λ / ω + 1 / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_div_of_pos hω,
            ENNReal.ofReal_add (div_nonneg (mul_nonneg (by norm_num) hΛ0) hω.le) (by norm_num)]
      _ < ENNReal.ofReal m₀ := by
          have hm₀pos : (0 : ℝ) < m₀ := by rw [← hm₀]; positivity
          rw [ENNReal.ofReal_lt_ofReal_iff hm₀pos, ← hm₀]
          push_cast
          linarith
      _ = m₀ := ENNReal.ofReal_natCast m₀
  by_cases hcard : s.card ≤ m₀
  · exact hsub s subset_rfl hcard
  · exfalso
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (show m₀ ≤ s.card by omega)
    have hlow : (m₀ : ℝ≥0∞) ≤ ∑ y ∈ t, Θ y := by
      calc (m₀ : ℝ≥0∞) = ∑ _y ∈ t, (1 : ℝ≥0∞) := by simp [htcard]
        _ ≤ ∑ y ∈ t, Θ y := Finset.sum_le_sum fun y hy ↦ (hs y (hts hy)).2.2.2.2.2.2.2
    exact absurd (hlow.trans (hsub t hts htcard.le)) (not_le.2 hB)

private theorem hausdorff_le_projection_of_graph :
    ∀ (N n : ℕ) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (L : ℝ) (A : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ L → (∀ y ∈ A, ∀ z ∈ A, ‖(y - z) - P.starProjection (y - z)‖ ≤ L * ‖P.starProjection (y - z)‖) → (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) A ≤ ENNReal.ofReal ((1 + L ^ 2) ^ ((n : ℝ) / 2)) * (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (P.starProjection '' A) := by
  intro N n P L A hL hgraph
  have hsub : ∀ u v : EuclideanSpace ℝ (Fin N),
      P.starProjection (u - v) = P.starProjection u - P.starProjection v :=
    fun u v ↦ map_sub P.starProjection u v
  have hpyth : ∀ v : EuclideanSpace ℝ (Fin N),
      ‖v‖ ^ 2 = ‖P.starProjection v‖ ^ 2 + ‖v - P.starProjection v‖ ^ 2 := by
    intro v
    have hker : P.starProjection (v - P.starProjection v) = 0 := by
      rw [hsub, starProjection_idem P, sub_self]
    have horth : inner ℝ (P.starProjection v) (v - P.starProjection v) = 0 := by
      rw [show inner ℝ (P.starProjection v) (v - P.starProjection v) =
          inner ℝ v (P.starProjection (v - P.starProjection v)) from
        starProjection_symm P v (v - P.starProjection v), hker, inner_zero_right]
    have h := norm_add_sq_real (P.starProjection v) (v - P.starProjection v)
    rw [horth, add_sub_cancel] at h
    linarith
  have hkey : ∀ y ∈ A, ∀ z ∈ A, ‖y - z‖ ≤
      Real.sqrt (1 + L ^ 2) * ‖P.starProjection y - P.starProjection z‖ := by
    intro y hy z hz
    rw [← hsub]
    have h1 := hpyth (y - z)
    have h2 := hgraph y hy z hz
    have h3 : ‖(y - z) - P.starProjection (y - z)‖ ^ 2 ≤
        (L * ‖P.starProjection (y - z)‖) ^ 2 := by
      gcongr
    have h4 : ‖y - z‖ ^ 2 ≤ (1 + L ^ 2) * ‖P.starProjection (y - z)‖ ^ 2 := by
      nlinarith
    calc ‖y - z‖ = Real.sqrt (‖y - z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((1 + L ^ 2) * ‖P.starProjection (y - z)‖ ^ 2) := Real.sqrt_le_sqrt h4
      _ = Real.sqrt (1 + L ^ 2) * ‖P.starProjection (y - z)‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have hinj : InjOn (P.starProjection) A := by
    intro y hy z hz hyz
    have h := hkey y hy z hz
    rw [hyz, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hleft : ∀ y ∈ A,
      Function.invFunOn (P.starProjection) A (P.starProjection y) = y :=
    fun y hy ↦ hinj.leftInvOn_invFunOn hy
  have hinv : LipschitzOnWith (Real.toNNReal (Real.sqrt (1 + L ^ 2)))
      (Function.invFunOn (P.starProjection) A) (P.starProjection '' A) := by
    refine LipschitzOnWith.of_dist_le' ?_
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [hleft y hy, hleft z hz, dist_eq_norm, dist_eq_norm]
    exact hkey y hy z hz
  have hpow : (Real.toNNReal (Real.sqrt (1 + L ^ 2)) : ℝ≥0∞) ^ (n : ℝ) =
      ENNReal.ofReal ((1 + L ^ 2) ^ ((n : ℝ) / 2)) := by
    change ENNReal.ofReal (Real.sqrt (1 + L ^ 2)) ^ (n : ℝ) = _
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg n),
      Real.rpow_div_two_eq_sqrt _ (by positivity)]
  have hH : (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) A ≤
      ENNReal.ofReal ((1 + L ^ 2) ^ ((n : ℝ) / 2)) *
        (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) (P.starProjection '' A) := by
    calc (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) A
        = (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin N)))
            (Function.invFunOn (P.starProjection) A '' (P.starProjection '' A)) := by
          rw [hinj.invFunOn_image subset_rfl]
      _ ≤ (Real.toNNReal (Real.sqrt (1 + L ^ 2)) : ℝ≥0∞) ^ (n : ℝ) *
            (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) (P.starProjection '' A) :=
          hinv.hausdorffMeasure_image_le (Nat.cast_nonneg n)
      _ = ENNReal.ofReal ((1 + L ^ 2) ^ ((n : ℝ) / 2)) *
            (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) (P.starProjection '' A) := by
          rw [hpow]
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  calc _ ≤ (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n] :
          ℝ≥0∞) * (ENNReal.ofReal ((1 + L ^ 2) ^ ((n : ℝ) / 2)) *
            (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) (P.starProjection '' A)) := by
        gcongr
    _ = _ := mul_left_comm _ _ _

private theorem nullMeasurableSet_projection_of_graph :
    ∀ (N n : ℕ) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (L : ℝ) (A : Set (EuclideanSpace ℝ (Fin N))),
      (∀ y ∈ A, ∀ z ∈ A, ‖(y - z) - P.starProjection (y - z)‖ ≤
        L * ‖P.starProjection (y - z)‖) →
      NullMeasurableSet A (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) →
      NullMeasurableSet (P.starProjection '' A) (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
  intro N n P L A hgraph hA
  have hsub : ∀ y z : EuclideanSpace ℝ (Fin N),
      P.starProjection (y - z) = P.starProjection y - P.starProjection z :=
    fun y z ↦ map_sub P.starProjection y z
  have hinj : InjOn (P.starProjection) A := by
    intro y hy z hz hyz
    have h := hgraph y hy z hz
    rw [hsub, hyz, sub_self, norm_zero, mul_zero, sub_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin N), ‖P.starProjection v‖ ≤ ‖v‖ := by
    intro v
    have hsq : ‖P.starProjection v‖ ^ 2 = inner ℝ v (P.starProjection v) := by
      rw [← real_inner_self_eq_norm_sq]
      calc inner ℝ (P.starProjection v) (P.starProjection v)
          = inner ℝ v (P.starProjection (P.starProjection v)) :=
            starProjection_symm P v (P.starProjection v)
        _ = inner ℝ v (P.starProjection v) := by rw [starProjection_idem P]
    have hle := real_inner_le_norm v (P.starProjection v)
    nlinarith [norm_nonneg (P.starProjection v), norm_nonneg v]
  have hlip : LipschitzWith 1 (P.starProjection) := by
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← hsub]
    exact hnorm (y - z)
  obtain ⟨B, hBA, hBm, hBae⟩ := hA.exists_measurable_subset_ae_eq
  have hY : (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (A \ B) = 0 := (ae_eq_set.mp hBae).2
  have himage : P.starProjection '' A =
      P.starProjection '' B ∪ P.starProjection '' (A \ B) := by
    rw [← image_union, union_sdiff_cancel hBA]
  have hBimg : MeasurableSet (P.starProjection '' B) :=
    hBm.image_of_continuousOn_injOn hlip.continuous.continuousOn (hinj.mono hBA)
  have hYimg : (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (P.starProjection '' (A \ B)) = 0 := by
    have hH : (μH[n] : Measure (EuclideanSpace ℝ (Fin N))) (P.starProjection '' (A \ B)) ≤
        μH[n] (A \ B) := by
      simpa using hlip.hausdorffMeasure_image_le (Nat.cast_nonneg n) (A \ B)
    have hle : (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (P.starProjection '' (A \ B)) ≤
        μHE[n] (A \ B) := by
      rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Measure.smul_apply,
        ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
      gcongr
    exact nonpos_iff_eq_zero.mp (hle.trans_eq hY)
  rw [himage]
  exact hBimg.nullMeasurableSet.union_null hYimg

private theorem lintegral_le_fibre_sum_of_graph :
    ∀ (N n : ℕ) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (L : ℝ) (A : Set (EuclideanSpace ℝ (Fin N))) (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞), 0 ≤ L → (∀ y ∈ A, ∀ z ∈ A, ‖(y - z) - P.starProjection (y - z)‖ ≤ L * ‖P.starProjection (y - z)‖) → NullMeasurableSet A (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) → ∫⁻ y in A, g y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ≤ ENNReal.ofReal ((1 + L ^ 2) ^ ((n : ℝ) / 2)) * ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), (∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ A ∧ P.starProjection y = a}, g y) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
  intro N n P L A g hL hgraph hA
  classical
  set μ : Measure (EuclideanSpace ℝ (Fin N)) := μHE[n]
  set C : ℝ≥0∞ := ENNReal.ofReal ((1 + L ^ 2) ^ ((n : ℝ) / 2))
  set F : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun a ↦
    ∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ A ∧ P.starProjection y = a}, g y
  have hinj : InjOn (P.starProjection) A := by
    intro y hy z hz hyz
    have h0 : P.starProjection (y - z) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hyz
    have h := hgraph y hy z hz
    rwa [h0, norm_zero, mul_zero, sub_zero, norm_le_zero_iff, sub_eq_zero] at h
  have hmem : ∀ y, P.starProjection y ∈ (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) :=
    fun y ↦ P.toSubmodule.starProjection_apply_mem y
  have hplane : MeasurableSet (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) :=
    (Submodule.closed_of_finiteDimensional P.toSubmodule).measurableSet
  have key : ∀ s : SimpleFunc (EuclideanSpace ℝ (Fin N)) ℝ≥0∞, ⇑s ≤ g →
      s.lintegral (μ.restrict A) ≤ C * ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), F a ∂μ := by
    intro s hsg
    have hgr : ∀ c, ∀ y ∈ s ⁻¹' {c} ∩ A, ∀ z ∈ s ⁻¹' {c} ∩ A,
        ‖(y - z) - P.starProjection (y - z)‖ ≤ L * ‖P.starProjection (y - z)‖ :=
      fun c y hy z hz ↦ hgraph y hy.2 z hz.2
    have hnull : ∀ c, NullMeasurableSet (P.starProjection '' (s ⁻¹' {c} ∩ A)) μ :=
      fun c ↦ nullMeasurableSet_projection_of_graph N n P L _ (hgr c)
        ((s.measurableSet_fiber c).nullMeasurableSet.inter hA)
    have hbound : ∀ c, μ (s ⁻¹' {c} ∩ A) ≤ C * μ (P.starProjection '' (s ⁻¹' {c} ∩ A)) :=
      fun c ↦ hausdorff_le_projection_of_graph N n P L _ hL (hgr c)
    have hpt : ∀ a, ∑ c ∈ s.range,
        (P.starProjection '' (s ⁻¹' {c} ∩ A)).indicator (fun _ ↦ c) a ≤
          (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))).indicator F a := by
      intro a
      by_cases ha : a ∈ P.starProjection '' A
      · obtain ⟨y₀, hy₀, rfl⟩ := ha
        have hterm : ∀ c ∈ s.range,
            (P.starProjection '' (s ⁻¹' {c} ∩ A)).indicator (fun _ ↦ c)
              (P.starProjection y₀) = if s y₀ = c then c else 0 := by
          intro c _
          by_cases hc : s y₀ = c
          · rw [ite_eq_left hc, Set.indicator_of_mem]
            exact ⟨y₀, ⟨hc, hy₀⟩, rfl⟩
          · rw [ite_eq_right hc, Set.indicator_of_notMem]
            rintro ⟨y, ⟨hyc, hyA⟩, hyp⟩
            obtain rfl := hinj hyA hy₀ hyp
            exact hc hyc
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq_of_mem _ _ _ (s.mem_range_self y₀),
          Set.indicator_of_mem (hmem y₀)]
        exact (hsg y₀).trans (ENNReal.le_tsum (f := fun y : {y : EuclideanSpace ℝ (Fin N) //
          y ∈ A ∧ P.starProjection y = P.starProjection y₀} ↦ g y) ⟨y₀, hy₀, rfl⟩)
      · have hzero : ∀ c ∈ s.range,
            (P.starProjection '' (s ⁻¹' {c} ∩ A)).indicator (fun _ ↦ c) a = 0 :=
          fun c _ ↦ Set.indicator_of_notMem (fun h ↦ ha (image_mono inter_subset_right h)) _
        rw [Finset.sum_eq_zero hzero]
        exact zero_le
    calc s.lintegral (μ.restrict A) = ∑ c ∈ s.range, c * μ (s ⁻¹' {c} ∩ A) := by
          simp only [SimpleFunc.lintegral, Measure.restrict_apply (s.measurableSet_fiber _)]
      _ ≤ ∑ c ∈ s.range, c * (C * μ (P.starProjection '' (s ⁻¹' {c} ∩ A))) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_right (hbound c) c
      _ = C * ∑ c ∈ s.range,
            ∫⁻ a, (P.starProjection '' (s ⁻¹' {c} ∩ A)).indicator (fun _ ↦ c) a ∂μ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [lintegral_indicator_const₀ (hnull c), mul_left_comm]
      _ = C * ∫⁻ a, ∑ c ∈ s.range,
            (P.starProjection '' (s ⁻¹' {c} ∩ A)).indicator (fun _ ↦ c) a ∂μ := by
          rw [lintegral_finsetSum' _ fun c _ ↦ aemeasurable_const.indicator₀ (hnull c)]
      _ ≤ C * ∫⁻ a, (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))).indicator F a ∂μ :=
          mul_le_mul_right (lintegral_mono hpt) C
      _ = C * ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), F a ∂μ := by
          rw [lintegral_indicator hplane]
  calc ∫⁻ y in A, g y ∂μ
      = ⨆ (s : SimpleFunc (EuclideanSpace ℝ (Fin N)) ℝ≥0∞) (_ : ⇑s ≤ g), s.lintegral (μ.restrict A) := by
        rw [MeasureTheory.lintegral]
    _ ≤ C * ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), F a ∂μ := iSup₂_le key

private theorem lintegral_le_fibre_sum_of_graph_cover :
    ∀ (N n : ℕ) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (L : ℝ) (Γ : ℕ → Set (EuclideanSpace ℝ (Fin N))) (G : Set (EuclideanSpace ℝ (Fin N))) (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞), 0 ≤ L → (∀ i, IsClosed (Γ i)) → (∀ i, ∀ y ∈ Γ i, ∀ z ∈ Γ i, ‖(y - z) - P.starProjection (y - z)‖ ≤ L * ‖P.starProjection (y - z)‖) → G ⊆ ⋃ i, Γ i → NullMeasurableSet G (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) → ∫⁻ y in G, g y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ≤ ENNReal.ofReal ((1 + L ^ 2) ^ ((n : ℝ) / 2)) * ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), (∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ G ∧ P.starProjection y = a}, g y) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
  intro N n P L Γ G g hL hΓ hΓL hGΓ hG
  set μ : Measure (EuclideanSpace ℝ (Fin N)) := μHE[n]
  set C : ℝ≥0∞ := ENNReal.ofReal ((1 + L ^ 2) ^ ((n : ℝ) / 2))
  set A : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun i ↦ G ∩ disjointed Γ i
  have hAG : ∀ i, A i ⊆ G := fun i ↦ inter_subset_left
  have hAΓ : ∀ i, A i ⊆ Γ i := fun i ↦ inter_subset_right.trans (disjointed_subset Γ i)
  have hAm : ∀ i, NullMeasurableSet (A i) μ := fun i ↦
    hG.inter (MeasurableSet.disjointed (fun j ↦ (hΓ j).measurableSet) i).nullMeasurableSet
  have hAd : Pairwise (Function.onFun Disjoint A) := fun i j hij ↦
    (disjoint_disjointed Γ hij).mono inter_subset_right inter_subset_right
  have hAU : ⋃ i, A i = G := by
    change ⋃ i, G ∩ disjointed Γ i = G
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.2 hGΓ]
  have hsup : ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))) (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞),
      ∑' i, ∫⁻ a, f i a ∂ν ≤ ∫⁻ a, ∑' i, f i a ∂ν := by
    intro ν f
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun m ↦ le_trans ?_
      (lintegral_mono fun a ↦ ENNReal.sum_le_tsum (f := fun i ↦ f i a) (Finset.range m))
    induction m with
    | zero => simp
    | succ m ih =>
      calc ∑ i ∈ Finset.range (m + 1), ∫⁻ a, f i a ∂ν
          = ∑ i ∈ Finset.range m, ∫⁻ a, f i a ∂ν + ∫⁻ a, f m a ∂ν := Finset.sum_range_succ _ _
        _ ≤ ∫⁻ a, ∑ i ∈ Finset.range m, f i a ∂ν + ∫⁻ a, f m a ∂ν := by gcongr
        _ ≤ ∫⁻ a, (∑ i ∈ Finset.range m, f i a + f m a) ∂ν := le_lintegral_add _ _
        _ = ∫⁻ a, ∑ i ∈ Finset.range (m + 1), f i a ∂ν := by simp only [Finset.sum_range_succ]
  have hfib : ∀ a : EuclideanSpace ℝ (Fin N),
      ∑' i, ∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ A i ∧ P.starProjection y = a}, g y ≤
        ∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ G ∧ P.starProjection y = a}, g y := by
    intro a
    let φ : (Σ i, {y : EuclideanSpace ℝ (Fin N) // y ∈ A i ∧ P.starProjection y = a}) →
        {y : EuclideanSpace ℝ (Fin N) // y ∈ G ∧ P.starProjection y = a} :=
      fun q ↦ ⟨q.2.1, hAG q.1 q.2.2.1, q.2.2.2⟩
    have hφ : Function.Injective φ := by
      rintro ⟨i, y, hyi, hya⟩ ⟨j, z, hzj, hza⟩ h
      obtain rfl : y = z := congrArg Subtype.val h
      obtain rfl : i = j := by
        by_contra hij
        exact Set.disjoint_left.1 (hAd hij) hyi hzj
      rfl
    calc ∑' i, ∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ A i ∧ P.starProjection y = a}, g y
        = ∑' q, g (φ q) := (ENNReal.tsum_sigma' fun q ↦ g (φ q)).symm
      _ ≤ ∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ G ∧ P.starProjection y = a}, g y :=
        ENNReal.tsum_comp_le_tsum_of_injective hφ fun y ↦ g y
  calc ∫⁻ y in G, g y ∂μ = ∑' i, ∫⁻ y in A i, g y ∂μ := by
        rw [← lintegral_iUnion₀ hAm hAd.aedisjoint g, hAU]
    _ ≤ ∑' i, C * ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
          (∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ A i ∧ P.starProjection y = a}, g y) ∂μ :=
        ENNReal.tsum_le_tsum fun i ↦ lintegral_le_fibre_sum_of_graph N n P L
          (A i) g hL (fun y hy z hz ↦ hΓL i y (hAΓ i hy) z (hAΓ i hz)) (hAm i)
    _ = C * ∑' i, ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
          (∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ A i ∧ P.starProjection y = a}, g y) ∂μ :=
        ENNReal.tsum_mul_left
    _ ≤ C * ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
          ∑' i, (∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ A i ∧ P.starProjection y = a}, g y) ∂μ :=
        mul_le_mul_right (hsup _ _) C
    _ ≤ C * ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
          (∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ G ∧ P.starProjection y = a}, g y) ∂μ :=
        mul_le_mul_right (lintegral_mono hfib) C

private theorem good_mass_estimate :
    ∀ (N n : ℕ) (Λ : ℝ), 1 ≤ Λ → ∃ δbar c₀ : ℝ, 0 < δbar ∧ 0 ≤ c₀ ∧ ∀ (δ ε m : ℝ) (k₀ : ℕ), 0 < δ → δ ≤ δbar → 0 < ε → ε ≤ δ ^ 4 → ε ≤ 1 → 4 * ε ≤ (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal → 0 ≤ m → (1 + δ) * m + δ < k₀ + 1 → ∀ (U : Set (EuclideanSpace ℝ (Fin N))) (W : Varifold n U) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (g φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞), ball (0 : EuclideanSpace ℝ (Fin N)) 3 ⊆ U → W.isIntegral → ∀ hW : W.hasLocallyBoundedFirstVariation, W.weight (ball (0 : EuclideanSpace ℝ (Fin N)) 3) ≤ ENNReal.ofReal Λ → W.totalVariationMeasure hW (ball (0 : EuclideanSpace ℝ (Fin N)) 3) < ENNReal.ofReal (ε ^ 2) → (∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin N)) 3 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖ ∂W.toMeasure) < ENNReal.ofReal (ε ^ 2) → (∀ a ∈ (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), ‖a‖ < 1 → W.weight (closedBall a 1) ≤ ENNReal.ofReal (m * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal)) → Measurable g → (∀ y, g y ≤ 1) → (∀ y, g y ≤ φ (P.starProjection y)) → (∀ y, g y ≠ 0 → ‖P.starProjection y‖ < 1 ∧ ‖y - P.starProjection y‖ < ε) → ∫⁻ y, g y ∂W.weight ≤ ENNReal.ofReal (c₀ * ε) + ENNReal.ofReal ((1 + (4 * ε / (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal) ^ 2) ^ ((n : ℝ) / 2)) * (k₀ : ℝ≥0∞) * ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), φ a ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
  intro N n Λ hΛ
  obtain ⟨δbar, c₀, hδbar, hc₀, hAL⟩ := integrality_lemma N n Λ hΛ
  refine ⟨δbar, c₀, hδbar, hc₀, ?_⟩
  intro δ ε m k₀ hδ hδδ hε hεδ hε1 hω4 hm hk U W P g φ hU hint hlbfv hmass hvar htilt hdisc
    hgm hg1 hgφ hgsupp
  have hωne : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := by
    exact realUnitBallVolume_ne_top _ _
  have hωpos : 0 < (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal := by
    exact ENNReal.toReal_pos (realUnitBallVolume_pos (Nat.cast_nonneg n)).ne' (realUnitBallVolume_ne_top _ _)
  set ω := (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal with hω
  have hωeq : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) = ENNReal.ofReal ω := (ENNReal.ofReal_toReal hωne).symm
  set L : ℝ := 4 * ε / ω with hLdef
  have hL0 : 0 < L := by positivity
  have hL1 : L ≤ 1 := by rw [hLdef, div_le_one hωpos]; exact hω4
  set p := P.starProjection with hpdef
  have hpcont : Continuous p := by
    simp only [hpdef]
    unfold Grassmannian.starProjection
    exact (P.starProjection).continuous_of_finiteDimensional
  have hplane_meas : MeasurableSet (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) :=
    (Submodule.closed_of_finiteDimensional _).measurableSet
  obtain ⟨hbad, hfib⟩ := hAL δ ε hδ hδδ hε hεδ U W P hU hlbfv hmass hvar htilt
  set good : EuclideanSpace ℝ (Fin N) → Prop := fun y ↦
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      W.totalVariationMeasure hlbfv (closedBall y ρ) ≤ ENNReal.ofReal ε * W.weight (closedBall y ρ)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      (∫⁻ z in closedBall y ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
        ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖
          ∂W.toMeasure) ≤ ENNReal.ofReal (ε * ρ ^ n))
  set E : Set (EuclideanSpace ℝ (Fin N)) :=
    {y | y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 ∧ y ∈ W.weight.support ∧ ¬ good y}
  have hbad' : W.weight E ≤ ENNReal.ofReal (c₀ * ε) := hbad
  set E' := toMeasurable W.weight E
  have hE'meas : MeasurableSet E' := measurableSet_toMeasurable _ _
  have hEE' : E ⊆ E' := subset_toMeasurable _ _
  obtain ⟨θ, hvarOf, htan, hZnull, hdom⟩ :=
    integral_canonical_domination N n U W hint hlbfv
  set M : Set (EuclideanSpace ℝ (Fin N)) := {x | x ∈ W.weight.support ∧
    ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), W.hasTangentPlane x T θ'}
  set Z : Set (EuclideanSpace ℝ (Fin N)) := {x | x ∈ M ∧ ¬ ∃ m : ℕ, 1 ≤ m ∧ θ x = m}
  have hMnull : NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := hvarOf.2.1
  set G' : Set (EuclideanSpace ℝ (Fin N)) := ((M \ Z) ∩ E'ᶜ) ∩ {y | ‖p y‖ < 1} ∩ {y | ‖y - p y‖ < ε}
  have hG'null : NullMeasurableSet G' (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
    refine ((((hMnull.diff (NullMeasurableSet.of_null hZnull)).inter
      hE'meas.compl.nullMeasurableSet).inter ?_).inter ?_)
    · exact MeasurableSet.nullMeasurableSet
        (isOpen_lt (continuous_norm.comp hpcont) continuous_const).measurableSet
    · exact MeasurableSet.nullMeasurableSet
        (isOpen_lt (continuous_id.sub hpcont).norm continuous_const).measurableSet
  have hnormB : ∀ y : EuclideanSpace ℝ (Fin N), ‖p y‖ < 1 → ‖y - p y‖ < ε →
      y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 := by
    intro y h1 h2
    rw [mem_closedBall, dist_zero_right]
    calc ‖y‖ = ‖p y + (y - p y)‖ := by congr 1; abel
      _ ≤ ‖p y‖ + ‖y - p y‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have hGgood : ∀ y ∈ G', y ∈ M ∧ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 ∧ y ∈ W.weight.support ∧
      good y ∧ (∃ m : ℕ, 1 ≤ m ∧ θ y = m) ∧ ‖p y‖ < 1 ∧ ‖y - p y‖ < ε := by
    intro y hy
    obtain ⟨⟨⟨⟨hyM, hyZ⟩, hyE'⟩, hyp⟩, hyq⟩ := hy
    have hyB := hnormB y hyp hyq
    have hysupp : y ∈ W.weight.support := hyM.1
    have hygood : good y := by
      by_contra hng
      exact hyE' (hEE' ⟨hyB, hysupp, hng⟩)
    have hθnat : ∃ m : ℕ, 1 ≤ m ∧ θ y = m := by
      by_contra hnn
      exact hyZ ⟨hyM, hnn⟩
    exact ⟨hyM, hyB, hysupp, hygood, hθnat, hyp, hyq⟩
  obtain ⟨Γ, hΓclosed, hΓlip, hΓcover⟩ := Rectifiable.tangent_points_lipschitz_graph_cover N n L hL0 hL1 U W P
  have hGsub : G' ⊆ ⋃ i, Γ i := by
    intro y hy
    obtain ⟨hyM, -, -, hygood, ⟨m', hm1, hθm⟩, -, -⟩ := hGgood y hy
    obtain ⟨⟨T, hT⟩, -⟩ := htan y hyM
    have hθ1 : 1 ≤ θ y := by rw [hθm]; exact_mod_cast hm1
    have htilt_y := tangent_tilt_le N n U W P T y (θ y) ε hT hθ1 hε.le
      hygood.2
    have hL4 : ε / (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal = L / 4 := by rw [hLdef, ← hω]; ring
    obtain ⟨i, hi⟩ := hΓcover y T (θ y) hT (fun v ↦ by
      have h := htilt_y v
      rw [hL4] at h
      exact h)
    exact mem_iUnion.2 ⟨i, hi⟩
  have hsum_lt : ∀ a ∈ (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), ‖a‖ < 1 → ∀ s : Finset (EuclideanSpace ℝ (Fin N)),
      (∀ y ∈ s, y ∈ G' ∧ p y = a) → ∑ y ∈ s, ENNReal.ofReal (θ y) < (k₀ : ℝ≥0∞) + 1 := by
    intro a ha ha1 s hs
    have hb := hfib a s (fun y ↦ ENNReal.ofReal (θ y)) ha ha1 (fun y hy ↦ by
      obtain ⟨hyG, hpy⟩ := hs y hy
      obtain ⟨hyM, hyB, hysupp, hygood, ⟨m', hm1, hθm⟩, -, hyq⟩ := hGgood y hyG
      refine ⟨hpy, hyB, hysupp, hygood.1, hygood.2, hyq, (htan y hyM).2, ?_⟩
      rw [hθm, ENNReal.ofReal_natCast]
      exact_mod_cast hm1)
    have hm' : W.weight (closedBall a 1) ≤ ENNReal.ofReal (m * ω) := hdisc a ha ha1
    calc ∑ y ∈ s, ENNReal.ofReal (θ y)
        ≤ ENNReal.ofReal (1 + δ) * W.weight (closedBall a 1) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)
            + ENNReal.ofReal δ := hb
      _ ≤ ENNReal.ofReal (1 + δ) * ENNReal.ofReal (m * ω) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)
            + ENNReal.ofReal δ := by gcongr
      _ = ENNReal.ofReal ((1 + δ) * m + δ) := by
        rw [hωeq, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_div_of_pos hωpos,
          ← ENNReal.ofReal_add (by positivity) hδ.le]
        congr 1
        field_simp
      _ < (k₀ : ℝ≥0∞) + 1 := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
          ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        exact hk
  have hsum_le : ∀ a ∈ (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), ‖a‖ < 1 → ∀ s : Finset (EuclideanSpace ℝ (Fin N)),
      (∀ y ∈ s, y ∈ G' ∧ p y = a) → s.card ≤ k₀ ∧ ∑ y ∈ s, ENNReal.ofReal (θ y) ≤ k₀ := by
    intro a ha ha1 s hs
    have hlt := hsum_lt a ha ha1 s hs
    have hnat : ∀ y ∈ s, ENNReal.ofReal (θ y) = ((⌊θ y⌋₊ : ℕ) : ℝ≥0∞) ∧ 1 ≤ ⌊θ y⌋₊ := by
      intro y hy
      obtain ⟨m', hm1, hθm⟩ := (hGgood y (hs y hy).1).2.2.2.2.1
      rw [hθm, Nat.floor_natCast, ENNReal.ofReal_natCast]
      exact ⟨rfl, hm1⟩
    have hsum_eq : ∑ y ∈ s, ENNReal.ofReal (θ y) = ((∑ y ∈ s, ⌊θ y⌋₊ : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl (fun y hy ↦ (hnat y hy).1)
    rw [hsum_eq] at hlt ⊢
    have hlt' : ∑ y ∈ s, ⌊θ y⌋₊ < k₀ + 1 := by exact_mod_cast hlt
    have hcard : s.card ≤ ∑ y ∈ s, ⌊θ y⌋₊ := by
      calc s.card = ∑ y ∈ s, 1 := by simp
        _ ≤ ∑ y ∈ s, ⌊θ y⌋₊ := Finset.sum_le_sum (fun y hy ↦ (hnat y hy).2)
    have hle' : ∑ y ∈ s, ⌊θ y⌋₊ ≤ k₀ := by omega
    exact ⟨by omega, by exact_mod_cast hle'⟩
  have hfibre : ∀ a ∈ (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
      (∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ G' ∧ P.starProjection y = a},
        ENNReal.ofReal (θ y)) ≤ k₀ := by
    intro a ha
    by_cases ha1 : ‖a‖ < 1
    · have hfinite : {y : EuclideanSpace ℝ (Fin N) | y ∈ G' ∧ p y = a}.Finite := by
        by_contra hinf
        obtain ⟨t, ht, htcard⟩ := Set.Infinite.exists_subset_card_eq hinf (k₀ + 1)
        have := (hsum_le a ha ha1 t (fun y hy ↦ ht hy)).1
        omega
      let _ : Fintype {y : EuclideanSpace ℝ (Fin N) // y ∈ G' ∧ P.starProjection y = a} :=
        hfinite.fintype
      rw [tsum_fintype]
      have h := (hsum_le a ha ha1
        (Finset.univ.map (Function.Embedding.subtype
          (fun y : EuclideanSpace ℝ (Fin N) ↦ y ∈ G' ∧ P.starProjection y = a)))
        (fun y hy ↦ by
          rw [Finset.mem_map] at hy
          obtain ⟨z, _, rfl⟩ := hy
          exact z.2)).2
      rwa [Finset.sum_map] at h
    · have : IsEmpty {y : EuclideanSpace ℝ (Fin N) // y ∈ G' ∧ P.starProjection y = a} :=
        ⟨fun z ↦ ha1 (z.2.2 ▸ (hGgood z.1 z.2.1).2.2.2.2.2.1)⟩
      simp
  have hsplit : ∫⁻ y, g y ∂W.weight ≤
      ENNReal.ofReal (c₀ * ε) + ∫⁻ y, E'ᶜ.indicator g y ∂W.weight := by
    rw [← lintegral_add_compl g hE'meas, lintegral_indicator hE'meas.compl]
    gcongr
    calc ∫⁻ y in E', g y ∂W.weight ≤ ∫⁻ y in E', 1 ∂W.weight :=
          setLIntegral_mono' hE'meas (fun y _ ↦ hg1 y)
      _ = W.weight E' := by rw [setLIntegral_const, one_mul]
      _ = W.weight E := measure_toMeasurable E
      _ ≤ ENNReal.ofReal (c₀ * ε) := hbad'
  set u := E'ᶜ.indicator g with hudef
  have hum : Measurable u := hgm.indicator hE'meas.compl
  have huK : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 → u x = 0 := by
    intro x hx
    by_contra h
    have hgx : g x ≠ 0 := by
      intro h'
      apply h
      simp only [hudef, indicator, h', ite_self]
    obtain ⟨h1, h2⟩ := hgsupp x hgx
    exact hx (hnormB x h1 h2)
  have hK3 : closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 ⊆ U :=
    (closedBall_subset_ball (by norm_num)).trans hU
  have hdom' := hdom (closedBall 0 2) u (isCompact_closedBall 0 2) hK3 hum huK
  have hcomp : ∫⁻ x in M ∩ closedBall 0 2, u x * ENNReal.ofReal (θ x)
      ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ≤
      ∫⁻ y in G', φ (p y) * ENNReal.ofReal (θ y) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
    calc ∫⁻ x in M ∩ closedBall 0 2, u x * ENNReal.ofReal (θ x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))
        ≤ ∫⁻ x in M ∩ closedBall 0 2, G'.indicator (fun y ↦ φ (p y) * ENNReal.ofReal (θ y)) x
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
          apply lintegral_mono_ae
          have h1 : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (M ∩ closedBall 0 2)),
              x ∈ M ∩ closedBall 0 2 :=
            ae_restrict_mem₀ (hMnull.inter measurableSet_closedBall.nullMeasurableSet)
          have h2 : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (M ∩ closedBall 0 2)),
              x ∉ Z := ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hZnull)
          filter_upwards [h1, h2] with x hx hxZ
          by_cases hux : u x = 0
          · rw [hux, zero_mul]; exact bot_le
          · have hxE' : x ∉ E' := by
              intro hxE
              apply hux
              simp only [hudef, indicator_of_notMem (show x ∉ E'ᶜ from fun h ↦ h hxE)]
            have hux' : u x = g x := by
              simp only [hudef]; exact indicator_of_mem hxE' g
            have hgx : g x ≠ 0 := by rw [← hux']; exact hux
            obtain ⟨hxp, hxq⟩ := hgsupp x hgx
            have hxG : x ∈ G' := ⟨⟨⟨⟨hx.1, hxZ⟩, hxE'⟩, hxp⟩, hxq⟩
            rw [indicator_of_mem hxG, hux']
            gcongr
            exact hgφ x
      _ ≤ ∫⁻ x, G'.indicator (fun y ↦ φ (p y) * ENNReal.ofReal (θ y)) x
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ y in G', φ (p y) * ENNReal.ofReal (θ y) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) :=
          lintegral_indicator₀ hG'null _
  have hgraph := lintegral_le_fibre_sum_of_graph_cover N n P L Γ G' (fun y ↦ φ (p y) * ENNReal.ofReal (θ y)) hL0.le hΓclosed hΓlip
    hGsub hG'null
  have hinner : ∀ a ∈ (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
      (∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ G' ∧ P.starProjection y = a},
        φ (p y) * ENNReal.ofReal (θ y)) ≤ φ a * k₀ := by
    intro a ha
    calc (∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ G' ∧ P.starProjection y = a},
          φ (p y) * ENNReal.ofReal (θ y))
        = ∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ G' ∧ P.starProjection y = a},
          φ a * ENNReal.ofReal (θ y) := tsum_congr (fun y ↦ by rw [show p y = a from y.2.2])
      _ = φ a * ∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ G' ∧ P.starProjection y = a},
          ENNReal.ofReal (θ y) := ENNReal.tsum_mul_left
      _ ≤ φ a * k₀ := mul_le_mul' le_rfl (hfibre a ha)
  have hplane_int : ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
      (∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ G' ∧ P.starProjection y = a},
        φ (p y) * ENNReal.ofReal (θ y)) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ≤
      (k₀ : ℝ≥0∞) * ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), φ a
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
    calc _ ≤ ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), φ a * k₀
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := setLIntegral_mono' hplane_meas hinner
      _ = (∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), φ a ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))) * k₀ :=
          lintegral_mul_const' _ _ (ENNReal.natCast_ne_top k₀)
      _ = _ := mul_comm _ _
  calc ∫⁻ y, g y ∂W.weight
      ≤ ENNReal.ofReal (c₀ * ε) + ∫⁻ y, u y ∂W.weight := hsplit
    _ ≤ ENNReal.ofReal (c₀ * ε) + ∫⁻ x in M ∩ closedBall 0 2, u x * ENNReal.ofReal (θ x)
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by gcongr
    _ ≤ ENNReal.ofReal (c₀ * ε) + ∫⁻ y in G', φ (p y) * ENNReal.ofReal (θ y)
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by gcongr
    _ ≤ ENNReal.ofReal (c₀ * ε) + ENNReal.ofReal ((1 + L ^ 2) ^ ((n : ℝ) / 2)) *
          ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
            (∑' y : {y : EuclideanSpace ℝ (Fin N) // y ∈ G' ∧ P.starProjection y = a},
              φ (p y) * ENNReal.ofReal (θ y)) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by gcongr
    _ ≤ ENNReal.ofReal (c₀ * ε) + ENNReal.ofReal ((1 + L ^ 2) ^ ((n : ℝ) / 2)) *
          ((k₀ : ℝ≥0∞) * ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), φ a
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))) := by gcongr
    _ = _ := by rw [mul_assoc]

private theorem flat_claim :
    ∀ (N n : ℕ) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ₀ : ℝ) (W : ℕ → Varifold n (ball (0 : EuclideanSpace ℝ (Fin N)) 5)), 0 < θ₀ → (∀ k, (W k).isIntegral) → ∀ hW : (∀ k, (W k).hasLocallyBoundedFirstVariation), Tendsto (fun k ↦ (W k).totalVariationMeasure (hW k) (ball (0 : EuclideanSpace ℝ (Fin N)) 5)) atTop (𝓝 0) → (∀ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), tsupport f ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 5 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) → Tendsto (fun k ↦ ∫ z, f z ∂(W k).toMeasure) atTop (𝓝 (θ₀ * ∫ z, f z ∂(planeVarifoldMeasure P)))) → ∃ δbar c₀ I₀ : ℝ, 0 < δbar ∧ 0 ≤ c₀ ∧ 0 < I₀ ∧ ∀ (δ : ℝ) (k₀ : ℕ), 0 < δ → δ ≤ δbar → (1 + δ) * (θ₀ + δ) + δ < k₀ + 1 → 4 * δ ^ 4 ≤ (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal → θ₀ * I₀ ≤ c₀ * δ ^ 4 + (1 + (4 * δ ^ 4 / (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal) ^ 2) ^ ((n : ℝ) / 2) * k₀ * I₀ := by
  intro N n P θ₀ W hθ₀ hint hlbfv hvar hconv
  have hωne : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := by
    exact realUnitBallVolume_ne_top _ _
  have hωpos : 0 < (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal := by
    exact ENNReal.toReal_pos (realUnitBallVolume_pos (Nat.cast_nonneg n)).ne' (realUnitBallVolume_ne_top _ _)
  set ω := (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal with hω
  have hωeq : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) = ENNReal.ofReal ω := (ENNReal.ofReal_toReal hωne).symm
  set Λ : ℝ := θ₀ * ω * 3 ^ n + 1 with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have : 0 ≤ θ₀ * ω * 3 ^ n := by positivity
    linarith
  obtain ⟨δbar₁, c₀, hδbar₁, hc₀, hcore⟩ :=
    good_mass_estimate N n Λ hΛ1
  set ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun a => max 0 (min 1 (2 - 4 * ‖a‖)) with hψdef
  have hψcont : Continuous ψ := by
    simp only [hψdef]; fun_prop
  have hψ0 : ∀ a, 0 ≤ ψ a := fun a => le_max_left _ _
  have hψ1 : ∀ a, ψ a ≤ 1 := fun a => max_le zero_le_one (min_le_left _ _)
  have hψzero : ∀ a, 1 / 2 ≤ ‖a‖ → ψ a = 0 := by
    intro a ha
    simp only [hψdef]
    apply max_eq_left
    exact (min_le_right _ _).trans (by linarith)
  have hψone : ∀ a, ‖a‖ ≤ 1 / 4 → ψ a = 1 := by
    intro a ha
    simp only [hψdef]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hplane_meas : MeasurableSet (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) :=
    (Submodule.closed_of_finiteDimensional _).measurableSet
  have h0mem : (0 : EuclideanSpace ℝ (Fin N)) ∈ P.toSubmodule := P.toSubmodule.zero_mem
  have hballfin : ∀ r : ℝ, 0 < r →
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ((P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 r) ≠ ∞ := by
    intro r hr
    rw [(plane_measure_ball N n P 0 r h0mem hr).1]
    exact ENNReal.mul_ne_top hωne (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hψle_ind : ∀ a, ψ a ≤ (closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)).indicator 1 a := by
    intro a
    by_cases ha : a ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)
    · rw [indicator_of_mem ha]; exact hψ1 a
    · rw [indicator_of_notMem ha]
      have : 1 / 2 ≤ ‖a‖ := by
        rw [mem_closedBall, dist_zero_right, not_le] at ha; exact ha.le
      rw [hψzero a this]
  have hψint : IntegrableOn ψ (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) μHE[n] := by
    have hfin : ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))))
        (closedBall 0 (1 / 2)) ≠ ∞ := by
      rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
      exact hballfin _ (by norm_num)
    refine Integrable.mono' (g := (closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)).indicator 1) ?_
      hψcont.aestronglyMeasurable ?_
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const hfin)
    · exact Eventually.of_forall (fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 a)]; exact hψle_ind a)
  set I₀ := ∫ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), ψ a ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))
    with hI₀def
  have hI₀pos : 0 < I₀ := by
    have hle : ∀ a, (closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 4)).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) a
        ≤ ψ a := by
      intro a
      by_cases ha : a ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 4)
      · rw [indicator_of_mem ha, hψone a (by simpa [mem_closedBall, dist_zero_right] using ha)]
        rfl
      · rw [indicator_of_notMem ha]; exact hψ0 a
    have h1 : ∫ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 4)).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) a
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ≤ I₀ :=
      integral_mono_of_nonneg
        (Eventually.of_forall (fun a => indicator_nonneg (fun _ _ => zero_le_one) a))
        hψint (Eventually.of_forall hle)
    have h2 : ∫ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))),
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 4)).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) a
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) = ω * (1 / 4) ^ n := by
      rw [integral_indicator_one measurableSet_closedBall, Measure.real,
        Measure.restrict_apply measurableSet_closedBall, inter_comm,
        (plane_measure_ball N n P 0 (1 / 4) h0mem (by norm_num)).1,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]
    have h3 : 0 < ω * (1 / 4 : ℝ) ^ n := by positivity
    linarith
  refine ⟨min δbar₁ 1, c₀, I₀, lt_min hδbar₁ one_pos, hc₀, hI₀pos, ?_⟩
  intro δ k₀ hδ hδbar hk hω4
  have hδ1 : δ ≤ 1 := hδbar.trans (min_le_right _ _)
  have hδbar1 : δ ≤ δbar₁ := hδbar.trans (min_le_left _ _)
  set ε : ℝ := δ ^ 4 with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := pow_le_one₀ hδ.le hδ1
  set χ : ℝ → ℝ := fun t => max 0 (min 1 (2 - 2 * t / ε)) with hχdef
  have hχcont : Continuous χ := by
    simp only [hχdef]; fun_prop
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => le_max_left _ _
  have hχ1 : ∀ t, χ t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have hχzero : ∀ t, ε ≤ t → χ t = 0 := by
    intro t ht
    simp only [hχdef]
    apply max_eq_left
    refine (min_le_right _ _).trans ?_
    have : 2 ≤ 2 * t / ε := by rw [le_div_iff₀ hε]; linarith
    linarith
  have hχzero' : χ 0 = 1 := by simp [hχdef]
  set p := P.starProjection with hpdef
  have hpcont : Continuous p := by
    simp only [hpdef]
    unfold Grassmannian.starProjection
    exact (P.starProjection).continuous_of_finiteDimensional
  set g₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun y => ψ (p y) * χ ‖y - p y‖ with hg₀def
  have hg₀cont : Continuous g₀ := by
    simp only [hg₀def]
    exact (hψcont.comp hpcont).mul (hχcont.comp (continuous_id.sub hpcont).norm)
  have hg₀0 : ∀ y, 0 ≤ g₀ y := fun y => mul_nonneg (hψ0 _) (hχ0 _)
  have hg₀le : ∀ y, g₀ y ≤ ψ (p y) := fun y => mul_le_of_le_one_right (hψ0 _) (hχ1 _)
  have hg₀1 : ∀ y, g₀ y ≤ 1 := fun y => (hg₀le y).trans (hψ1 _)
  have hg₀supp : ∀ y, g₀ y ≠ 0 → ‖p y‖ < 1 / 2 ∧ ‖y - p y‖ < ε := by
    intro y hy
    constructor
    · by_contra h
      push Not at h
      apply hy
      simp only [hg₀def]
      rw [hψzero _ h, zero_mul]
    · by_contra h
      push Not at h
      apply hy
      simp only [hg₀def]
      rw [hχzero _ h, mul_zero]
  have hg₀ball : ∀ y, g₀ y ≠ 0 → y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hg₀supp y hy
    rw [mem_closedBall, dist_zero_right]
    calc ‖y‖ = ‖p y + (y - p y)‖ := by congr 1; abel
      _ ≤ ‖p y‖ + ‖y - p y‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have hg₀tsupp : tsupport g₀ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 :=
    closure_minimal (fun y hy => hg₀ball y hy) isClosed_closedBall
  have hg₀cs : HasCompactSupport g₀ :=
    HasCompactSupport.intro (isCompact_closedBall 0 2)
      (fun y hy => by by_contra h; exact hy (hg₀ball y h))
  have hg₀sub5 : tsupport g₀ ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 5 :=
    hg₀tsupp.trans (closedBall_subset_ball (by norm_num))
  have hg₀plane : EqOn g₀ ψ (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) := by
    intro a ha
    have hpa : p a = a := P.toSubmodule.starProjection_eq_self_iff.2 ha
    simp only [hg₀def, hpa, sub_self, norm_zero, hχzero', mul_one]
  have hlim := tendsto_weight_integral N n P θ₀ W hconv g₀ hg₀cont hg₀cs
    hg₀sub5
  rw [setIntegral_congr_fun hplane_meas hg₀plane] at hlim
  obtain ⟨η, hη0, hη1, hηΛ⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ θ₀ * ω * (3 + η) ^ n < Λ := by
    have hc : Continuous (fun η : ℝ => θ₀ * ω * (3 + η) ^ n) := by fun_prop
    have hlt : θ₀ * ω * (3 + 0) ^ n < Λ := by rw [add_zero, hΛ]; linarith
    have hev1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), θ₀ * ω * (3 + η) ^ n < Λ :=
      (tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)).eventually (gt_mem_nhds hlt)
    have hev2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < 1 :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) (fun η h => h.2)
    obtain ⟨η, ⟨h1, h2⟩, h3⟩ := ((hev1.and hev2).and self_mem_nhdsWithin).exists
    exact ⟨η, h3, h2, h1⟩
  have hi : ∀ᶠ k in atTop, (W k).weight (ball (0 : EuclideanSpace ℝ (Fin N)) 3) ≤ ENNReal.ofReal Λ := by
    have hO : ball (0 : EuclideanSpace ℝ (Fin N)) (3 + η) ⊆ ball 0 5 := ball_subset_ball (by linarith)
    have hK : closedBall (0 : EuclideanSpace ℝ (Fin N)) 3 ⊆ ball 0 (3 + η) :=
      closedBall_subset_ball (by linarith)
    have hmeasO : ENNReal.ofReal θ₀ * (μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))
        ((P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ ball 0 (3 + η)) < ENNReal.ofReal Λ := by
      rw [(plane_measure_ball N n P 0 (3 + η) h0mem (by linarith)).2, hωeq,
        ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul hωpos.le,
        ← ENNReal.ofReal_mul hθ₀.le, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      calc θ₀ * (ω * (3 + η) ^ n) = θ₀ * ω * (3 + η) ^ n := by ring
        _ < Λ := hηΛ
    filter_upwards [eventually_weight_lt_of_isCompact N n P θ₀ W hθ₀ hconv
      _ _ _ (isCompact_closedBall 0 3) isOpen_ball hK hO hmeasO] with k hk
    exact (measure_mono ball_subset_closedBall).trans hk.le
  have hii : ∀ᶠ k in atTop,
      (W k).totalVariationMeasure (hlbfv k) (ball (0 : EuclideanSpace ℝ (Fin N)) 3) < ENNReal.ofReal (ε ^ 2) := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
    filter_upwards [hvar.eventually_lt_const hpos] with k hk
    exact (measure_mono (ball_subset_ball (by norm_num))).trans_lt hk
  have hiii := eventually_tilt_excess_lt N n P θ₀ W hconv (ε ^ 2) (by positivity)
  have hiv := eventually_weight_closedBall_le N n P θ₀ W hθ₀ hconv δ hδ
  have hψlint : ∫⁻ a in (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), ENNReal.ofReal (ψ a)
      ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) = ENNReal.ofReal I₀ :=
    (ofReal_integral_eq_lintegral_ofReal hψint (Eventually.of_forall hψ0)).symm
  have hev : ∀ᶠ k in atTop, ∫ x, g₀ x ∂(W k).weight ≤
      c₀ * ε + (1 + (4 * ε / ω) ^ 2) ^ ((n : ℝ) / 2) * k₀ * I₀ := by
    filter_upwards [hi, hii, hiii, hiv] with k h1 h2 h3 h4
    have hm0 : 0 ≤ θ₀ + δ := by linarith
    have hkey := hcore δ ε (θ₀ + δ) k₀ hδ hδbar1 hε le_rfl hε1 hω4 hm0 hk
      (ball (0 : EuclideanSpace ℝ (Fin N)) 5) (W k) P
      (fun y => ENNReal.ofReal (g₀ y)) (fun a => ENNReal.ofReal (ψ a))
      (ball_subset_ball (by norm_num)) (hint k) (hlbfv k) h1 h2 h3
      (fun a ha ha1 => h4 a ha ha1.le)
      (ENNReal.measurable_ofReal.comp hg₀cont.measurable)
      (fun y => ENNReal.ofReal_le_one.2 (hg₀1 y))
      (fun y => ENNReal.ofReal_le_ofReal (hg₀le y))
      (fun y hy => by
        have hy' : g₀ y ≠ 0 := fun h => hy (by simp [h])
        obtain ⟨h1, h2⟩ := hg₀supp y hy'
        exact ⟨by linarith, h2⟩)
    rw [hψlint, ← hω] at hkey
    have hint_g : ∫ x, g₀ x ∂(W k).weight =
        (∫⁻ x, ENNReal.ofReal (g₀ x) ∂(W k).weight).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg₀0)
        hg₀cont.aestronglyMeasurable
    rw [hint_g]
    have hQ : 0 ≤ (1 + (4 * ε / ω) ^ 2) ^ ((n : ℝ) / 2) := by positivity
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    refine hkey.trans (le_of_eq ?_)
    have hQk : 0 ≤ (1 + (4 * ε / ω) ^ 2) ^ ((n : ℝ) / 2) * (k₀ : ℝ) := by positivity
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hQk,
      ENNReal.ofReal_mul hQ, ENNReal.ofReal_natCast]
  exact le_of_tendsto hlim hev

theorem flat_limit_integer_multiplicity :
    ∀ (N n : ℕ) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ₀ : ℝ) (W : ℕ → Varifold n (ball (0 : EuclideanSpace ℝ (Fin N)) 5)), 0 < θ₀ → (∀ k, (W k).isIntegral) → ∀ hW : (∀ k, (W k).hasLocallyBoundedFirstVariation), Tendsto (fun k ↦ (W k).totalVariationMeasure (hW k) (ball (0 : EuclideanSpace ℝ (Fin N)) 5)) atTop (𝓝 0) → (∀ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), tsupport f ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 5 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) → Tendsto (fun k ↦ ∫ z, f z ∂(W k).toMeasure) atTop (𝓝 (θ₀ * ∫ z, f z ∂(planeVarifoldMeasure P)))) → ∃ m : ℕ, θ₀ = m := by
  intro N n P θ₀ W hθ₀ hint hbfv hvar hconv
  obtain ⟨δbar, c₀, I₀, hδbar, -, hI₀, hclaim⟩ :=
    flat_claim N n P θ₀ W hθ₀ hint hbfv hvar hconv
  refine ⟨⌊θ₀⌋₊, le_antisymm ?_ (Nat.floor_le hθ₀.le)⟩
  set k₀ : ℕ := ⌊θ₀⌋₊
  have hk₀ : θ₀ < k₀ + 1 := Nat.lt_floor_add_one θ₀
  have hω : 0 < (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal :=
    ENNReal.toReal_pos (realUnitBallVolume_pos (Nat.cast_nonneg n)).ne' (realUnitBallVolume_ne_top _ _)
  have hF : Tendsto (fun δ : ℝ ↦ c₀ * δ ^ 4 +
      (1 + (4 * δ ^ 4 / (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal) ^ 2) ^ ((n : ℝ) / 2) * k₀ * I₀)
      (𝓝[>] 0) (𝓝 (k₀ * I₀)) := by
    have hcont : Continuous fun δ : ℝ ↦ c₀ * δ ^ 4 +
        (1 + (4 * δ ^ 4 / (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal) ^ 2) ^ ((n : ℝ) / 2) * k₀ * I₀ := by
      refine (continuous_const.mul (continuous_pow 4)).add
        (((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr ?_).mul continuous_const).mul
          continuous_const)
      positivity
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  have hG : Tendsto (fun δ : ℝ ↦ (1 + δ) * (θ₀ + δ) + δ) (𝓝 0) (𝓝 θ₀) := by
    have h : Continuous fun δ : ℝ ↦ (1 + δ) * (θ₀ + δ) + δ := by fun_prop
    simpa using h.tendsto 0
  have h4 : Tendsto (fun δ : ℝ ↦ 4 * δ ^ 4) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun δ : ℝ ↦ 4 * δ ^ 4 := by fun_prop
    simpa using h.tendsto 0
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), θ₀ * I₀ ≤ c₀ * δ ^ 4 +
      (1 + (4 * δ ^ 4 / (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal) ^ 2) ^ ((n : ℝ) / 2) * k₀ * I₀ := by
    have e₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 + δ) * (θ₀ + δ) + δ < k₀ + 1 :=
      nhdsWithin_le_nhds (hG.eventually_lt_const hk₀)
    have e₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 4 * δ ^ 4 < (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal :=
      nhdsWithin_le_nhds (h4.eventually_lt_const hω)
    filter_upwards [Ioo_mem_nhdsGT hδbar, e₁, e₂] with δ hδ h₁ h₂
    exact hclaim δ k₀ hδ.1 hδ.2.le h₁ h₂.le
  exact le_of_mul_le_mul_right (ge_of_tendsto hF hev) hI₀

end DifferentialGeometry.Analysis.GeometricMeasure.Compactness
