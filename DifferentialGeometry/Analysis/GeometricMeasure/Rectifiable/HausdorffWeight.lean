/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.TangentGraphCover
public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.Formula
public import DifferentialGeometry.Analysis.GeometricMeasure.Density.HausdorffComparison
public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.AreaNormalization
public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.LipschitzImage

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal CompactlySupported Pointwise

namespace DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure

private theorem densityQuotient_eq {N : ℕ} (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) (ρ : ℝ) :
    dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x ρ =
      μ (closedBall x ρ) /
        (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n) := by
  rw [dimensionalDensityQuotient, univ_inter, ENNReal.rpow_natCast]
  rfl

private theorem hasDimensionalDensityAt_iff_tendsto {N : ℕ} (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (θ : ℝ≥0∞) :
    HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x θ ↔
      Tendsto (fun r ↦ μ (closedBall x r) /
        (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n)) (𝓝[>] 0) (𝓝 θ) :=
  Iff.of_eq (congrArg (fun f ↦ Tendsto f (𝓝[>] 0) (𝓝 θ))
    (funext fun r ↦ densityQuotient_eq n μ x r))

private theorem euclideanHausdorffMeasure_image_le_of_lipschitzOn {N : ℕ} (n : ℕ)
    {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {s : Set (EuclideanSpace ℝ (Fin N))} (hf : LipschitzOnWith K f s) :
    (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (f '' s) ≤
      (K : ℝ≥0∞) ^ n * (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) s := by
  have h := normalizedHausdorffMeasureReal_image_le (n : ℝ) (Nat.cast_nonneg n) s f K hf
  rwa [normalizedHausdorffMeasureReal_nat_eq_euclideanHausdorffMeasure, ENNReal.rpow_natCast] at h

private theorem exists_measurable_density_representative :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) [SFinite μ],
      ∃ g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, Measurable g ∧
        ∀ (x : EuclideanSpace ℝ (Fin N)) (t : ℝ≥0∞),
          HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x t →
            g x = t := by
  intro N n μ _
  have hball : ∀ r : ℝ, Measurable fun x : EuclideanSpace ℝ (Fin N) ↦ μ (closedBall x r) :=
    fun r ↦ measurable_measure_prodMk_left (ν := μ)
      (s := {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) | dist p.2 p.1 ≤ r})
      (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hratio : ∀ r : ℝ, Measurable fun x ↦
      dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x r := by
    intro r
    have h := (hball r).div_const
      (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n)
    convert h using 1
    ext x
    rw [densityQuotient_eq]
  refine ⟨fun x ↦ liminf (fun k : ℕ ↦ dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ)
      (Nat.cast_nonneg n) univ x (1 / ((k : ℝ) + 1))) atTop,
    Measurable.liminf fun k ↦ hratio _, fun x t ht ↦ ?_⟩
  have hρ : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun _ ↦ Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩
  exact (ht.comp hρ).liminf_eq

private theorem mul_hausdorff_le_of_upper_density :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (W A : Set (EuclideanSpace ℝ (Fin N)))
      (t : ℝ≥0∞), IsOpen W → A ⊆ W →
      (∀ x ∈ A, t ≤ limsup (dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ)
        (Nat.cast_nonneg n) univ x) (𝓝[>] 0)) → t * μHE[n] A ≤ μ W := by
  intro N n μ W A t hW hAW hden
  have hcar : borel (EuclideanSpace ℝ (Fin N)) ≤ μ.toOuterMeasure.caratheodory := by
    rw [← BorelSpace.measurable_eq]
    exact le_toOuterMeasure_caratheodory μ
  have h := mul_hausdorffOuterMeasure_le_of_le_dimensionalUpperDensity μ.toOuterMeasure hcar
    (Nat.cast_nonneg n) A W t fun x hx ↦ by
      obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.1 hW x (hAW hx)
      refine (hden x hx).trans_eq (limsup_congr ?_)
      filter_upwards [Ioo_mem_nhdsGT hR] with ρ hρ
      rw [dimensionalDensityQuotient, dimensionalDensityQuotient, univ_inter,
        inter_eq_right.2 ((closedBall_subset_ball hρ.2).trans hRW)]
  rwa [← normalizedHausdorffMeasureReal_toOuterMeasure (Nat.cast_nonneg n),
    normalizedHausdorffMeasureReal_nat_eq_euclideanHausdorffMeasure] at h

private theorem ae_hasDensity_one_of_subset_plane :
    ∀ (N n : ℕ) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (T : Set (EuclideanSpace ℝ (Fin N))), T ⊆ (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) → ∃ Z : Set (EuclideanSpace ℝ (Fin N)), (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) Z = 0 ∧ ∀ a ∈ T, a ∉ Z → HasDimensionalDensityAt ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict T).toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ a 1 := by
  intro N n P T hT
  obtain ⟨ι, hι, hsurj⟩ : ∃ ι : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N), Isometry ι ∧
      ∀ a ∈ (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), ∃ y, ι y = a := by
    let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] P.toSubmodule :=
      ((stdOrthonormalBasis ℝ P.toSubmodule).reindex (finCongr P.finrank_eq)).repr.symm
    exact ⟨P.toSubmodule.subtypeₗᵢ.comp e.toLinearIsometry, LinearIsometry.isometry _,
      fun a ha ↦ ⟨e.symm ⟨a, ha⟩, by simp⟩⟩
  have hmeas : ∀ B : Set (EuclideanSpace ℝ (Fin n)),
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (ι '' B) = volume B := fun B ↦ by
    rw [hι.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  have himg : ∀ y s, ι '' (ι ⁻¹' T ∩ closedBall y s) = closedBall (ι y) s ∩ T := by
    intro y s
    ext a
    constructor
    · rintro ⟨z, ⟨hzT, hz⟩, rfl⟩
      exact ⟨mem_closedBall.mpr ((hι.dist_eq z y).trans_le (mem_closedBall.mp hz)), hzT⟩
    · rintro ⟨ha, haT⟩
      obtain ⟨z, rfl⟩ := hsurj a (hT haT)
      exact ⟨z, ⟨haT, mem_closedBall.mpr ((hι.dist_eq z y).symm.trans_le (mem_closedBall.mp ha))⟩,
        rfl⟩
  obtain ⟨E, hbad, hEm, hE0⟩ := exists_measurable_superset_of_null (ae_iff.mp
    (Besicovitch.ae_tendsto_measure_inter_div (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (ι ⁻¹' T)))
  rw [Measure.restrict_apply hEm] at hE0
  refine ⟨ι '' (E ∩ ι ⁻¹' T), (hmeas _).trans hE0, ?_⟩
  intro a haT haZ
  obtain ⟨y, rfl⟩ := hsurj a (hT haT)
  have hy : Tendsto (fun r ↦ volume (ι ⁻¹' T ∩ closedBall y r) / volume (closedBall y r))
      (𝓝[>] 0) (𝓝 1) := by
    by_contra h
    exact haZ ⟨y, ⟨hbad h, haT⟩, rfl⟩
  refine hy.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [densityQuotient_eq, Measure.restrict_apply measurableSet_closedBall, ← himg y s, hmeas,
    Measure.addHaar_closedBall volume y hs.le, finrank_euclideanSpace_fin, ENNReal.ofReal_pow hs.le,
    volume_ball_zero_one_eq_realUnitBallVolume, mul_comm (ENNReal.ofReal s ^ n)]

private theorem hausdorffMeasure_lipschitz_graph_compare :
    ∀ (N n : ℕ) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (L : ℝ) (S : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ L → (∀ y ∈ S, ∀ z ∈ S, ‖(y - z) - P.starProjection (y - z)‖ ≤ L * ‖P.starProjection (y - z)‖) → (∀ x ∈ S, ∀ r : ℝ, (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ((P.starProjection '' S) ∩ closedBall (P.starProjection x) (r / Real.sqrt (1 + L ^ 2))) ≤ (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (S ∩ closedBall x r) ∧ (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (S ∩ closedBall x r) ≤ ENNReal.ofReal (Real.sqrt (1 + L ^ 2)) ^ n * (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ((P.starProjection '' S) ∩ closedBall (P.starProjection x) r)) ∧ ∀ Y : Set (EuclideanSpace ℝ (Fin N)), (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (S ∩ P.starProjection ⁻¹' Y) ≤ ENNReal.ofReal (Real.sqrt (1 + L ^ 2)) ^ n * (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) Y := by
  intro N n P L S hL hgraph
  have hβ0 : 0 < Real.sqrt (1 + L ^ 2) :=
    one_pos.trans_le (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg L)))
  have hsub : ∀ u v : EuclideanSpace ℝ (Fin N),
      P.starProjection (u - v) = P.starProjection u - P.starProjection v :=
    fun u v ↦ map_sub P.starProjection u v
  have hpyth : ∀ v : EuclideanSpace ℝ (Fin N),
      ‖v‖ ^ 2 = ‖P.starProjection v‖ ^ 2 + ‖v - P.starProjection v‖ ^ 2 := by
    intro v
    have horth : inner ℝ (P.starProjection v) (v - P.starProjection v) = 0 := by
      rw [real_inner_comm]
      exact P.toSubmodule.starProjection_inner_eq_zero v _
        (P.toSubmodule.starProjection_apply_mem v)
    have h := norm_add_sq_real (P.starProjection v) (v - P.starProjection v)
    rw [horth, add_sub_cancel] at h
    linarith
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin N), ‖P.starProjection v‖ ≤ ‖v‖ := by
    intro v
    have h := hpyth v
    nlinarith [norm_nonneg v, norm_nonneg (P.starProjection v),
      sq_nonneg ‖v - P.starProjection v‖]
  have hlip : ∀ A : Set (EuclideanSpace ℝ (Fin N)), LipschitzOnWith 1 (P).starProjection A := by
    refine fun A ↦ LipschitzOnWith.mk_one fun u _ v _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← hsub]
    exact hnorm (u - v)
  have hkey : ∀ y ∈ S, ∀ z ∈ S, ‖y - z‖ ≤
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
  have hinj : InjOn (P).starProjection S := by
    intro y hy z hz hyz
    have h := hkey y hy z hz
    rw [hyz, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hleft : ∀ y ∈ S,
      Function.invFunOn (P).starProjection S (P.starProjection y) = y :=
    fun y hy ↦ hinj.leftInvOn_invFunOn hy
  have hinv : LipschitzOnWith (Real.toNNReal (Real.sqrt (1 + L ^ 2)))
      (Function.invFunOn (P).starProjection S) (P.starProjection '' S) := by
    refine LipschitzOnWith.of_dist_le' ?_
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [hleft y hy, hleft z hz, dist_eq_norm, dist_eq_norm]
    exact hkey y hy z hz
  have hb : ∀ Y : Set (EuclideanSpace ℝ (Fin N)), (μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))
      (S ∩ P.starProjection ⁻¹' Y) ≤
        ENNReal.ofReal (Real.sqrt (1 + L ^ 2)) ^ n * (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) Y := by
    intro Y
    calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (S ∩ P.starProjection ⁻¹' Y)
        = (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (Function.invFunOn (P).starProjection S ''
            (P.starProjection '' (S ∩ P.starProjection ⁻¹' Y))) := by
          rw [hinj.invFunOn_image inter_subset_left]
      _ ≤ ENNReal.ofReal (Real.sqrt (1 + L ^ 2)) ^ n * (μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))
            (P.starProjection '' (S ∩ P.starProjection ⁻¹' Y)) :=
          euclideanHausdorffMeasure_image_le_of_lipschitzOn n
            (hinv.mono (image_mono inter_subset_left))
      _ ≤ ENNReal.ofReal (Real.sqrt (1 + L ^ 2)) ^ n * (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) Y := by
          gcongr
          exact (image_mono inter_subset_right).trans (image_preimage_subset _ _)
  refine ⟨fun x hx r ↦ ⟨?_, ?_⟩, hb⟩
  · have hsubset : P.starProjection '' S ∩
        closedBall (P.starProjection x) (r / Real.sqrt (1 + L ^ 2)) ⊆
          P.starProjection '' (S ∩ closedBall x r) := by
      rintro _ ⟨⟨z, hz, rfl⟩, hzr⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      rw [mem_closedBall, dist_eq_norm] at hzr ⊢
      calc ‖z - x‖
          ≤ Real.sqrt (1 + L ^ 2) * ‖P.starProjection z - P.starProjection x‖ :=
            hkey z hz x hx
        _ ≤ Real.sqrt (1 + L ^ 2) * (r / Real.sqrt (1 + L ^ 2)) :=
            mul_le_mul_of_nonneg_left hzr hβ0.le
        _ = r := mul_div_cancel₀ r hβ0.ne'
    calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (P.starProjection '' S ∩
          closedBall (P.starProjection x) (r / Real.sqrt (1 + L ^ 2)))
        ≤ (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (P.starProjection '' (S ∩ closedBall x r)) :=
          measure_mono hsubset
      _ ≤ ((1 : NNReal) : ℝ≥0∞) ^ n * (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (S ∩ closedBall x r) :=
          euclideanHausdorffMeasure_image_le_of_lipschitzOn n (hlip _)
      _ = (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (S ∩ closedBall x r) := by
          rw [ENNReal.coe_one, one_pow, one_mul]
  · have hsubset : S ∩ closedBall x r ⊆ S ∩ P.starProjection ⁻¹'
        (P.starProjection '' S ∩ closedBall (P.starProjection x) r) := by
      rintro z ⟨hz, hzr⟩
      refine ⟨hz, mem_image_of_mem _ hz, ?_⟩
      rw [mem_closedBall, dist_eq_norm] at hzr ⊢
      rw [← hsub]
      exact (hnorm (z - x)).trans hzr
    exact (measure_mono hsubset).trans (hb _)

private theorem ae_density_bounds_of_lipschitz_graph :
    ∀ (N n : ℕ) (A Γ : Set (EuclideanSpace ℝ (Fin N))) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (L : ℝ), μHE[n] A ≠ ∞ → NullMeasurableSet A μHE[n] → 0 ≤ L → IsClosed Γ → (∀ y ∈ Γ, ∀ z ∈ Γ, ‖(y - z) - P.starProjection (y - z)‖ ≤ L * ‖P.starProjection (y - z)‖) → ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict A).restrict Γ, (ENNReal.ofReal (Real.sqrt (1 + L ^ 2)) ^ n)⁻¹ ≤ liminf (dimensionalDensityQuotient ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict A).toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x) (𝓝[>] 0) ∧ limsup (dimensionalDensityQuotient ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict A).toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x) (𝓝[>] 0) ≤ ENNReal.ofReal (Real.sqrt (1 + L ^ 2)) ^ n := by
  intro N n A Γ P L hA hAm hL hΓ hgraph
  set H : Measure (EuclideanSpace ℝ (Fin N)) := (μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))
  set β : ℝ := Real.sqrt (1 + L ^ 2)
  set c : ℝ≥0∞ := ENNReal.ofReal β ^ n with hc
  set ω : ℝ≥0∞ := realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)
  set lam : Measure (EuclideanSpace ℝ (Fin N)) := H.restrict A with hlam
  have hβ0 : 0 < β := Real.sqrt_pos.2 (by positivity)
  have hc0 : c ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hβ0).ne'
  have hctop : c ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have : IsFiniteMeasure lam := isFiniteMeasure_restrict.2 hA
  set Ac : Set (EuclideanSpace ℝ (Fin N)) := A ∩ Γ with hAc
  set T : Set (EuclideanSpace ℝ (Fin N)) := P.starProjection '' Ac
  have hTP : T ⊆ (P.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) := by
    rintro _ ⟨y, -, rfl⟩
    exact P.toSubmodule.starProjection_apply_mem y
  obtain ⟨Z, hZ0, hZ⟩ := ae_hasDensity_one_of_subset_plane N n P T hTP
  obtain ⟨hball, hpre⟩ := hausdorffMeasure_lipschitz_graph_compare N n P L Ac hL
    (fun y hy z hz ↦ hgraph y hy.2 z hz.2)
  have hX0 : H (Ac ∩ P.starProjection ⁻¹' Z) = 0 := by
    have h := hpre Z
    rw [hZ0, mul_zero] at h
    exact le_antisymm h bot_le
  have hbes := Besicovitch.ae_tendsto_measure_inter_div lam Γ
  have hrr : lam.restrict Γ = H.restrict (Γ ∩ A) := Measure.restrict_restrict hΓ.measurableSet
  have hmem : ∀ᵐ x ∂lam.restrict Γ, x ∈ Γ ∩ A := by
    rw [hrr]
    exact ae_restrict_mem₀ (hΓ.measurableSet.nullMeasurableSet.inter hAm)
  have hnotX : ∀ᵐ x ∂lam.restrict Γ, x ∉ Ac ∩ P.starProjection ⁻¹' Z := by
    rw [hrr]
    exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hX0)
  filter_upwards [hbes, hmem, hnotX] with x hq hxm hxX
  have hxAc : x ∈ Ac := ⟨hxm.2, hxm.1⟩
  set a := P.starProjection x
  have hg : Tendsto (dimensionalDensityQuotient (H.restrict T).toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ a) (𝓝[>] 0) (𝓝 1) :=
    hZ a ⟨x, hxAc, rfl⟩ fun h ↦ hxX ⟨hxAc, h⟩
  have hgeq : ∀ s, dimensionalDensityQuotient (H.restrict T).toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ a s =
      H (T ∩ closedBall a s) / (ω * ENNReal.ofReal s ^ n) := by
    intro s
    rw [densityQuotient_eq, Measure.restrict_apply measurableSet_closedBall, inter_comm]
  have hkey : ∀ r, lam (Γ ∩ closedBall x r) = H (Ac ∩ closedBall x r) := by
    intro r
    rw [hlam, Measure.restrict_apply (hΓ.measurableSet.inter measurableSet_closedBall)]
    congr 1
    ext y
    simp only [mem_inter_iff, hAc]
    tauto
  constructor
  · have hdiv : Tendsto (fun r : ℝ ↦ r / β) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h : Tendsto (fun r : ℝ ↦ r / β) (𝓝 0) (𝓝 (0 / β)) := tendsto_id.div_const β
        rw [zero_div] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr using div_pos hr hβ0
    have hlim : Tendsto (fun r ↦ c⁻¹ * dimensionalDensityQuotient (H.restrict T).toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ a (r / β)) (𝓝[>] 0)
        (𝓝 (c⁻¹ * 1)) :=
      ENNReal.Tendsto.const_mul (hg.comp hdiv) (Or.inr (ENNReal.inv_ne_top.2 hc0))
    rw [mul_one] at hlim
    have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        c⁻¹ * dimensionalDensityQuotient (H.restrict T).toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ a (r / β) ≤ dimensionalDensityQuotient lam.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x r := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [hgeq]
      have hnorm : ω * ENNReal.ofReal r ^ n = c * (ω * ENNReal.ofReal (r / β) ^ n) := by
        have h : ENNReal.ofReal r = ENNReal.ofReal β * ENNReal.ofReal (r / β) := by
          rw [← ENNReal.ofReal_mul hβ0.le, mul_div_cancel₀ r hβ0.ne']
        rw [h, mul_pow, hc]
        ring
      have hnum : H (T ∩ closedBall a (r / β)) ≤ lam (closedBall x r) :=
        calc H (T ∩ closedBall a (r / β)) ≤ H (Ac ∩ closedBall x r) := (hball x hxAc r).1
          _ = lam (Γ ∩ closedBall x r) := (hkey r).symm
          _ ≤ lam (closedBall x r) := measure_mono inter_subset_right
      calc c⁻¹ * (H (T ∩ closedBall a (r / β)) / (ω * ENNReal.ofReal (r / β) ^ n))
          = H (T ∩ closedBall a (r / β)) / (c * (ω * ENNReal.ofReal (r / β) ^ n)) := by
            generalize H (T ∩ closedBall a (r / β)) = M
            generalize ω * ENNReal.ofReal (r / β) ^ n = D
            rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop)]
            ring
        _ = H (T ∩ closedBall a (r / β)) / (ω * ENNReal.ofReal r ^ n) := by rw [hnorm]
        _ ≤ lam (closedBall x r) / (ω * ENNReal.ofReal r ^ n) := by gcongr
        _ = dimensionalDensityQuotient lam.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x r :=
          (densityQuotient_eq _ _ _ _).symm
    calc c⁻¹ = liminf (fun r ↦ c⁻¹ * dimensionalDensityQuotient (H.restrict T).toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ a (r / β)) (𝓝[>] 0) :=
          hlim.liminf_eq.symm
      _ ≤ liminf (dimensionalDensityQuotient lam.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x) (𝓝[>] 0) := liminf_le_liminf hle
  · have hne : ∀ᶠ r in 𝓝[>] (0 : ℝ), lam (Γ ∩ closedBall x r) / lam (closedBall x r) ≠ 0 :=
      hq.eventually_ne one_ne_zero
    have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ), dimensionalDensityQuotient lam.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x r ≤
        (lam (Γ ∩ closedBall x r) / lam (closedBall x r))⁻¹ *
          (c * dimensionalDensityQuotient (H.restrict T).toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ a r) := by
      filter_upwards [hne] with r hr
      have hΓB0 : lam (Γ ∩ closedBall x r) ≠ 0 := by
        intro h
        apply hr
        rw [h, ENNReal.zero_div]
      have hΓBtop : lam (Γ ∩ closedBall x r) ≠ ∞ := measure_ne_top _ _
      have hBtop : lam (closedBall x r) ≠ ∞ := measure_ne_top _ _
      have hB0 : lam (closedBall x r) ≠ 0 := fun h ↦
        hΓB0 (measure_mono_null inter_subset_right h)
      have hinv : (lam (Γ ∩ closedBall x r) / lam (closedBall x r))⁻¹ =
          lam (closedBall x r) / lam (Γ ∩ closedBall x r) :=
        ENNReal.inv_div (Or.inl hBtop) (Or.inl hB0)
      have hBeq : lam (closedBall x r) =
          (lam (Γ ∩ closedBall x r) / lam (closedBall x r))⁻¹ * lam (Γ ∩ closedBall x r) := by
        rw [hinv, ENNReal.div_mul_cancel hΓB0 hΓBtop]
      rw [hgeq]
      calc dimensionalDensityQuotient lam.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x r = lam (closedBall x r) / (ω * ENNReal.ofReal r ^ n) :=
          densityQuotient_eq _ _ _ _
        _ = (lam (Γ ∩ closedBall x r) / lam (closedBall x r))⁻¹ * lam (Γ ∩ closedBall x r) /
              (ω * ENNReal.ofReal r ^ n) := by rw [← hBeq]
        _ ≤ (lam (Γ ∩ closedBall x r) / lam (closedBall x r))⁻¹ * (c * H (T ∩ closedBall a r)) /
              (ω * ENNReal.ofReal r ^ n) := by
            gcongr
            rw [hkey r]
            exact (hball x hxAc r).2
        _ = _ := by rw [mul_div_assoc, mul_div_assoc]
    have hlim : Tendsto (fun r ↦ (lam (Γ ∩ closedBall x r) / lam (closedBall x r))⁻¹ *
        (c * dimensionalDensityQuotient (H.restrict T).toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ a r)) (𝓝[>] 0) (𝓝 (1⁻¹ * (c * 1))) :=
      ENNReal.Tendsto.mul (tendsto_inv_iff.2 hq) (Or.inl (by simp))
        (ENNReal.Tendsto.const_mul hg (Or.inl one_ne_zero)) (Or.inl (by simp [hc0]))
    rw [inv_one, mul_one, one_mul] at hlim
    calc limsup (dimensionalDensityQuotient lam.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x) (𝓝[>] 0)
        ≤ limsup (fun r ↦ (lam (Γ ∩ closedBall x r) / lam (closedBall x r))⁻¹ *
            (c * dimensionalDensityQuotient (H.restrict T).toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ a r)) (𝓝[>] 0) := limsup_le_limsup hle
      _ = c := hlim.limsup_eq

private theorem ae_hasDensity_one_of_flat_covers :
    ∀ (N n : ℕ) (A : Set (EuclideanSpace ℝ (Fin N))), μHE[n] A ≠ ∞ → NullMeasurableSet A μHE[n] → (∀ L : ℝ, 0 < L → L ≤ 1 → ∃ C : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)) × Set (EuclideanSpace ℝ (Fin N))), C.Countable ∧ (∀ c ∈ C, IsClosed c.2 ∧ ∀ y ∈ c.2, ∀ z ∈ c.2, ‖(y - z) - c.1.starProjection (y - z)‖ ≤ L * ‖c.1.starProjection (y - z)‖) ∧ A ⊆ ⋃ c ∈ C, c.2) → ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict A, HasDimensionalDensityAt ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict A).toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x 1 := by
  intro N n A hA hAm hcov
  set lam : Measure (EuclideanSpace ℝ (Fin N)) := (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict A
  set c : ℕ → ℝ≥0∞ := fun l ↦ ENNReal.ofReal (Real.sqrt (1 + (1 / ((l : ℝ) + 1)) ^ 2)) ^ n
  have hstep : ∀ l : ℕ, ∀ᵐ x ∂lam, (c l)⁻¹ ≤ liminf (dimensionalDensityQuotient lam.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x) (𝓝[>] 0) ∧
      limsup (dimensionalDensityQuotient lam.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x) (𝓝[>] 0) ≤ c l := by
    intro l
    have hL0 : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
    have hL1 : 1 / ((l : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg l)) (by positivity)
    obtain ⟨C, hCc, hC, hAC⟩ := hcov _ hL0 hL1
    have hW : lam.restrict (⋃ c ∈ C, c.2) = lam :=
      Measure.restrict_eq_self_of_ae_mem ((ae_restrict_mem₀ hAm).mono fun x hx ↦ hAC hx)
    have h := (ae_restrict_biUnion_iff Prod.snd hCc _).2 fun c hcC ↦
      ae_density_bounds_of_lipschitz_graph N n A c.2 c.1 _ hA hAm hL0.le (hC c hcC).1
        (hC c hcC).2
    rwa [hW] at h
  have hlim : Tendsto c atTop (𝓝 1) := by
    have hcont : Continuous fun t : ℝ ↦ ENNReal.ofReal (Real.sqrt (1 + t ^ 2)) ^ n :=
      (ENNReal.continuous_pow n).comp (ENNReal.continuous_ofReal.comp
        (continuous_const.add (continuous_pow 2)).sqrt)
    have h := (hcont.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_one, ENNReal.ofReal_one, one_pow] at h
    exact h
  have hinv : Tendsto (fun l ↦ (c l)⁻¹) atTop (𝓝 1) := by
    have h := hlim.inv
    rwa [inv_one] at h
  filter_upwards [ae_all_iff.2 hstep] with x hx
  exact tendsto_of_le_liminf_of_limsup_le (le_of_tendsto' hinv fun l ↦ (hx l).1)
    (ge_of_tendsto' hlim fun l ↦ (hx l).2)

private theorem measure_null_of_hausdorff_null_of_ball_bound :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (A : Set (EuclideanSpace ℝ (Fin N))) (c : ℝ≥0∞) (δ : ℝ), c ≠ ∞ → 0 < δ → μHE[n] A = 0 → (∀ x ∈ A, ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → μ (closedBall x ρ) ≤ c * ENNReal.ofReal ρ ^ n) → μ A = 0 := by
  intro N n μ A c δ hc hδ hA hball
  have hH : (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) A = 0 := by
    rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
      mul_eq_zero] at hA
    rcases hA with h | h
    · exact absurd (by exact_mod_cast h) (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n)
    · exact h
  have hone : ∀ t : Set (EuclideanSpace ℝ (Fin N)), ediam t ≤ ENNReal.ofReal δ →
      μ (t ∩ A) ≤ c * ⨆ (_ : t.Nonempty), ediam t ^ n := by
    intro t ht
    rcases (t ∩ A).eq_empty_or_nonempty with h | ⟨x, hxt, hxA⟩
    · simp [h]
    rw [iSup_pos ⟨x, hxt⟩]
    have hfin : ediam t ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
    set d := (ediam t).toReal
    have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
    have hdδ : d ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ.le ht
    have hdeq : ENNReal.ofReal d = ediam t := ENNReal.ofReal_toReal hfin
    have hsub : ∀ r : ℝ, d ≤ r → t ∩ A ⊆ closedBall x r := by
      intro r hr y hy
      rw [mem_closedBall, dist_edist]
      exact (ENNReal.toReal_mono hfin (edist_le_ediam_of_mem hy.1 hxt)).trans hr
    rcases hd0.lt_or_eq with hdpos | hdzero
    · calc μ (t ∩ A) ≤ μ (closedBall x d) := measure_mono (hsub d le_rfl)
        _ ≤ c * ENNReal.ofReal d ^ n := hball x hxA d hdpos hdδ
        _ = c * ediam t ^ n := by rw [hdeq]
    · have hdiam0 : ediam t = 0 := by rw [← hdeq, ← hdzero, ENNReal.ofReal_zero]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        calc μ (t ∩ A) ≤ μ (closedBall x δ) := measure_mono (hsub δ (hdzero ▸ hδ.le))
          _ ≤ c * ENNReal.ofReal δ ^ 0 := hball x hxA δ hδ le_rfl
          _ = c * ediam t ^ 0 := by simp
      · rw [hdiam0, zero_pow hn.ne', mul_zero]
        have h1 : Tendsto (fun ρ : ℝ => ENNReal.ofReal ρ) (𝓝[>] 0) (𝓝 0) := by
          have := ENNReal.continuous_ofReal.tendsto 0
          rw [ENNReal.ofReal_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun ρ : ℝ => ENNReal.ofReal ρ ^ n) (𝓝[>] 0) (𝓝 0) := by
          have := ((ENNReal.continuous_pow n).tendsto 0).comp h1
          simpa [Function.comp_def, zero_pow hn.ne'] using this
        have h3 : Tendsto (fun ρ : ℝ => c * ENNReal.ofReal ρ ^ n) (𝓝[>] 0) (𝓝 0) := by
          simpa using ENNReal.Tendsto.const_mul h2 (Or.inr hc)
        refine ge_of_tendsto h3 ?_
        filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
        calc μ (t ∩ A) ≤ μ (closedBall x ρ) := measure_mono (hsub ρ (hdzero ▸ hρ.1.le))
          _ ≤ c * ENNReal.ofReal ρ ^ n := hball x hxA ρ hρ.1 hρ.2.le
  have hcover : ∀ ζ : ℝ≥0∞, 0 < ζ → ∃ t : ℕ → Set (EuclideanSpace ℝ (Fin N)), A ⊆ ⋃ k, t k ∧
      (∀ k, ediam (t k) ≤ ENNReal.ofReal δ) ∧ ∑' k, ⨆ (_ : (t k).Nonempty), ediam (t k) ^ n < ζ := by
    intro ζ hζ
    rw [Measure.hausdorffMeasure_apply] at hH
    have hle : (⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin N))) (_ : A ⊆ ⋃ k, t k)
        (_ : ∀ k, ediam (t k) ≤ ENNReal.ofReal δ),
          ∑' k, ⨆ (_ : (t k).Nonempty), ediam (t k) ^ (n : ℝ)) = 0 := by
      refine nonpos_iff_eq_zero.1 ?_
      rw [← hH]
      exact le_iSup₂_of_le (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ) le_rfl
    have hlt := hle ▸ hζ
    obtain ⟨t, ht⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hcov, ht⟩ := iInf_lt_iff.1 ht
    obtain ⟨hdiam, hsum⟩ := iInf_lt_iff.1 ht
    refine ⟨t, hcov, hdiam, ?_⟩
    simpa only [ENNReal.rpow_natCast] using hsum
  have key : ∀ ζ : ℝ≥0∞, 0 < ζ → μ A ≤ c * ζ := by
    intro ζ hζ
    obtain ⟨t, hcov, hdiam, hsum⟩ := hcover ζ hζ
    calc μ A ≤ μ (⋃ k, t k ∩ A) := by
          refine measure_mono fun y hy => ?_
          obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hy)
          exact mem_iUnion.2 ⟨k, hk, hy⟩
      _ ≤ ∑' k, μ (t k ∩ A) := measure_iUnion_le _
      _ ≤ ∑' k, c * ⨆ (_ : (t k).Nonempty), ediam (t k) ^ n :=
          ENNReal.tsum_le_tsum fun k => hone (t k) (hdiam k)
      _ = c * ∑' k, ⨆ (_ : (t k).Nonempty), ediam (t k) ^ n := ENNReal.tsum_mul_left
      _ ≤ c * ζ := by gcongr
  refine nonpos_iff_eq_zero.1 ?_
  rcases eq_or_ne c 0 with h0 | h0
  · simpa [h0] using key 1 one_pos
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have := key (ε / c) (ENNReal.div_pos (by exact_mod_cast hε.ne') hc)
    rw [ENNReal.mul_div_cancel h0 hc] at this
    simpa using this

private theorem exists_ball_bound_of_hasDensity :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (θ : ℝ≥0∞), θ ≠ ∞ → HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x θ → ∃ K j : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / ((j : ℝ) + 1) → μ (closedBall x ρ) ≤ (K : ℝ≥0∞) * ENNReal.ofReal ρ ^ n := by
  intro N n μ x θ hθ hdens
  have hω0 : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 :=
    (realUnitBallVolume_pos _).ne'
  have hωtop : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ :=
    realUnitBallVolume_ne_top _ _
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hθ
  obtain ⟨ε, hε, hεsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hdens (Iio_mem_nhds hm))
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (mem_Ioi.1 hε)
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hωtop)
  refine ⟨K, j, fun ρ hρ hρj ↦ ?_⟩
  have hlt : dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x ρ < m := hεsub ⟨hρ, hρj.trans_lt hj⟩
  rw [densityQuotient_eq] at hlt
  have hD0 : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n ≠ 0 :=
    mul_ne_zero hω0 (pow_ne_zero n (ENNReal.ofReal_pos.2 hρ).ne')
  have hDtop : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n ≠ ∞ :=
    ENNReal.mul_ne_top hωtop (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  calc μ (closedBall x ρ) ≤ m * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n) :=
        ((ENNReal.div_lt_iff (Or.inl hD0) (Or.inl hDtop)).1 hlt).le
    _ = m * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n := (mul_assoc _ _ _).symm
    _ ≤ K * ENNReal.ofReal ρ ^ n := mul_le_mul_left hK.le _

private theorem weight_null_of_hausdorff_null :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (Z : Set (EuclideanSpace ℝ (Fin N))), μHE[n] Z = 0 → (∀ x ∈ Z, ∃ θ : ℝ≥0∞, θ ≠ ∞ ∧ HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x θ) → μ Z = 0 := by
  intro N n μ Z hZ hdens
  let Zs : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun K j ↦ {x | x ∈ Z ∧ ∀ ρ : ℝ, 0 < ρ →
    ρ ≤ 1 / ((j : ℝ) + 1) → μ (closedBall x ρ) ≤ (K : ℝ≥0∞) * ENNReal.ofReal ρ ^ n}
  have hcover : Z ⊆ ⋃ (K : ℕ) (j : ℕ), Zs K j := fun x hx ↦ by
    obtain ⟨θ, hθ, hxθ⟩ := hdens x hx
    obtain ⟨K, j, hKj⟩ := exists_ball_bound_of_hasDensity N n μ x θ hθ hxθ
    exact mem_iUnion₂.2 ⟨K, j, hx, hKj⟩
  have hnull (K j : ℕ) : μ (Zs K j) = 0 :=
    measure_null_of_hausdorff_null_of_ball_bound N n μ (Zs K j) K (1 / ((j : ℝ) + 1))
      (ENNReal.natCast_ne_top K) Nat.one_div_pos_of_nat (measure_mono_null (fun _ hx ↦ hx.1) hZ)
      fun _ hx ↦ hx.2
  exact measure_mono_null hcover (measure_iUnion_null fun K ↦ measure_iUnion_null (hnull K))

private theorem exists_isOpen_superset_measure_lt :
    ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (U Z : Set (EuclideanSpace ℝ (Fin N))) (ζ : ℝ≥0∞), IsOpen U → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K ≠ ∞) → Z ⊆ U → μ Z = 0 → 0 < ζ → ∃ O : Set (EuclideanSpace ℝ (Fin N)), IsOpen O ∧ Z ⊆ O ∧ O ⊆ U ∧ μ O < ζ := by
  intro N μ U Z ζ hU hfin hZU hZ hζ
  have hrad : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U := by
    intro x hx
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hx
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hεU⟩
  choose! r hr using hrad
  have hcover : ⋃ x ∈ U, ball x (r x) = U := by
    apply Subset.antisymm
    · exact iUnion₂_subset fun x hx ↦ ball_subset_closedBall.trans (hr x hx).2
    · intro x hx
      exact mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (hr x hx).1⟩
  obtain ⟨T, hTU, hTc, hTcover⟩ :=
    TopologicalSpace.isOpen_biUnion_countable U (fun x ↦ ball x (r x)) (fun _ _ ↦ isOpen_ball)
  rw [hcover] at hTcover
  have : Countable T := hTc.to_subtype
  obtain ⟨ε, hεpos, hεsum⟩ := ENNReal.exists_pos_sum_of_countable hζ.ne' T
  have hloc : ∀ i : T, ∃ O' : Set (EuclideanSpace ℝ (Fin N)), Z ⊆ O' ∧ IsOpen O' ∧
      μ (O' ∩ ball (i : EuclideanSpace ℝ (Fin N)) (r i)) < ε i := by
    intro i
    have hballfin : μ (ball (i : EuclideanSpace ℝ (Fin N)) (r i)) ≠ ∞ :=
      ne_top_of_le_ne_top (hfin _ (isCompact_closedBall _ _) (hr _ (hTU i.2)).2)
        (measure_mono ball_subset_closedBall)
    have : IsFiniteMeasure (μ.restrict (ball (i : EuclideanSpace ℝ (Fin N)) (r i))) :=
      isFiniteMeasure_restrict.mpr hballfin
    have hZν : μ.restrict (ball (i : EuclideanSpace ℝ (Fin N)) (r i)) Z < ε i := by
      rw [Measure.restrict_apply' measurableSet_ball]
      exact (measure_mono_null inter_subset_left hZ).trans_lt (by exact_mod_cast hεpos i)
    obtain ⟨O', hZO', hO'open, hO'⟩ := Set.exists_isOpen_lt_of_lt Z _ hZν
    refine ⟨O', hZO', hO'open, ?_⟩
    rwa [Measure.restrict_apply hO'open.measurableSet] at hO'
  choose O' hZO' hO'open hO' using hloc
  refine ⟨⋃ i : T, O' i ∩ ball (i : EuclideanSpace ℝ (Fin N)) (r i), ?_, ?_, ?_, ?_⟩
  · exact isOpen_iUnion fun i ↦ (hO'open i).inter isOpen_ball
  · intro z hz
    have hz' : z ∈ ⋃ x ∈ T, ball x (r x) := hTcover ▸ hZU hz
    obtain ⟨x, hxT, hzx⟩ := mem_iUnion₂.mp hz'
    exact mem_iUnion.mpr ⟨⟨x, hxT⟩, hZO' _ hz, hzx⟩
  · exact iUnion_subset fun i ↦ inter_subset_right.trans
      (ball_subset_closedBall.trans (hr _ (hTU i.2)).2)
  · calc μ (⋃ i : T, O' i ∩ ball (i : EuclideanSpace ℝ (Fin N)) (r i))
        ≤ ∑' i : T, μ (O' i ∩ ball (i : EuclideanSpace ℝ (Fin N)) (r i)) := measure_iUnion_le _
      _ ≤ ∑' i : T, (ε i : ℝ≥0∞) := ENNReal.tsum_le_tsum fun i ↦ (hO' i).le
      _ < ζ := hεsum

private theorem hausdorff_null_of_weight_null :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (U Z : Set (EuclideanSpace ℝ (Fin N))), IsOpen U → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K ≠ ∞) → Z ⊆ U → μ Z = 0 → (∀ x ∈ Z, 0 < limsup (dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x) (𝓝[>] 0)) → μHE[n] Z = 0 := by
  intro N n μ U Z hU hfin hZU hZ hpos
  have hcomp : ∀ (O A : Set (EuclideanSpace ℝ (Fin N))) (t : ℝ≥0∞), IsOpen O → A ⊆ O →
      (∀ x ∈ A, t ≤ limsup (dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ)
        (Nat.cast_nonneg n) univ x) (𝓝[>] 0)) → t * μHE[n] A ≤ μ O :=
    fun O A t hO hAO hA ↦ mul_hausdorff_le_of_upper_density N n μ O A t hO hAO hA
  have hnull : ∀ t : ℝ≥0∞, t ≠ 0 →
      μHE[n] {x | x ∈ Z ∧ t ≤ limsup (dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x) (𝓝[>] 0)} = 0 := by
    intro t ht
    by_contra hH
    obtain ⟨O, hO, hZO, -, hμO⟩ := exists_isOpen_superset_measure_lt N μ U
      {x | x ∈ Z ∧ t ≤ limsup (dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x) (𝓝[>] 0)} _ hU hfin
      ((sep_subset _ _).trans hZU) (measure_mono_null (sep_subset _ _) hZ) (ENNReal.mul_pos ht hH)
    exact (hcomp O _ t hO hZO fun x hx ↦ hx.2).not_gt hμO
  refine measure_mono_null (fun x hx ↦ ?_)
    (measure_iUnion_null fun m : ℕ ↦ hnull _ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top m)))
  obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (hpos x hx).ne'
  exact mem_iUnion.2 ⟨m, hx, hm.le⟩

private theorem exists_uniform_densityQuotient_lower :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ≥0∞), 0 < t → HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x t → ∃ m k : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / ((k : ℝ) + 1) → (2 * ((m : ℝ≥0∞) + 1))⁻¹ ≤ dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x ρ := by
  intro N n μ x t ht hdens
  obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt ht.ne'
  have hm1 : ((m : ℝ≥0∞) + 1)⁻¹ ≤ t :=
    (ENNReal.inv_le_inv.2 (le_add_of_nonneg_right zero_le_one)).trans hm.le
  have ha0 : (m : ℝ≥0∞) + 1 ≠ 0 := (zero_lt_one.trans_le (le_add_of_nonneg_left zero_le)).ne'
  have hatop : (m : ℝ≥0∞) + 1 ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top m, ENNReal.one_ne_top⟩
  have hc : (2 * ((m : ℝ≥0∞) + 1))⁻¹ < t := by
    refine lt_of_lt_of_le (ENNReal.inv_lt_inv.2 ?_) hm1
    calc (m : ℝ≥0∞) + 1 = 1 * ((m : ℝ≥0∞) + 1) := (one_mul _).symm
      _ < 2 * ((m : ℝ≥0∞) + 1) := ENNReal.mul_lt_mul_left ha0 hatop ENNReal.one_lt_two
  have hS : dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x ⁻¹' Ioi (2 * ((m : ℝ≥0∞) + 1))⁻¹ ∈ 𝓝[>] (0 : ℝ) :=
    Filter.tendsto_def.1 hdens _ (Ioi_mem_nhds hc)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hS
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < u from hu)
  refine ⟨m, k, fun ρ hρ hρk ↦ ?_⟩
  have hρS : ρ ∈ dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x ⁻¹' Ioi (2 * ((m : ℝ≥0∞) + 1))⁻¹ :=
    hsub ⟨hρ, hρk.trans_lt hk⟩
  exact le_of_lt hρS

private theorem densityQuotient_lower_closure :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (E : Set (EuclideanSpace ℝ (Fin N))) (c : ℝ≥0∞) (δ : ℝ), (∀ x ∈ E, ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → c ≤ dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x ρ) → ∀ y ∈ closure E, ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → c ≤ dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y ρ := by
  intro N n μ E c δ hE y hy ρ hρ hρδ
  have hω0 : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 :=
    (realUnitBallVolume_pos _).ne'
  have hωtop : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ :=
    realUnitBallVolume_ne_top _ _
  have hD0 : ∀ s : ℝ, 0 < s → realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal s ^ n ≠ 0 := fun s hs ↦
    mul_ne_zero hω0 (pow_ne_zero n (ENNReal.ofReal_pos.2 hs).ne')
  have hDtop : ∀ s : ℝ, realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal s ^ n ≠ ∞ := fun s ↦
    ENNReal.mul_ne_top hωtop (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hiff : ∀ (z : EuclideanSpace ℝ (Fin N)) (s : ℝ), 0 < s → (c ≤ dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ z s ↔
      c * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal s ^ n) ≤ μ (closedBall z s)) := fun z s hs ↦ by
    rw [densityQuotient_eq]
    exact ENNReal.le_div_iff_mul_le (Or.inl (hD0 s hs)) (Or.inl (hDtop s))
  refine (hiff y ρ hρ).2 ?_
  have hbound : ∀ s ∈ Ioo 0 ρ,
      c * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal s ^ n) ≤ μ (closedBall y ρ) := by
    rintro s ⟨hs0, hsρ⟩
    obtain ⟨x, hx, hyx⟩ := Metric.mem_closure_iff.1 hy (ρ - s) (sub_pos.2 hsρ)
    calc c * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal s ^ n) ≤ μ (closedBall x s) :=
          (hiff x s hs0).1 (hE x hx s hs0 (hsρ.le.trans hρδ))
      _ ≤ μ (closedBall y ρ) :=
          measure_mono (Metric.closedBall_subset_closedBall' (by rw [dist_comm]; linarith))
  have hlim : Tendsto (fun s : ℝ ↦ c * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal s ^ n)) (𝓝[<] ρ)
      (𝓝 (c * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n))) :=
    ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
      ((((ENNReal.continuous_pow n).comp ENNReal.continuous_ofReal).tendsto ρ).mono_left
        nhdsWithin_le_nhds) (Or.inr hωtop)) (Or.inl (hD0 ρ hρ))
  exact le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsLT hρ) hbound)

theorem nullMeasurableSet_carrier :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (M : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ), M ⊆ U → V.weight Mᶜ = 0 → (∀ x ∈ M, 0 < θ x ∧ HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x (ENNReal.ofReal (θ x))) → NullMeasurableSet M μHE[n] := by
  intro N n U V M θ hMU hMc hθ
  have hU : IsOpen U := V.isOpen_domain
  have hfin : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → V.weight K ≠ ∞ :=
    V.weight_finite_on_compact
  set F : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun m k ↦ {x | x ∈ M ∧ ∀ ρ : ℝ, 0 < ρ →
    ρ ≤ 1 / ((k : ℝ) + 1) → (2 * ((m : ℝ≥0∞) + 1))⁻¹ ≤ dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x ρ}
  obtain ⟨C, hCclosed, hCU, hCcover, -⟩ := hU.exists_iUnion_isClosed
  have hpiece : ∀ m k j, NullMeasurableSet (M ∩ closure (F m k ∩ C j)) μHE[n] := by
    intro m k j
    have hclU : closure (F m k ∩ C j) ⊆ U :=
      (closure_minimal inter_subset_right (hCclosed j)).trans (hCU j)
    have hc0 : (0 : ℝ≥0∞) < (2 * ((m : ℝ≥0∞) + 1))⁻¹ :=
      ENNReal.inv_pos.2 (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top m, ENNReal.one_ne_top⟩))
    have hlim : ∀ y ∈ closure (F m k ∩ C j), 0 < limsup (dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y) (𝓝[>] 0) := by
      intro y hy
      have hlow := densityQuotient_lower_closure N n V.weight (F m k ∩ C j) _ _
        (fun x hx ↦ hx.1.2) y hy
      refine hc0.trans_le (le_limsup_of_frequently_le (Eventually.frequently ?_))
      filter_upwards [Ioo_mem_nhdsGT (Nat.one_div_pos_of_nat (n := k))] with ρ hρ
      exact hlow ρ hρ.1 hρ.2.le
    have hZ : μHE[n] (closure (F m k ∩ C j) \ M) = 0 :=
      hausdorff_null_of_weight_null N n V.weight U _ hU hfin
        (sdiff_subset.trans hclU) (measure_mono_null (fun x hx ↦ hx.2) hMc)
        (fun y hy ↦ hlim y hy.1)
    rw [inter_comm, ← Set.sdiff_sdiff_right_self]
    exact isClosed_closure.measurableSet.nullMeasurableSet.diff (NullMeasurableSet.of_null hZ)
  have hcover : M = ⋃ m, ⋃ k, ⋃ j, M ∩ closure (F m k ∩ C j) := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (iUnion_subset fun m ↦ iUnion_subset fun k ↦ iUnion_subset fun j ↦ inter_subset_left)
    obtain ⟨m, k, hmk⟩ := exists_uniform_densityQuotient_lower N n V.weight x _
      (ENNReal.ofReal_pos.2 (hθ x hx).1) (hθ x hx).2
    have hxC : x ∈ ⋃ j, C j := by
      rw [hCcover]
      exact hMU hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxC
    exact mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨j, hx, subset_closure ⟨⟨hx, hmk⟩, hj⟩⟩⟩⟩
  rw [hcover]
  exact NullMeasurableSet.iUnion fun m ↦ NullMeasurableSet.iUnion fun k ↦
    NullMeasurableSet.iUnion fun j ↦ hpiece m k j

private theorem exists_open_compact_exhaustion :
    ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))), IsOpen U → ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin N)), (∀ p, IsCompact (K p)) ∧ (∀ p, K p ⊆ U) ∧ (∀ p, K p ⊆ interior (K (p + 1))) ∧ Monotone K ∧ ⋃ p, K p = U := by
  intro N U hU
  by_cases hUu : U = univ
  · subst hUu
    refine ⟨fun p : ℕ ↦ closedBall (0 : EuclideanSpace ℝ (Fin N)) ((p : ℝ) + 1),
      fun p ↦ isCompact_closedBall _ _, fun p ↦ subset_univ _, fun p ↦ ?_, fun p q hpq ↦ ?_, ?_⟩
    · rw [interior_closedBall _ (by positivity)]
      exact closedBall_subset_ball (by push_cast; linarith)
    · exact closedBall_subset_closedBall (by simpa using hpq)
    · refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
      obtain ⟨q, hq⟩ := exists_nat_ge ‖x‖
      exact ⟨q, mem_closedBall_zero_iff.2 (by linarith)⟩
  · have hF : (Uᶜ).Nonempty := nonempty_compl.2 hUu
    have hFc : IsClosed Uᶜ := hU.isClosed_compl
    let K : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun p ↦
      {x | ‖x‖ ≤ (p : ℝ) + 1 ∧ 1 / ((p : ℝ) + 1) ≤ infDist x Uᶜ}
    have hKc : ∀ p, IsCompact (K p) := fun p ↦
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) ((p : ℝ) + 1)).of_isClosed_subset
        ((isClosed_le continuous_norm continuous_const).inter
          (isClosed_le continuous_const (continuous_infDist_pt _)))
        fun x hx ↦ mem_closedBall_zero_iff.2 hx.1
    have hKU : ∀ p, K p ⊆ U := by
      intro p x hx
      by_contra hxU
      have h0 : infDist x Uᶜ = 0 := infDist_zero_of_mem hxU
      have hpos : (0 : ℝ) < 1 / ((p : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith [hx.2]
    have hKint : ∀ p, K p ⊆ interior (K (p + 1)) := by
      intro p
      have hO : IsOpen {x : EuclideanSpace ℝ (Fin N) | ‖x‖ < (p : ℝ) + 2 ∧ 1 / ((p : ℝ) + 2) < infDist x Uᶜ} :=
        (isOpen_lt continuous_norm continuous_const).inter
          (isOpen_lt continuous_const (continuous_infDist_pt _))
      have hOK : {x : EuclideanSpace ℝ (Fin N) | ‖x‖ < (p : ℝ) + 2 ∧ 1 / ((p : ℝ) + 2) < infDist x Uᶜ} ⊆
          K (p + 1) := by
        intro x hx
        refine ⟨?_, ?_⟩
        · push_cast; linarith [hx.1]
        · push_cast
          have : (p : ℝ) + 1 + 1 = (p : ℝ) + 2 := by ring
          rw [this]; exact hx.2.le
      refine Subset.trans ?_ (interior_maximal hOK hO)
      intro x hx
      refine ⟨by linarith [hx.1], lt_of_lt_of_le ?_ hx.2⟩
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hKmono : Monotone K := monotone_nat_of_le_succ fun p ↦ (hKint p).trans interior_subset
    refine ⟨K, hKc, hKU, hKint, hKmono, ?_⟩
    refine Subset.antisymm (iUnion_subset hKU) fun x hx ↦ ?_
    have hδ : 0 < infDist x Uᶜ := (hFc.notMem_iff_infDist_pos hF).1 fun h ↦ h hx
    obtain ⟨p, hp⟩ := exists_nat_one_div_lt hδ
    obtain ⟨q, hq⟩ := exists_nat_ge ‖x‖
    have hpm : (p : ℝ) ≤ (max p q : ℕ) := by exact_mod_cast le_max_left p q
    have hqm : (q : ℝ) ≤ (max p q : ℕ) := by exact_mod_cast le_max_right p q
    refine mem_iUnion.2 ⟨max p q, ?_, ?_⟩
    · linarith
    · have : 1 / (((max p q : ℕ) : ℝ) + 1) ≤ 1 / ((p : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith

private theorem nondensity_points_null :
    ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (W A : Set (EuclideanSpace ℝ (Fin N))), IsOpen W → μ W ≠ ∞ → A ⊆ W → μ {x | x ∈ A ∧ ¬ Tendsto (fun r : ℝ => μ (A ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1)} = 0 := by
  intro N μ W A hW hμW hAW
  let ν : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict W
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hμW
  let S : Set (EuclideanSpace ℝ (Fin N)) :=
    {x | ¬ Tendsto (fun r : ℝ => ν (A ∩ closedBall x r) / ν (closedBall x r)) (𝓝[>] 0) (𝓝 1)}
  have hS : ν.restrict A S = 0 := ae_iff.1 (Besicovitch.ae_tendsto_measure_inter_div ν A)
  let T : Set (EuclideanSpace ℝ (Fin N)) := toMeasurable (ν.restrict A) S
  have hT : ν.restrict A T = 0 := (measure_toMeasurable S).trans hS
  have hTAW : μ (T ∩ A ∩ W) = 0 := by
    rw [← Measure.restrict_apply' hW.measurableSet, ← Measure.restrict_apply
      (measurableSet_toMeasurable _ _)]
    exact hT
  refine measure_mono_null ?_ hTAW
  rintro x ⟨hxA, hxE⟩
  refine ⟨⟨?_, hxA⟩, hAW hxA⟩
  by_contra hxT
  have hx : Tendsto (fun r : ℝ => ν (A ∩ closedBall x r) / ν (closedBall x r)) (𝓝[>] 0) (𝓝 1) :=
    not_not.1 fun hxS ↦ hxT (subset_toMeasurable (ν.restrict A) S hxS)
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hW x (hAW hxA)
  refine hxE (hx.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hrW : closedBall x r ⊆ W := (closedBall_subset_ball hr.2).trans hδW
  simp only [ν, Measure.restrict_apply' hW.measurableSet, inter_eq_left.2 hrW,
    inter_eq_left.2 (inter_subset_right.trans hrW)]

private theorem restrict_eq_density_of_piece :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (W A : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ), IsOpen W → μ W ≠ ∞ → A ⊆ W → μHE[n] A ≠ ∞ → NullMeasurableSet A μHE[n] → (∀ x ∈ A, 0 < θ x ∧ HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x (ENNReal.ofReal (θ x))) → (∀ Z ⊆ A, μHE[n] Z = 0 → μ Z = 0) → (∀ Z ⊆ A, μ Z = 0 → μHE[n] Z = 0) → (∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict A, HasDimensionalDensityAt ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict A).toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x 1) → ∀ B : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet B → μ (B ∩ A) = ∫⁻ x in B ∩ A, ENNReal.ofReal (θ x) ∂μHE[n] := by
  intro N n μ W A θ hW hμW hAW hHA hAnm hθ hnullμ hnullH hdens B hB
  set H : Measure (EuclideanSpace ℝ (Fin N)) := μHE[n]
  set ρ : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict A with hρ
  set ν : Measure (EuclideanSpace ℝ (Fin N)) := H.restrict A with hν
  let c : ℝ → ℝ≥0∞ := fun r ↦ realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n
  have hc0 : ∀ r : ℝ, 0 < r → c r ≠ 0 := fun r hr ↦
    mul_ne_zero (realUnitBallVolume_pos _).ne'
      (pow_ne_zero _ (ENNReal.ofReal_pos.2 hr).ne')
  have hctop : ∀ r : ℝ, c r ≠ ∞ := fun r ↦
    ENNReal.mul_ne_top (realUnitBallVolume_ne_top _ _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have : IsFiniteMeasure ρ :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hμW (measure_mono hAW))
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hHA
  have hac : ρ ≪ ν := Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
    rw [hν, Measure.restrict_apply hs] at hs0
    rw [hρ, Measure.restrict_apply hs]
    exact hnullμ _ inter_subset_right hs0
  set E : Set (EuclideanSpace ℝ (Fin N)) := {x | x ∈ A ∧ ¬ Tendsto (fun r : ℝ ↦ μ (A ∩ closedBall x r) /
    μ (closedBall x r)) (𝓝[>] 0) (𝓝 1)}
  have hEν : ν E = 0 := nonpos_iff_eq_zero.1 <| (Measure.restrict_apply_le A E).trans_eq <|
    hnullH E (fun x hx ↦ hx.1) (nondensity_points_null N μ W A hW hμW hAW)
  have hderiv : ρ.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (θ x) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hEν, ae_restrict_mem₀ hAnm, hdens,
      Besicovitch.ae_tendsto_rnDeriv ρ ν] with x hxE hxA hxα hxD
    have hα : Tendsto (fun r ↦ ν (closedBall x r) / c r) (𝓝[>] 0) (𝓝 1) :=
      (hasDimensionalDensityAt_iff_tendsto _ _ _ _).1 hxα
    have hβ : Tendsto (fun r : ℝ ↦ μ (A ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0)
        (𝓝 1) := by
      by_contra h
      exact hxE ⟨hxA, h⟩
    have hγ : Tendsto (fun r ↦ μ (closedBall x r) / c r) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (θ x))) :=
      (hasDimensionalDensityAt_iff_tendsto _ _ _ _).1 (hθ x hxA).2
    have hL0 : ENNReal.ofReal (θ x) ≠ 0 := (ENNReal.ofReal_pos.2 (hθ x hxA).1).ne'
    have hlim : Tendsto (fun r ↦ μ (A ∩ closedBall x r) / μ (closedBall x r) *
        (μ (closedBall x r) / c r) / (ν (closedBall x r) / c r)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (θ x))) := by
      simpa using ENNReal.Tendsto.div (ENNReal.Tendsto.mul hβ (Or.inl one_ne_zero) hγ
        (Or.inr ENNReal.one_ne_top)) (Or.inr one_ne_zero) hα (Or.inl ENNReal.one_ne_top)
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (A ∩ closedBall x r) / μ (closedBall x r) *
        (μ (closedBall x r) / c r) / (ν (closedBall x r) / c r) =
          ρ (closedBall x r) / ν (closedBall x r) := by
      filter_upwards [self_mem_nhdsWithin, hγ.eventually_ne hL0,
        hγ.eventually_ne ENNReal.ofReal_ne_top, hα.eventually_ne one_ne_zero,
        hα.eventually_ne ENNReal.one_ne_top] with r hr hb0 hbtop hd0 hdtop
      have hb0' : μ (closedBall x r) ≠ 0 := fun h ↦ hb0 (by rw [h, ENNReal.zero_div])
      have hbtop' : μ (closedBall x r) ≠ ∞ := fun h ↦
        hbtop (by rw [h, ENNReal.top_div_of_ne_top (hctop r)])
      have hd0' : ν (closedBall x r) ≠ 0 := fun h ↦ hd0 (by rw [h, ENNReal.zero_div])
      have hdtop' : ν (closedBall x r) ≠ ∞ := fun h ↦
        hdtop (by rw [h, ENNReal.top_div_of_ne_top (hctop r)])
      have hρr : ρ (closedBall x r) = μ (A ∩ closedBall x r) := by
        rw [hρ, Measure.restrict_apply (μ := μ) isClosed_closedBall.measurableSet,
          inter_comm (closedBall x r) A]
      rw [hρr]
      simp only [div_eq_mul_inv]
      rw [ENNReal.mul_inv (Or.inl hd0') (Or.inl hdtop'), inv_inv]
      calc μ (A ∩ closedBall x r) * (μ (closedBall x r))⁻¹ * (μ (closedBall x r) * (c r)⁻¹) *
            ((ν (closedBall x r))⁻¹ * c r)
          = μ (A ∩ closedBall x r) * (ν (closedBall x r))⁻¹ *
              ((μ (closedBall x r))⁻¹ * μ (closedBall x r)) * ((c r)⁻¹ * c r) := by ring
        _ = μ (A ∩ closedBall x r) * (ν (closedBall x r))⁻¹ := by
          rw [ENNReal.inv_mul_cancel hb0' hbtop', ENNReal.inv_mul_cancel (hc0 r hr) (hctop r),
            mul_one, mul_one]
    exact tendsto_nhds_unique hxD (hlim.congr' hev)
  have hρeq : ρ = ν.withDensity fun x ↦ ENNReal.ofReal (θ x) := by
    rw [← withDensity_congr_ae hderiv, Measure.withDensity_rnDeriv_eq ρ ν hac]
  calc μ (B ∩ A) = ρ B := (Measure.restrict_apply hB).symm
    _ = ν.withDensity (fun x ↦ ENNReal.ofReal (θ x)) B := by rw [← hρeq]
    _ = ∫⁻ x in B, ENNReal.ofReal (θ x) ∂ν := withDensity_apply _ hB
    _ = ∫⁻ x in B ∩ A, ENNReal.ofReal (θ x) ∂H := by rw [hν, Measure.restrict_restrict hB]

theorem weight_eq_multiplicity_hausdorff :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (M : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ), M ⊆ U → V.weight Mᶜ = 0 → (∀ x ∈ M, 0 < θ x ∧ HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x (ENNReal.ofReal (θ x))) → (∀ L : ℝ, 0 < L → L ≤ 1 → ∃ C : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)) × Set (EuclideanSpace ℝ (Fin N))), C.Countable ∧ (∀ c ∈ C, IsClosed c.2 ∧ ∀ y ∈ c.2, ∀ z ∈ c.2, ‖(y - z) - c.1.starProjection (y - z)‖ ≤ L * ‖c.1.starProjection (y - z)‖) ∧ M ⊆ ⋃ c ∈ C, c.2) → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → IntegrableOn θ (M ∩ K) μHE[n]) ∧ ∀ B : Set (EuclideanSpace ℝ (Fin N)), NullMeasurableSet B V.weight → V.weight B = ∫⁻ x in B ∩ M, ENNReal.ofReal (θ x) ∂μHE[n] := by
  intro N n U V M θ hMU hMc hθ hcov
  have hU : IsOpen U := V.isOpen_domain
  have hfin : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → V.weight K ≠ ∞ :=
    V.weight_finite_on_compact
  have hMnm : NullMeasurableSet M μHE[n] :=
    nullMeasurableSet_carrier N n U V M θ hMU hMc hθ
  obtain ⟨g, hgm, hg⟩ := exists_measurable_density_representative N n V.weight
  have hgθ : ∀ x ∈ M, g x = ENNReal.ofReal (θ x) := fun x hx ↦ hg x _ (hθ x hx).2
  have hnullH : ∀ Z ⊆ M, V.weight Z = 0 → μHE[n] Z = 0 := fun Z hZ hZ0 ↦
    hausdorff_null_of_weight_null N n V.weight U Z hU hfin (hZ.trans hMU) hZ0
      fun x hx ↦ by
        rw [Filter.Tendsto.limsup_eq (hθ x (hZ hx)).2]
        exact ENNReal.ofReal_pos.2 (hθ x (hZ hx)).1
  have hnullV : ∀ Z ⊆ M, μHE[n] Z = 0 → V.weight Z = 0 := fun Z hZ hZ0 ↦
    weight_null_of_hausdorff_null N n V.weight Z hZ0 fun x hx ↦
      ⟨ENNReal.ofReal (θ x), ENNReal.ofReal_ne_top, (hθ x (hZ hx)).2⟩
  obtain ⟨K, hKc, hKU, hKint, hKmono, hKunion⟩ :=
    exists_open_compact_exhaustion N U hU
  let t : ℕ → ℝ≥0∞ := fun p ↦ ((p + 1 : ℕ) : ℝ≥0∞)⁻¹
  have ht0 : ∀ p, t p ≠ 0 := fun p ↦ ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  let A : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun p ↦ M ∩ ({x | t p ≤ g x} ∩ K p)
  have hAM : ∀ p, A p ⊆ M := fun p ↦ inter_subset_left
  have hAmono : Monotone A := fun p q hpq x hx ↦
    ⟨hx.1, le_trans (ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Nat.add_le_add_right hpq 1))) hx.2.1,
      hKmono hpq hx.2.2⟩
  have hAunion : ⋃ p, A p = M := by
    refine Subset.antisymm (iUnion_subset hAM) fun x hx ↦ ?_
    have hxK : x ∈ ⋃ p, K p := by rw [hKunion]; exact hMU hx
    obtain ⟨q, hq⟩ := mem_iUnion.1 hxK
    have hgx : g x ≠ 0 := by
      rw [hgθ x hx]
      exact (ENNReal.ofReal_pos.2 (hθ x hx).1).ne'
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hgx
    refine mem_iUnion.2 ⟨max m q, hx, ?_, hKmono (le_max_right m q) hq⟩
    exact le_trans (ENNReal.inv_le_inv.2 (Nat.cast_le.2 ((le_max_left m q).trans
      (Nat.le_succ _)))) hm.le
  have hAnm : ∀ p, NullMeasurableSet (A p) μHE[n] := fun p ↦
    hMnm.inter ((measurableSet_le measurable_const hgm).inter
      (hKc p).isClosed.measurableSet).nullMeasurableSet
  have hWfin : ∀ p, V.weight (interior (K (p + 1))) ≠ ∞ := fun p ↦
    ne_top_of_le_ne_top (hfin _ (hKc _) (hKU _)) (measure_mono interior_subset)
  have hAW : ∀ p, A p ⊆ interior (K (p + 1)) := fun p ↦
    (inter_subset_right.trans inter_subset_right).trans (hKint p)
  have hAfin : ∀ p, μHE[n] (A p) ≠ ∞ := by
    intro p hp
    have hle := mul_hausdorff_le_of_upper_density N n V.weight
      (interior (K (p + 1))) (A p) (t p) isOpen_interior (hAW p) fun x hx ↦ by
        rw [Filter.Tendsto.limsup_eq (hθ x (hAM p hx)).2, ← hgθ x (hAM p hx)]
        exact hx.2.1
    rw [hp, ENNReal.mul_top (ht0 p)] at hle
    exact hWfin p (top_le_iff.1 hle)
  have hdens : ∀ p, ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (A p),
      HasDimensionalDensityAt ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (A p)).toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x 1 := fun p ↦
    ae_hasDensity_one_of_flat_covers N n (A p) (hAfin p) (hAnm p)
      fun L hL0 hL1 ↦ by
        obtain ⟨C, hCc, hCg, hMC⟩ := hcov L hL0 hL1
        exact ⟨C, hCc, hCg, (hAM p).trans hMC⟩
  have hpiece : ∀ p, ∀ B : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet B →
      V.weight (B ∩ A p) = ∫⁻ x in B ∩ A p, ENNReal.ofReal (θ x) ∂μHE[n] := fun p ↦
    restrict_eq_density_of_piece N n V.weight (interior (K (p + 1))) (A p) θ
      isOpen_interior (hWfin p) (hAW p) (hAfin p) (hAnm p) (fun x hx ↦ hθ x (hAM p hx))
      (fun Z hZ hZ0 ↦ hnullV Z (hZ.trans (hAM p)) hZ0)
      (fun Z hZ hZ0 ↦ hnullH Z (hZ.trans (hAM p)) hZ0) (hdens p)
  have hBorel : ∀ B : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet B →
      V.weight B = ∫⁻ x in B ∩ M, ENNReal.ofReal (θ x) ∂μHE[n] := by
    intro B hB
    have hmonoB : Monotone fun p ↦ B ∩ A p := fun p q hpq ↦
      inter_subset_inter_right B (hAmono hpq)
    have hdir : Directed (· ⊆ ·) fun p ↦ B ∩ A p := hmonoB.directed_le
    have hBM : B ∩ M = ⋃ p, B ∩ A p := by rw [← inter_iUnion, hAunion]
    calc V.weight B = V.weight (B ∩ M) := (measure_inter_conull hMc).symm
      _ = ⨆ p, V.weight (B ∩ A p) := by rw [hBM, hdir.measure_iUnion]
      _ = ⨆ p, ∫⁻ x in B ∩ A p, ENNReal.ofReal (θ x) ∂μHE[n] :=
        iSup_congr fun p ↦ hpiece p B hB
      _ = ∫⁻ x in B ∩ M, ENNReal.ofReal (θ x) ∂μHE[n] := by
        rw [hBM, setLIntegral_iUnion_of_directed (fun x ↦ ENNReal.ofReal (θ x)) hdir]
  refine ⟨fun K' hK' hK'U ↦ ?_, fun B hB ↦ ?_⟩
  · have hnm : NullMeasurableSet (M ∩ K') μHE[n] :=
      hMnm.inter hK'.isClosed.measurableSet.nullMeasurableSet
    have hae : g =ᵐ[(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (M ∩ K')]
        fun x ↦ ENNReal.ofReal (θ x) := by
      filter_upwards [ae_restrict_mem₀ hnm] with x hx using hgθ x hx.1
    have hlin : ∫⁻ x in M ∩ K', ENNReal.ofReal (θ x) ∂μHE[n] ≠ ∞ := by
      rw [inter_comm, ← hBorel K' hK'.isClosed.measurableSet]
      exact hfin K' hK' hK'U
    refine (integrable_toReal_of_lintegral_ne_top (hgm.aemeasurable.congr hae) hlin).congr ?_
    filter_upwards [ae_restrict_mem₀ hnm] with x hx using ENNReal.toReal_ofReal (hθ x hx.1).1.le
  · have hBB : B ⊆ toMeasurable V.weight B := subset_toMeasurable _ _
    have hdiff : V.weight (toMeasurable V.weight B \ B) = 0 :=
      (ae_eq_set.1 hB.toMeasurable_ae_eq).1
    have hae : B ∩ M =ᵐ[(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))] toMeasurable V.weight B ∩ M := by
      refine ae_eq_set.2 ⟨?_, ?_⟩
      · rw [Set.sdiff_eq_empty.2 (inter_subset_inter_left M hBB), measure_empty]
      · refine hnullH _ (fun x hx ↦ hx.1.2) (measure_mono_null ?_ hdiff)
        exact fun x hx ↦ ⟨hx.1.1, fun h ↦ hx.2 ⟨h, hx.1.2⟩⟩
    calc V.weight B = V.weight (toMeasurable V.weight B) := (measure_toMeasurable B).symm
      _ = ∫⁻ x in toMeasurable V.weight B ∩ M, ENNReal.ofReal (θ x) ∂μHE[n] :=
        hBorel _ (measurableSet_toMeasurable _ _)
      _ = ∫⁻ x in B ∩ M, ENNReal.ofReal (θ x) ∂μHE[n] := (setLIntegral_congr hae).symm

end DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
