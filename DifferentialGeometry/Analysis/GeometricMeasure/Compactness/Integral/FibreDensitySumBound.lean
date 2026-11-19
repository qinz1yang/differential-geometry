/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.Formula

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Compactness

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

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

private theorem density_le_cylinder_ratio :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (y : EuclideanSpace ℝ (Fin N)) (θ : ℝ≥0∞) (ε K : ℝ), 0 ≤ ε → Real.exp ε ≤ 2 → 0 ≤ K → (∀ σ : ℝ, 0 < σ → σ < 1 → θ ≤ ENNReal.ofReal (Real.exp (ε * σ)) * dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y σ) → (∀ τ σ ρ : ℝ, 0 < τ → τ ≤ 1 → 0 < σ → σ ≤ ρ → ρ < 1 → μ (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) / ENNReal.ofReal σ ^ n ≤ μ (closedBall y ρ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < 2 * τ}) / ENNReal.ofReal ρ ^ n + ENNReal.ofReal (K * ε * ρ / τ)) → ∀ τ σ : ℝ, 0 < τ → τ ≤ 1 / 4 → 0 < σ → σ < 1 → θ ≤ (ENNReal.ofReal (Real.exp ε) * (μ (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < 4 * τ}) / ENNReal.ofReal σ ^ n) + ENNReal.ofReal (K * ε * σ / τ)) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
  intro N n μ P y θ ε K hε hexp hK hD hC τ σ hτ hτ4 hσ hσ1
  have hq : ∀ v : EuclideanSpace ℝ (Fin N), ‖v - P.starProjection v‖ ≤ ‖v‖ := by
    intro v
    have hpp : inner ℝ (P.starProjection v) (P.starProjection v) =
        inner ℝ (P.starProjection v) v := by
      calc inner ℝ (P.starProjection v) (P.starProjection v)
          = inner ℝ (P.starProjection (P.starProjection v)) v :=
            (starProjection_symm P _ _).symm
        _ = inner ℝ (P.starProjection v) v := by rw [starProjection_idem]
    have h0 : inner ℝ (P.starProjection v) (v - P.starProjection v) = (0 : ℝ) := by
      rw [inner_sub_right, hpp, sub_self]
    have h := norm_add_sq_real (P.starProjection v) (v - P.starProjection v)
    rw [add_sub_cancel, h0, mul_zero, add_zero] at h
    nlinarith [norm_nonneg v, norm_nonneg (v - P.starProjection v),
      sq_nonneg ‖P.starProjection v‖]
  have hball : ∀ r t : ℝ, r < t →
      closedBall y r ⊆ closedBall y r ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < t} := by
    intro r t hrt z hz
    refine ⟨hz, ?_⟩
    change ‖(z - y) - P.starProjection (z - y)‖ < t
    calc ‖(z - y) - P.starProjection (z - y)‖ ≤ ‖z - y‖ := hq _
      _ = dist z y := (dist_eq_norm z y).symm
      _ ≤ r := mem_closedBall.mp hz
      _ < t := hrt
  have hθ : ∀ r : ℝ, 0 < r → r < 1 → θ ≤ ENNReal.ofReal (Real.exp ε) *
      (μ (closedBall y r) / ENNReal.ofReal r ^ n) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
    intro r hr hr1
    have hrn0 : ENNReal.ofReal r ^ n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'
    have hrnt : ENNReal.ofReal r ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hdr : dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y r =
        μ (closedBall y r) / ENNReal.ofReal r ^ n / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
      rw [densityQuotient_eq, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inr hrnt) (Or.inr hrn0)]
      ring
    have hexp_le : ENNReal.ofReal (Real.exp (ε * r)) ≤ ENNReal.ofReal (Real.exp ε) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
    calc θ ≤ ENNReal.ofReal (Real.exp (ε * r)) * dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y r := hD r hr hr1
      _ ≤ ENNReal.ofReal (Real.exp ε) * dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y r := by gcongr
      _ = ENNReal.ofReal (Real.exp ε) * (μ (closedBall y r) / ENNReal.ofReal r ^ n) /
          realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by rw [hdr, mul_div_assoc]
  rcases le_or_gt σ τ with hστ | hτσ
  · calc θ ≤ ENNReal.ofReal (Real.exp ε) * (μ (closedBall y σ) / ENNReal.ofReal σ ^ n) /
          realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := hθ σ hσ hσ1
      _ ≤ ENNReal.ofReal (Real.exp ε) * (μ (closedBall y σ ∩
            {z | ‖(z - y) - P.starProjection (z - y)‖ < 4 * τ}) / ENNReal.ofReal σ ^ n) /
          realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
        gcongr
        exact hball σ (4 * τ) (by linarith)
      _ ≤ (ENNReal.ofReal (Real.exp ε) * (μ (closedBall y σ ∩
            {z | ‖(z - y) - P.starProjection (z - y)‖ < 4 * τ}) / ENNReal.ofReal σ ^ n) +
          ENNReal.ofReal (K * ε * σ / τ)) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
        gcongr
        exact le_self_add
  · have hC' := hC (2 * τ) τ σ (by linarith) (by linarith) hτ hτσ.le hσ1
    rw [show (2 : ℝ) * (2 * τ) = 4 * τ by ring] at hC'
    have herr : ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (K * ε * σ / (2 * τ)) ≤
        ENNReal.ofReal (K * ε * σ / τ) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
      apply ENNReal.ofReal_le_ofReal
      have hA : 0 ≤ K * ε * σ / τ := by positivity
      rw [show K * ε * σ / (2 * τ) = K * ε * σ / τ / 2 by rw [div_div, mul_comm τ 2]]
      nlinarith
    calc θ ≤ ENNReal.ofReal (Real.exp ε) * (μ (closedBall y τ) / ENNReal.ofReal τ ^ n) /
          realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := hθ τ hτ (hτσ.trans hσ1)
      _ ≤ ENNReal.ofReal (Real.exp ε) * (μ (closedBall y τ ∩
            {z | ‖(z - y) - P.starProjection (z - y)‖ < 2 * τ}) / ENNReal.ofReal τ ^ n) /
          realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
        gcongr
        exact hball τ (2 * τ) (by linarith)
      _ ≤ ENNReal.ofReal (Real.exp ε) * (μ (closedBall y σ ∩
            {z | ‖(z - y) - P.starProjection (z - y)‖ < 4 * τ}) / ENNReal.ofReal σ ^ n +
          ENNReal.ofReal (K * ε * σ / (2 * τ))) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
        gcongr
      _ = (ENNReal.ofReal (Real.exp ε) * (μ (closedBall y σ ∩
            {z | ‖(z - y) - P.starProjection (z - y)‖ < 4 * τ}) / ENNReal.ofReal σ ^ n) +
          ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (K * ε * σ / (2 * τ))) /
          realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by rw [mul_add]
      _ ≤ (ENNReal.ofReal (Real.exp ε) * (μ (closedBall y σ ∩
            {z | ‖(z - y) - P.starProjection (z - y)‖ < 4 * τ}) / ENNReal.ofReal σ ^ n) +
          ENNReal.ofReal (K * ε * σ / τ)) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
        gcongr

private theorem density_le_unit_ball_ratio :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (x y : EuclideanSpace ℝ (Fin N)) (θ : ℝ≥0∞) (δ ε : ℝ), 0 < δ → δ ≤ 1 / 2 → 2 ^ (n + 2) * δ ≤ 1 → 0 < ε → ε ≤ δ ^ 4 → ‖y - x‖ < ε → (∀ σ : ℝ, 0 < σ → σ < 1 → θ ≤ ENNReal.ofReal (Real.exp (ε * σ)) * dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y σ) → θ ≤ ENNReal.ofReal (1 + δ) * μ (closedBall x 1) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
  intro N n μ x y θ δ ε hδ hδ2 hnδ hε hε4 hyx hD
  have hδsq : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have hεδ : ε ≤ δ ^ 2 := hε4.trans (by nlinarith [pow_pos hδ 2])
  have hε14 : ε ≤ 1 / 4 := hεδ.trans hδsq
  have hσ : 0 < 1 - ε := by linarith
  have hball : closedBall y (1 - ε) ⊆ closedBall x 1 :=
    closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith)
  have hexp : Real.exp (ε * (1 - ε)) ≤ 1 + 2 * ε := by
    have h1 : Real.exp (ε * (1 - ε)) ≤ Real.exp ε := Real.exp_le_exp.mpr (by nlinarith)
    have h2 := Real.abs_exp_sub_one_le (x := ε) (by rw [abs_of_pos hε]; linarith)
    rw [abs_of_pos hε] at h2
    linarith [le_abs_self (Real.exp ε - 1)]
  have hinv : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
    rw [inv_eq_one_div, div_le_iff₀ hσ]
    nlinarith [mul_nonneg hε.le (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)]
  have hbern : ∀ m : ℕ, (1 + 2 * ε) ^ m ≤ 1 + (2 ^ m - 1) * (2 * ε) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      calc (1 + 2 * ε) ^ (k + 1) = (1 + 2 * ε) ^ k * (1 + 2 * ε) := pow_succ _ _
        _ ≤ (1 + (2 ^ k - 1) * (2 * ε)) * (1 + 2 * ε) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        _ ≤ 1 + (2 ^ (k + 1) - 1) * (2 * ε) := by
          rw [pow_succ]
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr h2k) hε.le)
            (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)]
  have hpowinv : ((1 - ε) ^ n)⁻¹ ≤ 1 + (2 ^ n - 1) * (2 * ε) := by
    rw [← inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hσ.le) hinv n).trans (hbern n)
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  rw [show (2 : ℝ) ^ (n + 2) = 4 * 2 ^ n by ring] at hnδ
  have hreal : Real.exp (ε * (1 - ε)) / (1 - ε) ^ n ≤ 1 + δ := by
    rw [div_eq_mul_inv]
    calc Real.exp (ε * (1 - ε)) * ((1 - ε) ^ n)⁻¹
        ≤ (1 + 2 * ε) * (1 + (2 ^ n - 1) * (2 * ε)) :=
          mul_le_mul hexp hpowinv (inv_nonneg.mpr (pow_nonneg hσ.le n)) (by linarith)
      _ ≤ 1 + 4 * 2 ^ n * ε := by
          nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 ^ n) hε.le)
            (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)]
      _ ≤ 1 + δ := by
          nlinarith [mul_le_mul_of_nonneg_left hεδ (by linarith : (0 : ℝ) ≤ 4 * 2 ^ n)]
  have hRn0 : ENNReal.ofReal (1 - ε) ^ n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hσ).ne'
  have hRnt : ENNReal.ofReal (1 - ε) ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hfac : ENNReal.ofReal (Real.exp (ε * (1 - ε))) * (ENNReal.ofReal (1 - ε) ^ n)⁻¹ =
      ENNReal.ofReal (Real.exp (ε * (1 - ε)) / (1 - ε) ^ n) := by
    rw [ENNReal.ofReal_div_of_pos (pow_pos hσ n), ENNReal.ofReal_pow hσ.le, div_eq_mul_inv]
  calc θ ≤ ENNReal.ofReal (Real.exp (ε * (1 - ε))) * dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y (1 - ε) :=
        hD (1 - ε) hσ (by linarith)
    _ = ENNReal.ofReal (Real.exp (ε * (1 - ε))) * (ENNReal.ofReal (1 - ε) ^ n)⁻¹ *
          μ (closedBall y (1 - ε)) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
      simp only [densityQuotient_eq, div_eq_mul_inv]
      rw [ENNReal.mul_inv (Or.inr hRnt) (Or.inr hRn0)]
      ring
    _ = ENNReal.ofReal (Real.exp (ε * (1 - ε)) / (1 - ε) ^ n) * μ (closedBall y (1 - ε)) /
          realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by rw [hfac]
    _ ≤ ENNReal.ofReal (1 + δ) * μ (closedBall x 1) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
      gcongr

private theorem sum_density_le_of_separated :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (s : Finset (EuclideanSpace ℝ (Fin N))) (Θ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) (K c δ ε : ℝ) (M : ℕ), 0 ≤ K → 0 ≤ c → 0 < δ → δ ≤ 1 / 2 → 0 < ε → ε ≤ δ ^ 4 → (2 + 2 * c + 2 * c / (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal + 2 * (M : ℝ) * K / (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal) * δ ≤ 1 → 2 ≤ s.card → s.card ≤ M → (∀ y ∈ s, ‖y - x‖ < ε ∧ ∀ τ σ : ℝ, 0 < τ → τ ≤ 1 / 4 → 0 < σ → σ < 1 → Θ y ≤ (ENNReal.ofReal (Real.exp ε) * (μ (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < 4 * τ}) / ENNReal.ofReal σ ^ n) + ENNReal.ofReal (K * ε * σ / τ)) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)) → (∀ σ τ : ℝ, 0 < σ → σ ≤ δ ^ 2 → 2 * δ ^ 2 * σ ≤ τ → (∀ y ∈ s, ∀ y' ∈ s, y ≠ y' → 4 * τ ≤ ‖y - y'‖) → ∑ y ∈ s, μ (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) / ENNReal.ofReal σ ^ n ≤ ENNReal.ofReal (1 + c * δ ^ 2) * μ (closedBall x 1) + ENNReal.ofReal (c * δ ^ 2)) → ∑ y ∈ s, Θ y ≤ ENNReal.ofReal (1 + δ) * μ (closedBall x 1) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) + ENNReal.ofReal δ := by
  intro N n μ P x s Θ K c δ ε M hK hc hδ hδh hε hεδ hA hs2 hsM hpt hCB
  have hω0 : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 :=
    (realUnitBallVolume_pos (Nat.cast_nonneg n)).ne'
  have hωtop : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := realUnitBallVolume_ne_top _ _
  obtain ⟨ω, hω_def⟩ : ∃ ω, (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal = ω := ⟨_, rfl⟩
  have hω : 0 < ω := hω_def ▸ ENNReal.toReal_pos hω0 hωtop
  have hωW : ENNReal.ofReal ω = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := hω_def ▸ ENNReal.ofReal_toReal hωtop
  rw [hω_def] at hA
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hδ2pos : 0 < δ ^ 2 := by positivity
  have hδ2 : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have hδ4 : δ ^ 4 ≤ δ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hδ2 hδ2pos.le]
  have hexp : Real.exp ε ≤ 1 + 2 * δ ^ 2 := by
    have h := Real.abs_exp_sub_one_le (x := ε) (by rw [abs_of_pos hε]; linarith)
    rw [abs_of_pos hε] at h
    linarith [le_abs_self (Real.exp ε - 1)]
  obtain ⟨p, hp, hpmin⟩ := s.offDiag.exists_min_image (fun q ↦ ‖q.1 - q.2‖) (by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < s.card)
    exact ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hab⟩⟩)
  obtain ⟨hp1, hp2, hp12⟩ := Finset.mem_offDiag.1 hp
  obtain ⟨d, hd_def⟩ : ∃ d, ‖p.1 - p.2‖ = d := ⟨_, rfl⟩
  have hdmin : ∀ y ∈ s, ∀ y' ∈ s, y ≠ y' → d ≤ ‖y - y'‖ := by
    intro y hy y' hy' h
    rw [← hd_def]
    exact hpmin (y, y') (Finset.mem_offDiag.2 ⟨hy, hy', h⟩)
  have hd : 0 < d := hd_def ▸ norm_pos_iff.2 (sub_ne_zero.2 hp12)
  have hdε : d < 2 * ε := by
    rw [← hd_def]
    calc ‖p.1 - p.2‖ = ‖(p.1 - x) - (p.2 - x)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖p.1 - x‖ + ‖p.2 - x‖ := norm_sub_le _ _
      _ < ε + ε := add_lt_add (hpt _ hp1).1 (hpt _ hp2).1
      _ = 2 * ε := by ring
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = d / 16 := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = d / (8 * δ ^ 2) := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := hd.ne'
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 / 4 := by rw [hτ]; linarith
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσδ : σ ≤ δ ^ 2 := by
    rw [hσ, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hδ 4]
  have hσ1 : σ < 1 := by linarith
  have hστ : 2 * δ ^ 2 * σ ≤ 4 * τ := le_of_eq (by rw [hσ, hτ]; field_simp; ring)
  have hsep : ∀ y ∈ s, ∀ y' ∈ s, y ≠ y' → 4 * (4 * τ) ≤ ‖y - y'‖ := by
    intro y hy y' hy' h
    rw [hτ]
    linarith [hdmin y hy y' hy' h]
  have hk : K * ε * σ / τ ≤ 2 * K * δ ^ 2 := by
    have e : K * ε * σ / τ = 2 * K * ε / δ ^ 2 := by
      rw [hσ, hτ]; field_simp; ring
    rw [e, div_le_iff₀ hδ2pos]
    nlinarith [mul_le_mul_of_nonneg_left hεδ hK]
  have ha : 0 ≤ 2 * c / ω := by positivity
  have hb : 0 ≤ 2 * (M : ℝ) * K / ω := by positivity
  have hA1 : (2 + 2 * c) * δ ≤ 1 := by
    nlinarith [mul_nonneg ha hδ.le, mul_nonneg hb hδ.le]
  have hA2 : (2 * c / ω + 2 * (M : ℝ) * K / ω) * δ ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + 2 * c) hδ.le]
  have hi : Real.exp ε * (1 + c * δ ^ 2) ≤ 1 + δ := by
    have h1 : Real.exp ε * (1 + c * δ ^ 2) ≤ (1 + 2 * δ ^ 2) * (1 + c * δ ^ 2) :=
      mul_le_mul_of_nonneg_right hexp (by positivity)
    have h2 : (2 + 2 * c) * δ * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hA1 hδ.le
    have h3 : 0 ≤ c * (δ ^ 2 * (1 - 2 * δ ^ 2)) :=
      mul_nonneg hc (mul_nonneg hδ2pos.le (by linarith))
    nlinarith [h1, h2, h3]
  have hii : Real.exp ε * (c * δ ^ 2) + (M : ℝ) * (2 * K * δ ^ 2) ≤ δ * ω := by
    have h1 : Real.exp ε * (c * δ ^ 2) ≤ 2 * (c * δ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (2 * c / ω + 2 * (M : ℝ) * K / ω) * δ * (δ * ω) ≤ 1 * (δ * ω) :=
      mul_le_mul_of_nonneg_right hA2 (by positivity)
    have h3 : (2 * c / ω + 2 * (M : ℝ) * K / ω) * δ * (δ * ω) =
        (2 * c + 2 * (M : ℝ) * K) * δ ^ 2 := by
      field_simp
    nlinarith [h1, h2, h3]
  have hCB' := hCB σ (4 * τ) hσ0 hσδ hστ hsep
  have hfin : ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (1 + c * δ ^ 2) * μ (closedBall x 1) +
        ENNReal.ofReal (c * δ ^ 2)) + (M : ℝ≥0∞) * ENNReal.ofReal (2 * K * δ ^ 2) ≤
      ENNReal.ofReal (1 + δ) * μ (closedBall x 1) + ENNReal.ofReal δ * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
    have e1 : ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (1 + c * δ ^ 2) ≤
        ENNReal.ofReal (1 + δ) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
      exact ENNReal.ofReal_le_ofReal hi
    have h1 : 0 ≤ Real.exp ε * (c * δ ^ 2) := by positivity
    have h2 : 0 ≤ (M : ℝ) * (2 * K * δ ^ 2) := by positivity
    have e2 : ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (c * δ ^ 2) +
        (M : ℝ≥0∞) * ENNReal.ofReal (2 * K * δ ^ 2) ≤ ENNReal.ofReal δ * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
      rw [← hωW, ← ENNReal.ofReal_mul (Real.exp_pos ε).le, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add h1 h2,
        ← ENNReal.ofReal_mul hδ.le]
      exact ENNReal.ofReal_le_ofReal hii
    calc _ = ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (1 + c * δ ^ 2) * μ (closedBall x 1) +
          (ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (c * δ ^ 2) +
            (M : ℝ≥0∞) * ENNReal.ofReal (2 * K * δ ^ 2)) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_left e1 _) e2
  calc ∑ y ∈ s, Θ y
      ≤ ∑ y ∈ s, (ENNReal.ofReal (Real.exp ε) * (μ (closedBall y σ ∩
          {z | ‖(z - y) - P.starProjection (z - y)‖ < 4 * τ}) / ENNReal.ofReal σ ^ n) +
          ENNReal.ofReal (K * ε * σ / τ)) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) :=
        Finset.sum_le_sum fun y hy ↦ (hpt y hy).2 τ σ hτ0 hτ1 hσ0 hσ1
    _ = (ENNReal.ofReal (Real.exp ε) * ∑ y ∈ s, μ (closedBall y σ ∩
          {z | ‖(z - y) - P.starProjection (z - y)‖ < 4 * τ}) / ENNReal.ofReal σ ^ n +
          (s.card : ℝ≥0∞) * ENNReal.ofReal (K * ε * σ / τ)) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
        rw [← ENNReal.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ (ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (1 + c * δ ^ 2) * μ (closedBall x 1) +
          ENNReal.ofReal (c * δ ^ 2)) + (M : ℝ≥0∞) * ENNReal.ofReal (2 * K * δ ^ 2)) /
          realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) :=
        ENNReal.div_le_div_right (add_le_add (mul_le_mul_right hCB' _)
          (mul_le_mul' (by exact_mod_cast hsM) (ENNReal.ofReal_le_ofReal hk))) _
    _ ≤ (ENNReal.ofReal (1 + δ) * μ (closedBall x 1) + ENNReal.ofReal δ * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)) /
          realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := ENNReal.div_le_div_right hfin _
    _ = ENNReal.ofReal (1 + δ) * μ (closedBall x 1) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) + ENNReal.ofReal δ := by
        rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hω0 hωtop]

theorem good_point_monotonicity :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (W : Varifold n U) (y : EuclideanSpace ℝ (Fin N)) (ε Λ : ℝ), ∀ hW : W.hasLocallyBoundedFirstVariation, ball y 1 ⊆ U → 0 ≤ ε → W.weight (ball y 1) ≤ ENNReal.ofReal Λ → (∀ ρ : ℝ, 0 < ρ → ρ < 1 → W.totalVariationMeasure hW (closedBall y ρ) ≤ ENNReal.ofReal ε * W.weight (closedBall y ρ)) → MonotoneOn (fun ρ : ℝ ↦ ENNReal.ofReal (Real.exp (ε * ρ)) * W.weight (closedBall y ρ) / ENNReal.ofReal ρ ^ n) (Ioo 0 1) ∧ (∃ θ : ℝ≥0∞, HasDimensionalDensityAt W.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y θ ∧ θ ≠ ∞ ∧ ∀ σ : ℝ, 0 < σ → σ < 1 → θ ≤ ENNReal.ofReal (Real.exp (ε * σ)) * dimensionalDensityQuotient W.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y σ) ∧ ∀ σ : ℝ, 0 < σ → σ < 1 → W.weight (closedBall y σ) ≤ ENNReal.ofReal (Real.exp ε * Λ * σ ^ n) := by
  intro N n U W y ε Λ hW hball hε hΛ hratio
  obtain ⟨hmono, θ, hθ, hθfin, hθle⟩ := Monotonicity.monotonicity_formula N n U W y 1 ε hW one_pos hball hε hratio
  refine ⟨hmono, ⟨θ, hθ, hθfin, fun σ hσ0 hσ1 ↦ (hθle σ σ hσ0 le_rfl hσ1).1⟩, ?_⟩
  intro σ hσ0 hσ1
  have key : ∀ ρ ∈ Ioo σ 1,
      W.weight (closedBall y σ) ≤ ENNReal.ofReal (Real.exp ε * Λ / ρ ^ n * σ ^ n) := by
    rintro ρ ⟨hσρ, hρ1⟩
    have hρ0 : 0 < ρ := hσ0.trans hσρ
    have hs0 : ENNReal.ofReal σ ^ n ≠ 0 := pow_ne_zero n (ENNReal.ofReal_pos.mpr hσ0).ne'
    have hsT : ENNReal.ofReal σ ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hexp : ENNReal.ofReal (Real.exp (ε * ρ)) ≤ ENNReal.ofReal (Real.exp ε) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_of_le_one_right hε hρ1.le))
    have hμ : W.weight (closedBall y ρ) ≤ ENNReal.ofReal Λ :=
      (measure_mono (closedBall_subset_ball hρ1)).trans hΛ
    calc W.weight (closedBall y σ)
        ≤ ENNReal.ofReal (Real.exp (ε * σ)) * W.weight (closedBall y σ) :=
          le_mul_of_one_le_left zero_le
            (ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg hε hσ0.le)))
      _ = ENNReal.ofReal (Real.exp (ε * σ)) * W.weight (closedBall y σ) / ENNReal.ofReal σ ^ n *
            ENNReal.ofReal σ ^ n := (ENNReal.div_mul_cancel hs0 hsT).symm
      _ ≤ ENNReal.ofReal (Real.exp (ε * ρ)) * W.weight (closedBall y ρ) / ENNReal.ofReal ρ ^ n *
            ENNReal.ofReal σ ^ n := mul_le_mul_left (hmono ⟨hσ0, hσ1⟩ ⟨hρ0, hρ1⟩ hσρ.le) _
      _ ≤ ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal Λ / ENNReal.ofReal ρ ^ n *
            ENNReal.ofReal σ ^ n :=
          mul_le_mul_left (ENNReal.div_le_div_right (mul_le_mul' hexp hμ) _) _
      _ = ENNReal.ofReal (Real.exp ε * Λ / ρ ^ n * σ ^ n) := by
          rw [ENNReal.ofReal_mul' (pow_nonneg hσ0.le n), ENNReal.ofReal_div_of_pos (pow_pos hρ0 n),
            ENNReal.ofReal_mul (Real.exp_pos ε).le, ENNReal.ofReal_pow hρ0.le,
            ENNReal.ofReal_pow hσ0.le]
  have hlim : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (Real.exp ε * Λ / ρ ^ n * σ ^ n)) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (Real.exp ε * Λ * σ ^ n))) := by
    have h : Tendsto (fun ρ : ℝ ↦ Real.exp ε * Λ / ρ ^ n * σ ^ n) (𝓝 1)
        (𝓝 (Real.exp ε * Λ / 1 ^ n * σ ^ n)) :=
      (tendsto_const_nhds.div ((continuous_pow n).tendsto 1) (by simp)).mul tendsto_const_nhds
    rw [one_pow, div_one] at h
    exact ENNReal.tendsto_ofReal (h.mono_left nhdsWithin_le_nhds)
  exact ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsLT hσ1) key)

private theorem exists_cylinder_weight :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (N n : ℕ) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (y : EuclideanSpace ℝ (Fin N)) (τ : ℝ), 0 < τ → ∃ h : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 h ∧ (∀ z, 0 ≤ h z ∧ h z ≤ 1) ∧ (∀ z, ‖(z - y) - P.starProjection (z - y)‖ < τ → h z = 1) ∧ (∀ z, 2 * τ ≤ ‖(z - y) - P.starProjection (z - y)‖ → h z = 0) ∧ ∀ (z : EuclideanSpace ℝ (Fin N)) (S : Grassmannian n (EuclideanSpace ℝ (Fin N))), |fderiv ℝ h z (S.starProjection (z - y))| ≤ M₀ / τ * ‖S.starProjection - P.starProjection‖ * ‖z - y‖ := by
  have hst'_zero : ∀ u : ℝ, u ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition u = 0 := by
    intro u hu
    rcases lt_or_ge u 0 with hu0 | hu0
    · have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hu0] with v hv
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hv)
      rw [hev.deriv_eq, deriv_const]
    · have hu1 : 1 < u := lt_of_not_ge fun h1 ↦ hu ⟨hu0, h1⟩
      have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hu1] with v hv
        exact Real.smoothTransition.one_of_one_le (le_of_lt hv)
      rw [hev.deriv_eq, deriv_const]
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨L, hL⟩ :=
    (HasCompactSupport.intro isCompact_Icc hst'_zero).exists_bound_of_continuous hcont
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨4 * L, by positivity, ?_⟩
  intro N n P y τ hτ
  obtain ⟨Q, hQ⟩ : ∃ Q : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
      ∀ v, Q v = v - P.starProjection v :=
    ⟨ContinuousLinearMap.id ℝ _ - P.starProjection, fun v ↦ rfl⟩
  have hτ2 : 0 < τ ^ 2 := by positivity
  refine ⟨fun z ↦ Real.smoothTransition (4 - ‖Q (z - y)‖ ^ 2 / τ ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff (n := 1)).comp
      (contDiff_const.sub
        (((Q.contDiff.comp (contDiff_id.sub contDiff_const)).norm_sq ℝ).div_const _))
  · exact fun z ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro z hz
    apply Real.smoothTransition.one_of_one_le
    have h1 : ‖Q (z - y)‖ ^ 2 < τ ^ 2 := by
      rw [hQ]
      exact pow_lt_pow_left₀ hz (norm_nonneg _) two_ne_zero
    have h2 : ‖Q (z - y)‖ ^ 2 / τ ^ 2 < 1 := (div_lt_one hτ2).2 h1
    linarith
  · intro z hz
    apply Real.smoothTransition.zero_of_nonpos
    have h1 : (2 * τ) ^ 2 ≤ ‖Q (z - y)‖ ^ 2 := by
      rw [hQ]
      exact pow_le_pow_left₀ (by positivity) hz 2
    have h2 : 4 ≤ ‖Q (z - y)‖ ^ 2 / τ ^ 2 := by
      rw [le_div_iff₀ hτ2]
      nlinarith
    linarith
  · intro z S
    have hQd : HasFDerivAt (fun z' ↦ Q (z' - y)) Q z := by
      have h1 := Q.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
      rwa [ContinuousLinearMap.comp_id] at h1
    have hGd := (hQd.norm_sq.mul_const ((τ ^ 2)⁻¹)).const_sub (4 : ℝ)
    have hst : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (4 - ‖Q (z - y)‖ ^ 2 * (τ ^ 2)⁻¹))
        (4 - ‖Q (z - y)‖ ^ 2 * (τ ^ 2)⁻¹) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have hfun : (fun z' ↦ Real.smoothTransition (4 - ‖Q (z' - y)‖ ^ 2 / τ ^ 2)) =
        Real.smoothTransition ∘ fun z' ↦ 4 - ‖Q (z' - y)‖ ^ 2 * (τ ^ 2)⁻¹ := by
      funext z'
      simp only [Function.comp_apply, div_eq_mul_inv]
    rw [hfun, (hst.comp_hasFDerivAt z hGd).fderiv]
    simp only [_root_.smul_apply, _root_.neg_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hpa : P.starProjection (Q (z - y)) = 0 := by
      rw [hQ, map_sub, starProjection_idem, sub_self]
    have hkey : inner ℝ (Q (z - y)) (Q (S.starProjection (z - y))) =
        inner ℝ ((S.starProjection - P.starProjection) (Q (z - y))) (z - y) := by
      rw [sub_apply, hpa, sub_zero, hQ (S.starProjection (z - y)),
        inner_sub_right, ← starProjection_symm P (Q (z - y)), hpa, inner_zero_left, sub_zero,
        starProjection_symm S (Q (z - y)) (z - y)]
    rw [hkey]
    set T := S.starProjection - P.starProjection
    set a := Q (z - y)
    set w := z - y
    have hRHS : 0 ≤ 4 * L / τ * ‖T‖ * ‖w‖ := by positivity
    rcases lt_or_ge (4 - ‖a‖ ^ 2 * (τ ^ 2)⁻¹) 0 with hneg | hnn
    · rw [hst'_zero _ fun hmem ↦ (not_le.2 hneg) hmem.1, zero_mul, abs_zero]
      exact hRHS
    · have ha2 : ‖a‖ ≤ 2 * τ := by
        rw [sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ hτ2] at hnn
        nlinarith [norm_nonneg a]
      have hd : |deriv Real.smoothTransition (4 - ‖a‖ ^ 2 * (τ ^ 2)⁻¹)| ≤ L := by
        simpa only [Real.norm_eq_abs] using hL (4 - ‖a‖ ^ 2 * (τ ^ 2)⁻¹)
      have hX : |inner ℝ (T a) w| ≤ ‖T‖ * (2 * τ) * ‖w‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((T.le_opNorm a).trans
            (mul_le_mul_of_nonneg_left ha2 (norm_nonneg _))) (norm_nonneg _))
      calc |deriv Real.smoothTransition (4 - ‖a‖ ^ 2 * (τ ^ 2)⁻¹) *
            -((τ ^ 2)⁻¹ * (2 * inner ℝ (T a) w))|
          = |deriv Real.smoothTransition (4 - ‖a‖ ^ 2 * (τ ^ 2)⁻¹)| *
            ((τ ^ 2)⁻¹ * (2 * |inner ℝ (T a) w|)) := by
            rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hτ2), abs_two]
        _ ≤ L * ((τ ^ 2)⁻¹ * (2 * (‖T‖ * (2 * τ) * ‖w‖))) := by
            gcongr
        _ = 4 * L / τ * ‖T‖ * ‖w‖ := by
            field_simp
            ring

private theorem exists_radial_cutoff :
    ∀ A : ℝ, 1 < A → ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ Antitone φ ∧ (∀ s, 0 ≤ φ s ∧ φ s ≤ 1) ∧
      (∀ s, s ≤ 1 → φ s = 1) ∧ (∀ s, A ^ 2 ≤ s → φ s = 0) := by
  intro A hA
  have hd : 0 < A ^ 2 - 1 := by nlinarith
  refine ⟨fun s ↦ Real.smoothTransition ((A ^ 2 - s) / (A ^ 2 - 1)), ?_, fun s s' hs ↦ ?_,
    fun s ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun s hs ↦ ?_,
    fun s hs ↦ ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  · exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hd.le)
  · exact Real.smoothTransition.one_of_one_le ((one_le_div₀ hd).2 (by linarith))
  · exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)

private theorem tendsto_cutoff_integral :
    ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (y : EuclideanSpace ℝ (Fin N)) (h : EuclideanSpace ℝ (Fin N) → ℝ) (φ : ℕ → ℝ → ℝ) (A : ℕ → ℝ) (t R : ℝ), Measurable h → (∀ z, 0 ≤ h z ∧ h z ≤ 1) → (∀ j, Measurable (φ j)) → (∀ j s, 0 ≤ φ j s ∧ φ j s ≤ 1) → (∀ j s, s ≤ 1 → φ j s = 1) → (∀ j s, A j ^ 2 ≤ s → φ j s = 0) → (∀ j, 0 < A j) → Tendsto A atTop (𝓝 1) → 0 < t → (∀ j, t * A j ≤ R) → μ (closedBall y R) ≠ ∞ → Tendsto (fun j ↦ ∫ z, φ j (‖z - y‖ ^ 2 / t ^ 2) * h z ∂μ) atTop (𝓝 (∫ z in closedBall y t, h z ∂μ)) := by
  intro N μ y h φ A t R hh h01 hφm hφ01 hφ1 hφ0 hA hAlim ht htR hμR
  rw [← integral_indicator measurableSet_closedBall]
  refine tendsto_integral_filter_of_dominated_convergence
    ((closedBall y R).indicator fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
  · have hmeas : Measurable fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z - y‖ ^ 2 / t ^ 2 := by fun_prop
    exact Eventually.of_forall fun j ↦ (((hφm j).comp hmeas).mul hh).aestronglyMeasurable
  · refine Eventually.of_forall fun j ↦ ae_of_all _ fun z ↦ ?_
    by_cases hz : z ∈ closedBall y R
    · rw [indicator_of_mem hz, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hφ01 j _).1 (h01 z).1)]
      exact (mul_le_of_le_one_left (h01 z).1 (hφ01 j _).2).trans (h01 z).2
    · have hRz : R < ‖z - y‖ := by rwa [mem_closedBall, dist_eq_norm, not_le] at hz
      have hAz : A j ≤ ‖z - y‖ / t := by
        rw [le_div_iff₀ ht]
        linarith [htR j, mul_comm (A j) t]
      have hs : A j ^ 2 ≤ ‖z - y‖ ^ 2 / t ^ 2 := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (hA j).le hAz 2
      rw [indicator_of_notMem hz, hφ0 j _ hs, zero_mul, norm_zero]
  · exact (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hμR)
  · refine ae_of_all _ fun z ↦ ?_
    by_cases hz : z ∈ closedBall y t
    · have hzt : ‖z - y‖ ≤ t := by rwa [mem_closedBall, dist_eq_norm] at hz
      have hs : ‖z - y‖ ^ 2 / t ^ 2 ≤ 1 := by
        rw [div_le_one₀ (pow_pos ht 2)]
        exact pow_le_pow_left₀ (norm_nonneg _) hzt 2
      rw [indicator_of_mem hz]
      refine tendsto_const_nhds.congr fun j ↦ ?_
      rw [hφ1 j _ hs, one_mul]
    · have hzt : t < ‖z - y‖ := by rwa [mem_closedBall, dist_eq_norm, not_le] at hz
      have hs : 1 < ‖z - y‖ ^ 2 / t ^ 2 := by
        rw [one_lt_div₀ (pow_pos ht 2)]
        exact pow_lt_pow_left₀ hzt ht.le two_ne_zero
      have hA2 : Tendsto (fun j ↦ A j ^ 2) atTop (𝓝 1) := by simpa using hAlim.pow 2
      rw [indicator_of_notMem hz]
      refine tendsto_const_nhds.congr' ((hA2.eventually_le_const hs).mono fun j hj ↦ ?_)
      dsimp only
      rw [hφ0 j _ hj, zero_mul]

private theorem cylinder_mass_le_of_integral_le :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (y : EuclideanSpace ℝ (Fin N)) (h : EuclideanSpace ℝ (Fin N) → ℝ) (τ σ ρ E : ℝ), Measurable h → (∀ z, 0 ≤ h z ∧ h z ≤ 1) → (∀ z, ‖(z - y) - P.starProjection (z - y)‖ < τ → h z = 1) → (∀ z, 2 * τ ≤ ‖(z - y) - P.starProjection (z - y)‖ → h z = 0) → 0 < σ → σ ≤ ρ → μ (closedBall y ρ) ≠ ∞ → (∫ z in closedBall y σ, h z ∂μ) / σ ^ n ≤ (∫ z in closedBall y ρ, h z ∂μ) / ρ ^ n + E → μ (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) / ENNReal.ofReal σ ^ n ≤ μ (closedBall y ρ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < 2 * τ}) / ENNReal.ofReal ρ ^ n + ENNReal.ofReal E := by
  intro N n μ P y h τ σ ρ E hmeas hbd h1 h0 hσ hσρ hfin hineq
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin N) ↦ ‖(z - y) - P.starProjection (z - y)‖ := by
    have hP : Continuous (P.starProjection) :=
      (P.starProjection).continuous_of_finiteDimensional
    exact ((continuous_id.sub continuous_const).sub
      (hP.comp (continuous_id.sub continuous_const))).norm
  have hS₁ : MeasurableSet {z : EuclideanSpace ℝ (Fin N) | ‖(z - y) - P.starProjection (z - y)‖ < τ} :=
    (isOpen_lt hcont continuous_const).measurableSet
  have hS₂ : MeasurableSet
      {z : EuclideanSpace ℝ (Fin N) | ‖(z - y) - P.starProjection (z - y)‖ < 2 * τ} :=
    (isOpen_lt hcont continuous_const).measurableSet
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hfinσ : μ (closedBall y σ) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono (closedBall_subset_closedBall hσρ))
  have hU₁fin : μ (closedBall y σ ∩
      {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) ≠ ∞ :=
    ne_top_of_le_ne_top hfinσ (measure_mono inter_subset_left)
  have hU₂fin : μ (closedBall y ρ ∩
      {z | ‖(z - y) - P.starProjection (z - y)‖ < 2 * τ}) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hint : ∀ s, μ s ≠ ∞ → IntegrableOn h s μ := fun s hs ↦
    Measure.integrableOn_of_bounded hs hmeas.aestronglyMeasurable (M := 1)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hbd z).1], (hbd z).2⟩)
  have hlow : μ.real (closedBall y σ ∩
      {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) ≤ ∫ z in closedBall y σ, h z ∂μ := by
    have heq : ∫ z in closedBall y σ ∩
        {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}, h z ∂μ =
        μ.real (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) := by
      rw [setIntegral_congr_fun (measurableSet_closedBall.inter hS₁) (g := fun _ ↦ (1 : ℝ))
        (fun z hz ↦ h1 z hz.2)]
      exact setIntegral_one_eq_measureReal
    rw [← heq]
    exact setIntegral_mono_set (hint _ hfinσ) (Eventually.of_forall fun z ↦ (hbd z).1)
      (Eventually.of_forall fun z hz ↦ hz.1)
  have hup : ∫ z in closedBall y ρ, h z ∂μ ≤ μ.real (closedBall y ρ ∩
      {z | ‖(z - y) - P.starProjection (z - y)‖ < 2 * τ}) := by
    rw [← integral_inter_add_sdiff hS₂ (hint _ hfin)]
    have hzero : ∫ z in closedBall y ρ \
        {z | ‖(z - y) - P.starProjection (z - y)‖ < 2 * τ}, h z ∂μ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ h0 z (not_lt.mp hz.2)
    rw [hzero, add_zero, ← setIntegral_one_eq_measureReal]
    exact setIntegral_mono_on (hint _ hU₂fin) (integrableOn_const hU₂fin)
      (measurableSet_closedBall.inter hS₂) fun z _ ↦ (hbd z).2
  have hσn : 0 < σ ^ n := pow_pos hσ n
  have hρn : 0 < ρ ^ n := pow_pos hρ n
  have hreal : μ.real (closedBall y σ ∩
        {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) / σ ^ n ≤
      μ.real (closedBall y ρ ∩
        {z | ‖(z - y) - P.starProjection (z - y)‖ < 2 * τ}) / ρ ^ n + E :=
    calc _ ≤ (∫ z in closedBall y σ, h z ∂μ) / σ ^ n := div_le_div_of_nonneg_right hlow hσn.le
      _ ≤ (∫ z in closedBall y ρ, h z ∂μ) / ρ ^ n + E := hineq
      _ ≤ _ := by gcongr
  have hconv : ∀ (s : Set (EuclideanSpace ℝ (Fin N))) (r : ℝ), 0 < r → μ s ≠ ∞ →
      μ s / ENNReal.ofReal r ^ n = ENNReal.ofReal (μ.real s / r ^ n) := by
    intro s r hr hs
    rw [ENNReal.ofReal_div_of_pos (pow_pos hr n), ENNReal.ofReal_pow hr.le, measureReal_def,
      ENNReal.ofReal_toReal hs]
  rw [hconv _ σ hσ hU₁fin, hconv _ ρ hρ hU₂fin]
  exact (ENNReal.ofReal_le_ofReal hreal).trans ENNReal.ofReal_add_le

private theorem hasDerivAt_cutoff_integral :
    ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (y : EuclideanSpace ℝ (Fin N)) (h : EuclideanSpace ℝ (Fin N) → ℝ) (φ : ℝ → ℝ) (A R t₀ : ℝ), Continuous h → ContDiff ℝ 1 φ → 0 < A → (∀ s, A ^ 2 ≤ s → φ s = 0) → μ (closedBall y R) ≠ ∞ → 0 < t₀ → t₀ * A < R → HasDerivAt (fun t : ℝ ↦ ∫ z, φ (‖z - y‖ ^ 2 / t ^ 2) * h z ∂μ) (∫ z, deriv φ (‖z - y‖ ^ 2 / t₀ ^ 2) * (-2 * ‖z - y‖ ^ 2 / t₀ ^ 3) * h z ∂μ) t₀ := by
  intro N μ y h φ A R t₀ hh hφ hA hφA hμ ht₀ htR
  have hRA : t₀ < R / A := (lt_div_iff₀ hA).2 htR
  obtain ⟨a, b, ha, hat, htb, hbA⟩ : ∃ a b : ℝ, 0 < a ∧ a < t₀ ∧ t₀ < b ∧ b * A < R :=
    ⟨t₀ / 2, (t₀ + R / A) / 2, half_pos ht₀, half_lt_self ht₀, by linarith,
      (lt_div_iff₀ hA).1 (by linarith)⟩
  have hKc : IsCompact (closedBall y R) := isCompact_closedBall y R
  have hKm : MeasurableSet (closedBall y R) := measurableSet_closedBall
  have hφ'0 : ∀ s, A ^ 2 < s → deriv φ s = 0 := by
    intro s hs
    have hev : φ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun u hu ↦ hφA u (le_of_lt hu)
    rw [hev.deriv_eq, deriv_const]
  have hout : ∀ t, a ≤ t → t ≤ b → ∀ z, z ∉ closedBall y R → A ^ 2 < ‖z - y‖ ^ 2 / t ^ 2 := by
    intro t hat htb z hz
    have ht : 0 < t := lt_of_lt_of_le ha hat
    have hzR : R < ‖z - y‖ := by
      rw [mem_closedBall, dist_eq_norm, not_le] at hz
      exact hz
    have htA : t * A < ‖z - y‖ := by nlinarith
    have hsq : (t * A) ^ 2 < ‖z - y‖ ^ 2 := pow_lt_pow_left₀ htA (by positivity) two_ne_zero
    rw [lt_div_iff₀ (by positivity)]
    linarith [hsq, show (t * A) ^ 2 = A ^ 2 * t ^ 2 by ring]
  have hFc : ∀ t : ℝ, Continuous fun z : EuclideanSpace ℝ (Fin N) ↦ φ (‖z - y‖ ^ 2 / t ^ 2) * h z := fun t ↦
    (hφ.continuous.comp (((continuous_id.sub continuous_const).norm.pow 2).div_const _)).mul hh
  have hφ'c : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hF'c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      deriv φ (‖p.2 - y‖ ^ 2 / p.1 ^ 2) * (-2 * ‖p.2 - y‖ ^ 2 / p.1 ^ 3) * h p.2)
      (Icc a b ×ˢ closedBall y R) := by
    have hne : ∀ p ∈ Icc a b ×ˢ closedBall y R, p.1 ≠ 0 := fun p hp ↦
      (lt_of_lt_of_le ha hp.1.1).ne'
    refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) (hh.comp continuous_snd).continuousOn
    · exact hφ'c.comp_continuousOn
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ pow_ne_zero _ (hne p hp))
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ pow_ne_zero _ (hne p hp)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hKc).exists_bound_of_continuousOn hF'c
  have h_bound : ∀ᵐ z ∂μ, ∀ t ∈ Ioo a b,
      ‖deriv φ (‖z - y‖ ^ 2 / t ^ 2) * (-2 * ‖z - y‖ ^ 2 / t ^ 3) * h z‖ ≤
        (closedBall y R).indicator (fun _ ↦ C) z := by
    refine Eventually.of_forall fun z t ht ↦ ?_
    by_cases hz : z ∈ closedBall y R
    · rw [indicator_of_mem hz]
      exact hC (t, z) ⟨Ioo_subset_Icc_self ht, hz⟩
    · rw [indicator_of_notMem hz, hφ'0 _ (hout t ht.1.le ht.2.le z hz)]
      simp
  have hbound_int : Integrable ((closedBall y R).indicator fun _ ↦ C) μ :=
    (integrable_indicator_iff hKm).2 (integrableOn_const hμ)
  have hF_int : Integrable (fun z ↦ φ (‖z - y‖ ^ 2 / t₀ ^ 2) * h z) μ := by
    obtain ⟨C₀, hC₀⟩ := hKc.exists_bound_of_continuousOn (hFc t₀).continuousOn
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero
      (Measure.integrableOn_of_bounded hμ (hFc t₀).aestronglyMeasurable
        (ae_restrict_of_forall_mem hKm hC₀)) fun z hz ↦ ?_
    rw [hφA _ (hout t₀ hat.le htb.le z hz).le, zero_mul]
  have hF'meas : AEStronglyMeasurable
      (fun z ↦ deriv φ (‖z - y‖ ^ 2 / t₀ ^ 2) * (-2 * ‖z - y‖ ^ 2 / t₀ ^ 3) * h z) μ :=
    ((hφ'c.comp (((continuous_id.sub continuous_const).norm.pow 2).div_const _)).mul
      ((((continuous_id.sub continuous_const).norm.pow 2).const_mul (-2)).div_const _)).mul
      hh |>.aestronglyMeasurable
  have h_diff : ∀ᵐ z ∂μ, ∀ t ∈ Ioo a b,
      HasDerivAt (fun t ↦ φ (‖z - y‖ ^ 2 / t ^ 2) * h z)
        (deriv φ (‖z - y‖ ^ 2 / t ^ 2) * (-2 * ‖z - y‖ ^ 2 / t ^ 3) * h z) t := by
    refine Eventually.of_forall fun z t ht ↦ ?_
    have ht0 : t ≠ 0 := (lt_trans ha ht.1).ne'
    have hs : HasDerivAt (fun t ↦ ‖z - y‖ ^ 2 / t ^ 2) (-2 * ‖z - y‖ ^ 2 / t ^ 3) t :=
      ((hasDerivAt_const t (‖z - y‖ ^ 2)).div (hasDerivAt_pow 2 t)
        (pow_ne_zero 2 ht0)).congr_deriv (by field_simp; ring)
    exact ((hφ.differentiable one_ne_zero _).hasDerivAt.comp t hs).mul_const (h z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z ↦ φ (‖z - y‖ ^ 2 / t ^ 2) * h z)
    (F' := fun t z ↦ deriv φ (‖z - y‖ ^ 2 / t ^ 2) * (-2 * ‖z - y‖ ^ 2 / t ^ 3) * h z)
    (Ioo_mem_nhds hat htb) (Eventually.of_forall fun t ↦ (hFc t).aestronglyMeasurable) hF_int
    hF'meas h_bound hbound_int h_diff).2

private theorem cutoff_integrals_le_firstVariation :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (W : Varifold n U) (y : EuclideanSpace ℝ (Fin N)) (h : EuclideanSpace ℝ (Fin N) → ℝ) (φ : ℝ → ℝ) (A t : ℝ), (∀ (a : EuclideanSpace ℝ (Fin N) → ℝ) (c z : EuclideanSpace ℝ (Fin N)) (S : Grassmannian n (EuclideanSpace ℝ (Fin N))), DifferentiableAt ℝ a z → tangentialDivergence (fun w ↦ a w • (w - c)) z S = n * a z + fderiv ℝ a z (S.starProjection (z - c))) → ContDiff ℝ 1 h → (∀ z, 0 ≤ h z) → ContDiff ℝ 1 φ → Antitone φ → 0 < A → (∀ s, A ^ 2 ≤ s → φ s = 0) → 0 < t → closedBall y (t * A) ⊆ U → (n : ℝ) * (∫ z, φ (‖z - y‖ ^ 2 / t ^ 2) * h z ∂W.weight) - t * (∫ z, deriv φ (‖z - y‖ ^ 2 / t ^ 2) * (-2 * ‖z - y‖ ^ 2 / t ^ 3) * h z ∂W.weight) + (∫ p, φ (‖p.1 - y‖ ^ 2 / t ^ 2) * fderiv ℝ h p.1 (p.2.starProjection (p.1 - y)) ∂W.toMeasure) ≤ W.firstVariation (fun z ↦ (h z * φ (‖z - y‖ ^ 2 / t ^ 2)) • (z - y)) := by
  intro N n U W y h φ A t hDiv hh hh0 hφ hφa hA hcut ht hU
  have hKc : IsCompact (closedBall y (t * A)) := isCompact_closedBall y (t * A)
  have hout : ∀ z : EuclideanSpace ℝ (Fin N), z ∉ closedBall y (t * A) → A ^ 2 < ‖z - y‖ ^ 2 / t ^ 2 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, not_le] at hz
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos ht hA]
  have hφ0 : ∀ z : EuclideanSpace ℝ (Fin N), z ∉ closedBall y (t * A) → φ (‖z - y‖ ^ 2 / t ^ 2) = 0 :=
    fun z hz ↦ hcut _ (hout z hz).le
  have hdφ0 : ∀ z : EuclideanSpace ℝ (Fin N), z ∉ closedBall y (t * A) →
      deriv φ (‖z - y‖ ^ 2 / t ^ 2) = 0 := by
    intro z hz
    have hev : φ =ᶠ[𝓝 (‖z - y‖ ^ 2 / t ^ 2)] fun _ ↦ 0 :=
      (eventually_gt_nhds (hout z hz)).mono fun s hs ↦ hcut s hs.le
    rw [hev.deriv_eq, deriv_const]
  have hs : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z - y‖ ^ 2 / t ^ 2) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _
  have ha : ContDiff ℝ 1 (fun z ↦ h z * φ (‖z - y‖ ^ 2 / t ^ 2)) := hh.mul (hφ.comp hs)
  have hX : ContDiff ℝ 1 (fun z ↦ (h z * φ (‖z - y‖ ^ 2 / t ^ 2)) • (z - y)) :=
    ha.smul (contDiff_id.sub contDiff_const)
  have hXK : tsupport (fun z ↦ (h z * φ (‖z - y‖ ^ 2 / t ^ 2)) • (z - y)) ⊆
      closedBall y (t * A) := by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    by_contra hzK
    exact hz (by simp only [hφ0 z hzK, mul_zero, zero_smul])
  have hdiv := W.integrable_tangentialDivergence _ hX
    (hKc.of_isClosed_subset (isClosed_tsupport _) hXK) (hXK.trans hU)
  have hint : ∀ F : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) → ℝ, Continuous F →
      (∀ p : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), p.1 ∉ closedBall y (t * A) → F p = 0) →
      Integrable F W.toMeasure := by
    intro F hF hF0
    have hKG : IsCompact (closedBall y (t * A) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) :=
      hKc.prod isCompact_univ
    obtain ⟨C, hC⟩ := hKG.exists_bound_of_continuousOn hF.continuousOn
    have hOn : IntegrableOn F (closedBall y (t * A) ×ˢ univ) W.toMeasure :=
      Measure.integrableOn_of_bounded (W.finite_on_compact _ hKc hU) hF.aestronglyMeasurable
        ((ae_restrict_iff' (isClosed_closedBall.measurableSet.prod MeasurableSet.univ)).mpr
          (Eventually.of_forall hC))
    exact hOn.integrable_of_forall_notMem_eq_zero fun p hp ↦ hF0 p fun h1 ↦ hp ⟨h1, mem_univ _⟩
  have hhc : Continuous h := hh.continuous
  have hφs : Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ φ (‖z - y‖ ^ 2 / t ^ 2)) :=
    hφ.continuous.comp hs.continuous
  have hdφ : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hf1 : Integrable (fun p : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
      φ (‖p.1 - y‖ ^ 2 / t ^ 2) * h p.1) W.toMeasure :=
    hint _ ((hφs.mul hhc).comp continuous_fst) fun p hp ↦ by rw [hφ0 p.1 hp, zero_mul]
  have hf2 : Integrable (fun p : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
      deriv φ (‖p.1 - y‖ ^ 2 / t ^ 2) * (-2 * ‖p.1 - y‖ ^ 2 / t ^ 3) * h p.1) W.toMeasure :=
    hint _ (by fun_prop) fun p hp ↦ by rw [hdφ0 p.1 hp, zero_mul, zero_mul]
  have hG : ∀ p : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)),
      fderiv ℝ h p.1 (p.2.starProjection (p.1 - y)) =
        tangentialDivergence (fun w ↦ h w • (w - y)) p.1 p.2 - n * h p.1 := fun p ↦ by
    rw [hDiv h y p.1 p.2 (hh.differentiable_one p.1)]
    ring
  have hf3 : Integrable (fun p : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
      φ (‖p.1 - y‖ ^ 2 / t ^ 2) * fderiv ℝ h p.1 (p.2.starProjection (p.1 - y)))
      W.toMeasure := by
    refine hint _ ?_ fun p hp ↦ by rw [hφ0 p.1 hp, zero_mul]
    simp_rw [hG]
    exact (hφs.comp continuous_fst).mul
      ((continuous_tangentialDivergence (hh.smul (contDiff_id.sub contDiff_const))).sub
        (continuous_const.mul (hhc.comp continuous_fst)))
  have hpt : ∀ p : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)),
      (n : ℝ) * (φ (‖p.1 - y‖ ^ 2 / t ^ 2) * h p.1) -
          t * (deriv φ (‖p.1 - y‖ ^ 2 / t ^ 2) * (-2 * ‖p.1 - y‖ ^ 2 / t ^ 3) * h p.1) +
          φ (‖p.1 - y‖ ^ 2 / t ^ 2) * fderiv ℝ h p.1 (p.2.starProjection (p.1 - y)) ≤
        tangentialDivergence (fun z ↦ (h z * φ (‖z - y‖ ^ 2 / t ^ 2)) • (z - y))
          p.1 p.2 := by
    rintro ⟨z, S⟩
    dsimp only
    have hg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ 2)
        (2 • (innerSL ℝ (z - y)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) z :=
      ((hasFDerivAt_id z).sub_const y).norm_sq
    have hη : HasDerivAt (fun r : ℝ ↦ φ (r / t ^ 2))
        (deriv φ (‖z - y‖ ^ 2 / t ^ 2) * (1 / t ^ 2)) (‖z - y‖ ^ 2) :=
      HasDerivAt.comp (h₂ := φ) (h := fun r : ℝ ↦ r / t ^ 2) (‖z - y‖ ^ 2)
        (hφ.differentiable_one _).hasDerivAt ((hasDerivAt_id' _).div_const _)
    have hcomp : HasFDerivAt ((fun r : ℝ ↦ φ (r / t ^ 2)) ∘ fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ 2)
        ((deriv φ (‖z - y‖ ^ 2 / t ^ 2) * (1 / t ^ 2)) •
          (2 • (innerSL ℝ (z - y)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))))) z :=
      hη.comp_hasFDerivAt z hg
    have hfd : HasFDerivAt (fun x ↦ h x * φ (‖x - y‖ ^ 2 / t ^ 2))
        (h z • ((deriv φ (‖z - y‖ ^ 2 / t ^ 2) * (1 / t ^ 2)) •
          (2 • (innerSL ℝ (z - y)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))))) +
          φ (‖z - y‖ ^ 2 / t ^ 2) • fderiv ℝ h z) z :=
      (hh.differentiable_one z).hasFDerivAt.fun_mul hcomp
    rw [hDiv _ y z S (ha.differentiable_one z), hfd.fderiv]
    have hP : inner ℝ (S.starProjection (z - y)) (S.starProjection (z - y)) =
        inner ℝ (z - y) (S.starProjection (z - y)) := by
      rw [show inner ℝ (S.starProjection (z - y)) (S.starProjection (z - y)) =
          inner ℝ (z - y) (S.starProjection (S.starProjection (z - y))) from
        starProjection_symm S (z - y) (S.starProjection (z - y)),
        starProjection_idem]
    have hip : inner ℝ (z - y) (S.starProjection (z - y)) ≤ ‖z - y‖ ^ 2 := by
      linarith [norm_sub_sq_real (z - y) (S.starProjection (z - y)),
        real_inner_self_eq_norm_sq (S.starProjection (z - y)), sq_nonneg ‖z - y - S.starProjection (z - y)‖]
    have hnn : 0 ≤ h z * -deriv φ (‖z - y‖ ^ 2 / t ^ 2) *
        (‖z - y‖ ^ 2 - inner ℝ (z - y) (S.starProjection (z - y))) / t ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (hh0 z) (neg_nonneg.mpr hφa.deriv_nonpos))
        (sub_nonneg.mpr hip)) (by positivity)
    have ht3 : t * (deriv φ (‖z - y‖ ^ 2 / t ^ 2) * (-2 * ‖z - y‖ ^ 2 / t ^ 3) * h z) =
        deriv φ (‖z - y‖ ^ 2 / t ^ 2) * (-2 * ‖z - y‖ ^ 2 / t ^ 2) * h z := by
      field_simp
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [ht3, ← sub_nonneg]
    convert mul_nonneg zero_le_two hnn using 1
    ring
  have hw1 : ∫ z, φ (‖z - y‖ ^ 2 / t ^ 2) * h z ∂W.weight =
      ∫ p, φ (‖p.1 - y‖ ^ 2 / t ^ 2) * h p.1 ∂W.toMeasure :=
    integral_map measurable_fst.aemeasurable (hφs.mul hhc).aestronglyMeasurable
  have hw2 : ∫ z, deriv φ (‖z - y‖ ^ 2 / t ^ 2) * (-2 * ‖z - y‖ ^ 2 / t ^ 3) * h z ∂W.weight =
      ∫ p, deriv φ (‖p.1 - y‖ ^ 2 / t ^ 2) * (-2 * ‖p.1 - y‖ ^ 2 / t ^ 3) * h p.1 ∂W.toMeasure :=
    integral_map measurable_fst.aemeasurable (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin N) ↦
      deriv φ (‖z - y‖ ^ 2 / t ^ 2) * (-2 * ‖z - y‖ ^ 2 / t ^ 3) * h z).aestronglyMeasurable
  have hf12 : Integrable (fun p : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
      (n : ℝ) * (φ (‖p.1 - y‖ ^ 2 / t ^ 2) * h p.1) -
        t * (deriv φ (‖p.1 - y‖ ^ 2 / t ^ 2) * (-2 * ‖p.1 - y‖ ^ 2 / t ^ 3) * h p.1)) W.toMeasure :=
    (hf1.const_mul _).sub (hf2.const_mul _)
  calc _ = ∫ p, ((n : ℝ) * (φ (‖p.1 - y‖ ^ 2 / t ^ 2) * h p.1) -
          t * (deriv φ (‖p.1 - y‖ ^ 2 / t ^ 2) * (-2 * ‖p.1 - y‖ ^ 2 / t ^ 3) * h p.1) +
          φ (‖p.1 - y‖ ^ 2 / t ^ 2) * fderiv ℝ h p.1 (p.2.starProjection (p.1 - y)))
          ∂W.toMeasure := by
        rw [integral_add hf12 hf3, integral_sub (hf1.const_mul _) (hf2.const_mul _),
          integral_const_mul, integral_const_mul, hw1, hw2]
    _ ≤ _ := integral_mono (hf12.add hf3) hdiv hpt

private theorem abs_gradient_term_le :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (W : Varifold n U) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (y : EuclideanSpace ℝ (Fin N)) (ε M A t : ℝ) (h : EuclideanSpace ℝ (Fin N) → ℝ) (φ : ℝ → ℝ), 0 ≤ ε → 0 ≤ M → 0 < A → 0 < t → (∫⁻ z in closedBall y (t * A) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖ ∂W.toMeasure) ≤ ENNReal.ofReal (ε * (t * A) ^ n) → (∀ (z : EuclideanSpace ℝ (Fin N)) (S : Grassmannian n (EuclideanSpace ℝ (Fin N))), |fderiv ℝ h z (S.starProjection (z - y))| ≤ M * ‖S.starProjection - P.starProjection‖ * ‖z - y‖) → (∀ s, 0 ≤ φ s ∧ φ s ≤ 1) → (∀ s, A ^ 2 ≤ s → φ s = 0) → |∫ p, φ (‖p.1 - y‖ ^ 2 / t ^ 2) * fderiv ℝ h p.1 (p.2.starProjection (p.1 - y)) ∂W.toMeasure| ≤ M * A ^ (n + 1) * ε * t ^ (n + 1) := by
  intro N n U W P y ε M A t h φ hε hM hA ht htilt hgrad hφ hφA
  have htA : 0 < t * A := mul_pos ht hA
  have hMtA : 0 ≤ M * (t * A) := mul_nonneg hM htA.le
  have hpt : ∀ p : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)),
      ENNReal.ofReal ‖φ (‖p.1 - y‖ ^ 2 / t ^ 2) *
          fderiv ℝ h p.1 (p.2.starProjection (p.1 - y))‖ ≤
        (closedBall y (t * A) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))).indicator
          (fun z ↦ ENNReal.ofReal (M * (t * A)) * ENNReal.ofReal
            ‖z.2.starProjection - P.starProjection‖) p := by
    intro p
    by_cases hp : p ∈ closedBall y (t * A) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))
    · rw [Set.indicator_of_mem hp, ← ENNReal.ofReal_mul hMtA]
      apply ENNReal.ofReal_le_ofReal
      have hdist : ‖p.1 - y‖ ≤ t * A := by
        have h1 := hp.1
        rwa [mem_closedBall, dist_eq_norm] at h1
      have hφ1 : |φ (‖p.1 - y‖ ^ 2 / t ^ 2)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hφ (‖p.1 - y‖ ^ 2 / t ^ 2)]
      rw [Real.norm_eq_abs, abs_mul]
      calc |φ (‖p.1 - y‖ ^ 2 / t ^ 2)| * |fderiv ℝ h p.1 (p.2.starProjection (p.1 - y))|
          ≤ 1 * |fderiv ℝ h p.1 (p.2.starProjection (p.1 - y))| :=
            mul_le_mul_of_nonneg_right hφ1 (abs_nonneg _)
        _ = |fderiv ℝ h p.1 (p.2.starProjection (p.1 - y))| := one_mul _
        _ ≤ M * ‖p.2.starProjection - P.starProjection‖ *
              ‖p.1 - y‖ := hgrad p.1 p.2
        _ ≤ M * ‖p.2.starProjection - P.starProjection‖ *
              (t * A) := mul_le_mul_of_nonneg_left hdist (mul_nonneg hM (norm_nonneg _))
        _ = M * (t * A) * ‖p.2.starProjection - P.starProjection‖ := by
            ring
    · rw [Set.indicator_of_notMem hp]
      have hdist : t * A < ‖p.1 - y‖ := by
        have h1 : p.1 ∉ closedBall y (t * A) := fun h1 ↦ hp ⟨h1, mem_univ _⟩
        rwa [mem_closedBall, dist_eq_norm, not_le] at h1
      have hs : A ^ 2 ≤ ‖p.1 - y‖ ^ 2 / t ^ 2 := by
        rw [le_div_iff₀ (pow_pos ht 2)]
        calc A ^ 2 * t ^ 2 = (t * A) ^ 2 := by ring
          _ ≤ ‖p.1 - y‖ ^ 2 := pow_le_pow_left₀ htA.le hdist.le 2
      rw [hφA _ hs, zero_mul, norm_zero, ENNReal.ofReal_zero]
  have hlint : ∫⁻ p, ENNReal.ofReal ‖φ (‖p.1 - y‖ ^ 2 / t ^ 2) *
        fderiv ℝ h p.1 (p.2.starProjection (p.1 - y))‖ ∂W.toMeasure ≤
      ENNReal.ofReal (M * (t * A) * (ε * (t * A) ^ n)) := by
    calc ∫⁻ p, ENNReal.ofReal ‖φ (‖p.1 - y‖ ^ 2 / t ^ 2) *
          fderiv ℝ h p.1 (p.2.starProjection (p.1 - y))‖ ∂W.toMeasure
        ≤ ∫⁻ p, (closedBall y (t * A) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))).indicator
          (fun z ↦ ENNReal.ofReal (M * (t * A)) * ENNReal.ofReal
            ‖z.2.starProjection - P.starProjection‖) p
            ∂W.toMeasure := lintegral_mono hpt
      _ ≤ ∫⁻ z in closedBall y (t * A) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
          ENNReal.ofReal (M * (t * A)) * ENNReal.ofReal
            ‖z.2.starProjection - P.starProjection‖
            ∂W.toMeasure := lintegral_indicator_le _ _
      _ = ENNReal.ofReal (M * (t * A)) *
          ∫⁻ z in closedBall y (t * A) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
            ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖
            ∂W.toMeasure := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (M * (t * A)) * ENNReal.ofReal (ε * (t * A) ^ n) := by gcongr
      _ = ENNReal.ofReal (M * (t * A) * (ε * (t * A) ^ n)) :=
          (ENNReal.ofReal_mul hMtA).symm
  calc |∫ p, φ (‖p.1 - y‖ ^ 2 / t ^ 2) *
        fderiv ℝ h p.1 (p.2.starProjection (p.1 - y)) ∂W.toMeasure|
      = ‖∫ p, φ (‖p.1 - y‖ ^ 2 / t ^ 2) *
        fderiv ℝ h p.1 (p.2.starProjection (p.1 - y)) ∂W.toMeasure‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ (∫⁻ p, ENNReal.ofReal ‖φ (‖p.1 - y‖ ^ 2 / t ^ 2) *
        fderiv ℝ h p.1 (p.2.starProjection (p.1 - y))‖ ∂W.toMeasure).toReal :=
        norm_integral_le_lintegral_norm _
    _ ≤ (ENNReal.ofReal (M * (t * A) * (ε * (t * A) ^ n))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    _ = M * (t * A) * (ε * (t * A) ^ n) :=
        ENNReal.toReal_ofReal (mul_nonneg hMtA (mul_nonneg hε (pow_nonneg htA.le n)))
    _ = M * A ^ (n + 1) * ε * t ^ (n + 1) := by ring

private theorem abs_firstVariation_le_mul_totalVariationMeasure :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (W : Varifold n U) (X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (K : Set (EuclideanSpace ℝ (Fin N))) (B : ℝ), ∀ hW : W.hasLocallyBoundedFirstVariation, ContDiff ℝ 1 X → IsCompact K → K ⊆ U → tsupport X ⊆ K → (∀ z, ‖X z‖ ≤ B) → ENNReal.ofReal |W.firstVariation X| ≤ ENNReal.ofReal B * W.totalVariationMeasure hW K := by
  intro N n U W X K B hW hX hK hKU hXK hXB
  let T : TestVectorField U :=
    ⟨X, hX, hK.of_isClosed_subset (isClosed_tsupport X) hXK, hXK.trans hKU⟩
  set μ := W.totalVariationMeasure hW
  set ν := W.polarField hW
  have hrep : W.isFirstVariationPolarRepresentation μ ν :=
    W.isFirstVariationPolarRepresentation_polarField hW
  have hfv : W.firstVariation X = -∫ x, inner ℝ (ν x) (X x) ∂μ := (hrep.2.2 T).2
  rw [hfv, abs_neg, ← Real.enorm_eq_ofReal_abs]
  calc ‖∫ x, inner ℝ (ν x) (X x) ∂μ‖ₑ ≤ ∫⁻ x, ‖inner ℝ (ν x) (X x)‖ₑ ∂μ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, K.indicator (fun _ ↦ ENNReal.ofReal B) x ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hrep.2.1] with x hx
        by_cases hxK : x ∈ K
        · rw [indicator_of_mem hxK, Real.enorm_eq_ofReal_abs]
          apply ENNReal.ofReal_le_ofReal
          have hb := norm_inner_le_norm (𝕜 := ℝ) (ν x) (X x)
          rw [Real.norm_eq_abs, hx, one_mul] at hb
          exact hb.trans (hXB x)
        · have hz : X x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxK (hXK h)
          simp only [hz, inner_zero_right, enorm_zero, indicator_of_notMem hxK, le_refl]
    _ = ENNReal.ofReal B * μ K := lintegral_indicator_const hK.measurableSet _

private theorem tangentialDivergence_smul_sub :
    ∀ (N n : ℕ) (a : EuclideanSpace ℝ (Fin N) → ℝ) (y z : EuclideanSpace ℝ (Fin N)) (S : Grassmannian n (EuclideanSpace ℝ (Fin N))), DifferentiableAt ℝ a z → tangentialDivergence (fun w ↦ a w • (w - y)) z S = n * a z + fderiv ℝ a z (S.starProjection (z - y)) := by
  intro N n a y z S ha
  have hD : fderiv ℝ (fun w ↦ a w • (w - y)) z =
      a z • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) +
        (1 : ℝ) • (fderiv ℝ a z).smulRight (z - y) := by
    have hsub : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin N) ↦ w - y) z :=
      differentiableAt_fun_id.sub_const y
    rw [fderiv_fun_smul ha hsub, fderiv_sub_const, fderiv_fun_id, one_smul]
  have h := trace_radialEndomorphism S.toSubmodule (a z) 1 (fderiv ℝ a z) (z - y)
  rw [S.finrank_eq, one_mul, mul_comm] at h
  rw [tangentialDivergence, hD]
  exact h

private theorem weighted_radial_monotonicity :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (W : Varifold n U) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (y : EuclideanSpace ℝ (Fin N)) (ε K M A : ℝ) (h : EuclideanSpace ℝ (Fin N) → ℝ) (φ : ℝ → ℝ), ∀ hW : W.hasLocallyBoundedFirstVariation, ball y 1 ⊆ U → 0 < ε → 0 ≤ K → 0 ≤ M → (∀ r : ℝ, 0 < r → r < 1 → W.totalVariationMeasure hW (closedBall y r) ≤ ENNReal.ofReal ε * W.weight (closedBall y r)) → (∀ r : ℝ, 0 < r → r < 1 → (∫⁻ z in closedBall y r ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖ ∂W.toMeasure) ≤ ENNReal.ofReal (ε * r ^ n)) → (∀ r : ℝ, 0 < r → r < 1 → W.weight (closedBall y r) ≤ ENNReal.ofReal (K * r ^ n)) → ContDiff ℝ 1 h → (∀ z, 0 ≤ h z ∧ h z ≤ 1) → (∀ (z : EuclideanSpace ℝ (Fin N)) (S : Grassmannian n (EuclideanSpace ℝ (Fin N))), |fderiv ℝ h z (S.starProjection (z - y))| ≤ M * ‖S.starProjection - P.starProjection‖ * ‖z - y‖) → ContDiff ℝ 1 φ → Antitone φ → (∀ s, 0 ≤ φ s ∧ φ s ≤ 1) → 0 < A → A ≤ 2 → (∀ s, A ^ 2 ≤ s → φ s = 0) → ∀ σ ρ : ℝ, 0 < σ → σ ≤ ρ → ρ * A < 1 → (∫ z, φ (‖z - y‖ ^ 2 / σ ^ 2) * h z ∂W.weight) / σ ^ n ≤ (∫ z, φ (‖z - y‖ ^ 2 / ρ ^ 2) * h z ∂W.weight) / ρ ^ n + 2 ^ (n + 1) * (M + K) * ε * ρ := by
  intro N n U W P y ε K M A h φ hW hU hε hK hM hvar htilt hmass hh hh01 hDh hφ hφanti hφ01 hA
    hA2 hφA σ ρ hσ hσρ hρA
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 ^ (n + 1) * (M + K) * ε := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]; exact mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (add_nonneg hM hK)) hε.le
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (ρ * A + 1) / 2 := ⟨_, rfl⟩
  have hρAR : ρ * A < R := by rw [hR]; linarith
  have hRfin : W.weight (closedBall y R) ≠ ∞ :=
    W.weight_finite_on_compact _ (isCompact_closedBall y R)
      ((closedBall_subset_ball (by rw [hR]; linarith)).trans hU)
  have key : ∀ t, σ ≤ t → t ≤ ρ →
      -(C * t ^ (n + 1)) ≤
        t * (∫ z, deriv φ (‖z - y‖ ^ 2 / t ^ 2) * (-2 * ‖z - y‖ ^ 2 / t ^ 3) * h z ∂W.weight) -
          n * (∫ z, φ (‖z - y‖ ^ 2 / t ^ 2) * h z ∂W.weight) := by
    intro t hσt htρ
    have ht0 : 0 < t := hσ.trans_le hσt
    have htA0 : 0 < t * A := mul_pos ht0 hA
    have htA1 : t * A < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right htρ hA.le) hρA
    have hball : closedBall y (t * A) ⊆ U := (closedBall_subset_ball htA1).trans hU
    have hlow := cutoff_integrals_le_firstVariation N n U W y h φ A t
      (tangentialDivergence_smul_sub N n) hh (fun z ↦ (hh01 z).1) hφ hφanti
      hA hφA ht0 hball
    have hgrad := abs_gradient_term_le N n U W P y ε M A t h φ hε.le
      hM hA ht0 (htilt (t * A) htA0 htA1) hDh hφ01 hφA
    have hvanish : ∀ z : EuclideanSpace ℝ (Fin N), t * A ≤ ‖z - y‖ → φ (‖z - y‖ ^ 2 / t ^ 2) = 0 := by
      intro z hz
      apply hφA
      rw [le_div_iff₀ (pow_pos ht0 2)]
      calc A ^ 2 * t ^ 2 = (t * A) ^ 2 := by ring
        _ ≤ ‖z - y‖ ^ 2 := pow_le_pow_left₀ htA0.le hz 2
    have hX1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin N) ↦ (h z * φ (‖z - y‖ ^ 2 / t ^ 2)) • (z - y)) := by
      have hsq : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z - y‖ ^ 2 / t ^ 2) :=
        ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _
      exact (hh.mul (hφ.comp hsq)).smul (contDiff_id.sub contDiff_const)
    have hsupp : tsupport (fun z : EuclideanSpace ℝ (Fin N) ↦ (h z * φ (‖z - y‖ ^ 2 / t ^ 2)) • (z - y)) ⊆
        closedBall y (t * A) := by
      refine closure_minimal ?_ isClosed_closedBall
      intro z hz
      rw [mem_closedBall, dist_eq_norm]
      by_contra hlt
      exact hz (by simp [hvanish z (not_le.mp hlt).le])
    have hbound : ∀ z, ‖(fun z : EuclideanSpace ℝ (Fin N) ↦ (h z * φ (‖z - y‖ ^ 2 / t ^ 2)) • (z - y)) z‖ ≤
        t * A := by
      intro z
      by_cases hz : t * A ≤ ‖z - y‖
      · simp [hvanish z hz, htA0.le]
      · have h1 : |h z * φ (‖z - y‖ ^ 2 / t ^ 2)| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg (hh01 z).1 (hφ01 _).1)]
          calc h z * φ (‖z - y‖ ^ 2 / t ^ 2) ≤ 1 * 1 :=
                mul_le_mul (hh01 z).2 (hφ01 _).2 (hφ01 _).1 zero_le_one
            _ = 1 := one_mul 1
        change ‖(h z * φ (‖z - y‖ ^ 2 / t ^ 2)) • (z - y)‖ ≤ t * A
        rw [norm_smul, Real.norm_eq_abs]
        calc |h z * φ (‖z - y‖ ^ 2 / t ^ 2)| * ‖z - y‖ ≤ 1 * (t * A) :=
              mul_le_mul h1 (not_le.mp hz).le (norm_nonneg _) zero_le_one
          _ = t * A := one_mul _
    have hδ : |W.firstVariation (fun z ↦ (h z * φ (‖z - y‖ ^ 2 / t ^ 2)) • (z - y))| ≤
        K * A ^ (n + 1) * ε * t ^ (n + 1) := by
      have hfv := abs_firstVariation_le_mul_totalVariationMeasure N n U W
        (fun z ↦ (h z * φ (‖z - y‖ ^ 2 / t ^ 2)) • (z - y)) (closedBall y (t * A)) (t * A) hW hX1
        (isCompact_closedBall y (t * A)) hball hsupp hbound
      have hchain : ENNReal.ofReal |W.firstVariation
          (fun z ↦ (h z * φ (‖z - y‖ ^ 2 / t ^ 2)) • (z - y))| ≤
          ENNReal.ofReal (t * A * (ε * (K * (t * A) ^ n))) := by
        calc ENNReal.ofReal |W.firstVariation
              (fun z ↦ (h z * φ (‖z - y‖ ^ 2 / t ^ 2)) • (z - y))|
            ≤ ENNReal.ofReal (t * A) * W.totalVariationMeasure hW (closedBall y (t * A)) := hfv
          _ ≤ ENNReal.ofReal (t * A) * (ENNReal.ofReal ε * W.weight (closedBall y (t * A))) :=
            mul_le_mul_of_nonneg_left (hvar (t * A) htA0 htA1) zero_le
          _ ≤ ENNReal.ofReal (t * A) * (ENNReal.ofReal ε * ENNReal.ofReal (K * (t * A) ^ n)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hmass (t * A) htA0 htA1) zero_le) zero_le
          _ = ENNReal.ofReal (t * A * (ε * (K * (t * A) ^ n))) := by
            rw [ENNReal.ofReal_mul htA0.le, ENNReal.ofReal_mul hε.le]
      calc |W.firstVariation (fun z ↦ (h z * φ (‖z - y‖ ^ 2 / t ^ 2)) • (z - y))|
          ≤ t * A * (ε * (K * (t * A) ^ n)) :=
            (ENNReal.ofReal_le_ofReal_iff (mul_nonneg htA0.le (mul_nonneg hε.le
              (mul_nonneg hK (pow_nonneg htA0.le n))))).mp hchain
        _ = K * A ^ (n + 1) * ε * t ^ (n + 1) := by ring
    have hA' : (M + K) * ε * t ^ (n + 1) * A ^ (n + 1) ≤
        (M + K) * ε * t ^ (n + 1) * 2 ^ (n + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hA2 (n + 1))
        (mul_nonneg (mul_nonneg (add_nonneg hM hK) hε.le) (pow_nonneg ht0.le _))
    have hG := (abs_le.mp hgrad).1
    have hδ' := (abs_le.mp hδ).2
    rw [hC]
    linarith
  have alg : ∀ t I J : ℝ, 0 < t → -(C * t ^ (n + 1)) ≤ t * J - n * I →
      0 ≤ (J * t ^ n - I * (n * t ^ (n - 1))) / (t ^ n) ^ 2 + C * 1 := by
    intro t I J ht0 hk
    have hpow : ∀ m : ℕ, (m : ℝ) * t ^ (m - 1) * t = m * t ^ m := by
      intro m
      rcases m with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]
        ring
    have htn : 0 < t ^ n := pow_pos ht0 n
    have h1 : t ^ n * (-(C * t ^ (n + 1))) ≤ t ^ n * (t * J - n * I) :=
      mul_le_mul_of_nonneg_left hk htn.le
    have h2 : -C * (t ^ n) ^ 2 * t ≤ (J * t ^ n - I * (n * t ^ (n - 1))) * t := by
      have e1 : -C * (t ^ n) ^ 2 * t = t ^ n * (-(C * t ^ (n + 1))) := by ring
      have e2 : (J * t ^ n - I * (n * t ^ (n - 1))) * t = t ^ n * (t * J - n * I) := by
        calc (J * t ^ n - I * (n * t ^ (n - 1))) * t =
            J * t ^ n * t - I * ((n : ℝ) * t ^ (n - 1) * t) := by ring
          _ = t ^ n * (t * J - n * I) := by rw [hpow n]; ring
      rw [e1, e2]
      exact h1
    have h3 : -C ≤ (J * t ^ n - I * (n * t ^ (n - 1))) / (t ^ n) ^ 2 := by
      rw [le_div_iff₀ (pow_pos htn 2)]
      exact le_of_mul_le_mul_right h2 ht0
    linarith
  have hderiv : ∀ t, σ ≤ t → t ≤ ρ →
      HasDerivAt (fun s ↦ (∫ z, φ (‖z - y‖ ^ 2 / s ^ 2) * h z ∂W.weight) / s ^ n + C * s)
        (((∫ z, deriv φ (‖z - y‖ ^ 2 / t ^ 2) * (-2 * ‖z - y‖ ^ 2 / t ^ 3) * h z ∂W.weight) *
            t ^ n - (∫ z, φ (‖z - y‖ ^ 2 / t ^ 2) * h z ∂W.weight) * (n * t ^ (n - 1))) /
          (t ^ n) ^ 2 + C * 1) t := by
    intro t hσt htρ
    have ht0 : 0 < t := hσ.trans_le hσt
    have hI := hasDerivAt_cutoff_integral N W.weight y h φ A R t
      hh.continuous hφ hA hφA hRfin ht0
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right htρ hA.le) hρAR)
    exact (hI.div (hasDerivAt_pow n t) (pow_ne_zero n ht0.ne')).add
      ((hasDerivAt_id' t).const_mul C)
  have hmono : MonotoneOn
      (fun s ↦ (∫ z, φ (‖z - y‖ ^ 2 / s ^ 2) * h z ∂W.weight) / s ^ n + C * s) (Icc σ ρ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc σ ρ)
      (fun t ht ↦ (hderiv t ht.1 ht.2).continuousAt.continuousWithinAt) (fun t ht ↦ ?_)
      (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (hderiv t ht.1.le ht.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hderiv t ht.1.le ht.2.le).deriv]
      exact alg t _ _ (hσ.trans ht.1) (key t ht.1.le ht.2.le)
  have hF := hmono ⟨le_rfl, hσρ⟩ ⟨hσρ, le_rfl⟩ hσρ
  have hCσ : 0 ≤ C * σ := mul_nonneg hC0 hσ.le
  simp only at hF
  rw [← hC]
  linarith

private theorem cylinder_monotonicity :
    ∀ (N n : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set (EuclideanSpace ℝ (Fin N))) (W : Varifold n U) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (y : EuclideanSpace ℝ (Fin N)) (ε K : ℝ), ∀ hW : W.hasLocallyBoundedFirstVariation, ball y 1 ⊆ U → 0 < ε → 0 ≤ K → (∀ r : ℝ, 0 < r → r < 1 → W.totalVariationMeasure hW (closedBall y r) ≤ ENNReal.ofReal ε * W.weight (closedBall y r)) → (∀ r : ℝ, 0 < r → r < 1 → (∫⁻ z in closedBall y r ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖ ∂W.toMeasure) ≤ ENNReal.ofReal (ε * r ^ n)) → (∀ r : ℝ, 0 < r → r < 1 → W.weight (closedBall y r) ≤ ENNReal.ofReal (K * r ^ n)) → ∀ τ σ ρ : ℝ, 0 < τ → τ ≤ 1 → 0 < σ → σ ≤ ρ → ρ < 1 → W.weight (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) / ENNReal.ofReal σ ^ n ≤ W.weight (closedBall y ρ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < 2 * τ}) / ENNReal.ofReal ρ ^ n + ENNReal.ofReal (C * (1 + K) * ε * ρ / τ) := by
  intro N n
  obtain ⟨M₀, hM₀, hweight⟩ := exists_cylinder_weight
  refine ⟨2 ^ (n + 1) * (M₀ + 1), mul_nonneg (pow_nonneg zero_le_two _) (by linarith), ?_⟩
  intro U W P y ε K hW hU hε hK hvar htilt hmass τ σ ρ hτ hτ1 hσ hσρ hρ
  have hρ0 : 0 < ρ := hσ.trans_le hσρ
  obtain ⟨h, hh, hh01, hh1, hh0, hDh⟩ := hweight N n P y τ hτ
  have hhm : Measurable h := hh.continuous.measurable
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (1 + ρ) / 2 := ⟨_, rfl⟩
  have hR1 : R < 1 := by rw [hR]; linarith
  obtain ⟨A, hA1, hA2, hρA, hAlim⟩ : ∃ A : ℕ → ℝ, (∀ j, 1 < A j) ∧ (∀ j, A j ≤ 2) ∧
      (∀ j, ρ * A j ≤ R) ∧ Tendsto A atTop (𝓝 1) := by
    have hx : ∀ j : ℕ, 0 < 1 / ((j : ℝ) + 1) ∧ 1 / ((j : ℝ) + 1) ≤ 1 := fun j ↦
      ⟨by positivity, (div_le_one₀ (by positivity)).2 (by linarith [j.cast_nonneg (α := ℝ)])⟩
    refine ⟨fun j ↦ 1 + (1 - ρ) / 2 * (1 / ((j : ℝ) + 1)), fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · nlinarith [mul_pos (sub_pos.2 hρ) (hx j).1]
    · nlinarith [mul_nonneg hρ0.le (hx j).1.le, (hx j).2]
    · rw [hR]
      nlinarith [mul_nonneg (sub_nonneg.2 hρ.le) (sub_nonneg.2 hρ.le),
        mul_nonneg (mul_nonneg hρ0.le (sub_nonneg.2 hρ.le)) (sub_nonneg.2 (hx j).2)]
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((1 - ρ) / 2)).const_add 1
  have hA0 : ∀ j, 0 < A j := fun j ↦ zero_lt_one.trans (hA1 j)
  choose φ hφ hφanti hφ01 hφ1 hφ0 using fun j ↦
    exists_radial_cutoff (A j) (hA1 j)
  have hj : ∀ j, (∫ z, φ j (‖z - y‖ ^ 2 / σ ^ 2) * h z ∂W.weight) / σ ^ n ≤
      (∫ z, φ j (‖z - y‖ ^ 2 / ρ ^ 2) * h z ∂W.weight) / ρ ^ n +
        2 ^ (n + 1) * (M₀ / τ + K) * ε * ρ := fun j ↦
    weighted_radial_monotonicity N n U W P y ε K (M₀ / τ) (A j) h (φ j)
      hW hU hε hK (div_nonneg hM₀ hτ.le) hvar htilt hmass hh hh01 hDh (hφ j) (hφanti j) (hφ01 j)
      (hA0 j) (hA2 j) (hφ0 j) σ ρ hσ hσρ ((hρA j).trans_lt hR1)
  have hRfin : W.weight (closedBall y R) ≠ ∞ :=
    W.weight_finite_on_compact _ (isCompact_closedBall y R) ((closedBall_subset_ball hR1).trans hU)
  have hlim : ∀ t, 0 < t → t ≤ ρ →
      Tendsto (fun j ↦ ∫ z, φ j (‖z - y‖ ^ 2 / t ^ 2) * h z ∂W.weight) atTop
        (𝓝 (∫ z in closedBall y t, h z ∂W.weight)) := fun t ht htρ ↦
    tendsto_cutoff_integral N W.weight y h φ A t R hhm hh01
      (fun j ↦ (hφ j).continuous.measurable) hφ01 hφ1 hφ0 hA0 hAlim ht
      (fun j ↦ (mul_le_mul_of_nonneg_right htρ (hA0 j).le).trans (hρA j)) hRfin
  have hI : (∫ z in closedBall y σ, h z ∂W.weight) / σ ^ n ≤
      (∫ z in closedBall y ρ, h z ∂W.weight) / ρ ^ n + 2 ^ (n + 1) * (M₀ / τ + K) * ε * ρ :=
    le_of_tendsto_of_tendsto' ((hlim σ hσ hσρ).div_const _)
      (((hlim ρ hρ0 le_rfl).div_const _).add_const _) hj
  have hMK : M₀ / τ + K ≤ (M₀ + 1) * (1 + K) / τ := by
    rw [div_add' _ _ _ hτ.ne', div_le_div_iff_of_pos_right hτ]
    nlinarith [mul_nonneg hM₀ hK, mul_nonneg hK (sub_nonneg.2 hτ1)]
  have hE : 2 ^ (n + 1) * (M₀ / τ + K) * ε * ρ ≤
      2 ^ (n + 1) * (M₀ + 1) * (1 + K) * ε * ρ / τ :=
    calc 2 ^ (n + 1) * (M₀ / τ + K) * ε * ρ = 2 ^ (n + 1) * ε * ρ * (M₀ / τ + K) := by ring
      _ ≤ 2 ^ (n + 1) * ε * ρ * ((M₀ + 1) * (1 + K) / τ) :=
        mul_le_mul_of_nonneg_left hMK (mul_pos (mul_pos (pow_pos two_pos _) hε) hρ0).le
      _ = 2 ^ (n + 1) * (M₀ + 1) * (1 + K) * ε * ρ / τ := by ring
  exact cylinder_mass_le_of_integral_le N n W.weight P y h τ σ ρ
    (2 ^ (n + 1) * (M₀ + 1) * (1 + K) * ε * ρ / τ) hhm hh01 hh1 hh0 hσ hσρ
    (W.weight_finite_on_compact _ (isCompact_closedBall y ρ) ((closedBall_subset_ball hρ).trans hU))
    (by linarith)

private theorem cylinder_grouping :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (s Z : Finset (EuclideanSpace ℝ (Fin N))) (d ρ S u : ℝ), (∀ y ∈ s, P.starProjection y = x) → Z ⊆ s → 0 < d → (∀ y ∈ s, ∀ y' ∈ s, y ≠ y' → d ≤ ‖y - y'‖) → 0 < ρ → 0 ≤ S → S ≤ u * ρ → u ≤ 1 → (∀ y ∈ s, ∃ z ∈ Z, ‖y - z‖ ≤ S) → ∑ y ∈ s, μ (closedBall y ρ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < d / 2}) / ENNReal.ofReal ρ ^ n ≤ ENNReal.ofReal (1 + (2 ^ n - 1) * u) * ∑ y ∈ Z, μ (closedBall y (ρ + S) ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < d / 2 + S}) / ENNReal.ofReal (ρ + S) ^ n := by
  intro N n μ P x s Z d ρ S u hpx hZs hd hsep hρ hS hSu hu1 hcov
  classical
  have hsub : ∀ a b : EuclideanSpace ℝ (Fin N),
      P.starProjection (a - b) = P.starProjection a - P.starProjection b :=
    fun a b ↦ map_sub (P.starProjection) a b
  have hadd : ∀ a b : EuclideanSpace ℝ (Fin N),
      P.starProjection (a + b) = P.starProjection a + P.starProjection b :=
    fun a b ↦ map_add (P.starProjection) a b
  have hcont : Continuous (P.starProjection) :=
    (P.starProjection).continuous_of_finiteDimensional
  have hfibre : ∀ y ∈ s, ∀ y' ∈ s, P.starProjection (y - y') = 0 := fun y hy y' hy' ↦ by
    rw [hsub, hpx y hy, hpx y' hy', sub_self]
  have hu0 : 0 ≤ u := by nlinarith
  choose! r hrZ hrS using hcov
  have hfib : ∀ w ∈ Z, ∑ y ∈ s with r y = w,
      μ (closedBall y ρ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < d / 2}) ≤
        μ (closedBall w (ρ + S) ∩
          {z | ‖(z - w) - P.starProjection (z - w)‖ < d / 2 + S}) := by
    intro w hw
    rw [← measure_biUnion_finset]
    · refine measure_mono (iUnion₂_subset fun y hy z hz ↦ ?_)
      obtain ⟨hys, rfl⟩ := Finset.mem_filter.1 hy
      have hws : r y ∈ s := hZs (hrZ y hys)
      obtain ⟨hzball, hzcyl⟩ := hz
      rw [mem_closedBall, dist_eq_norm] at hzball
      have hq : (z - r y) - P.starProjection (z - r y) =
          ((z - y) - P.starProjection (z - y)) + (y - r y) := by
        have h1 : z - r y = (z - y) + (y - r y) := by abel
        rw [h1, hadd, hfibre y hys (r y) hws, add_zero]
        abel
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm]
        calc ‖z - r y‖ = ‖(z - y) + (y - r y)‖ := by congr 1; abel
          _ ≤ ‖z - y‖ + ‖y - r y‖ := norm_add_le _ _
          _ ≤ ρ + S := add_le_add hzball (hrS y hys)
      · change ‖(z - r y) - P.starProjection (z - r y)‖ < d / 2 + S
        rw [hq]
        calc _ ≤ ‖(z - y) - P.starProjection (z - y)‖ + ‖y - r y‖ := norm_add_le _ _
          _ < d / 2 + S := add_lt_add_of_lt_of_le hzcyl (hrS y hys)
    · intro y hy y' hy' hne
      have hys : y ∈ s := (Finset.mem_filter.1 hy).1
      have hy's : y' ∈ s := (Finset.mem_filter.1 hy').1
      refine Set.disjoint_left.2 fun z hz hz' ↦ ?_
      have h1 : ‖(z - y) - P.starProjection (z - y)‖ < d / 2 := hz.2
      have h2 : ‖(z - y') - P.starProjection (z - y')‖ < d / 2 := hz'.2
      have hkey : y - y' = ((z - y') - P.starProjection (z - y')) -
          ((z - y) - P.starProjection (z - y)) := by
        have h3 : P.starProjection (z - y') - P.starProjection (z - y) =
            P.starProjection (y - y') := by
          rw [← hsub]
          congr 1
          abel
        rw [hfibre y hys y' hy's, sub_eq_zero] at h3
        rw [h3]
        abel
      have h4 : ‖y - y'‖ < d := by
        rw [hkey]
        calc _ ≤ ‖(z - y') - P.starProjection (z - y')‖ +
              ‖(z - y) - P.starProjection (z - y)‖ := norm_sub_le _ _
          _ < d / 2 + d / 2 := add_lt_add h2 h1
          _ = d := add_halves d
      linarith [hsep y hys y' hy's hne]
    · intro y _
      refine measurableSet_closedBall.inter (IsOpen.measurableSet ?_)
      exact isOpen_lt (by fun_prop) continuous_const
  have hF1 : ∀ k : ℕ, (1 + u) ^ k ≤ 1 + (2 ^ k - 1) * u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      calc (1 + u) ^ (k + 1) = (1 + u) ^ k * (1 + u) := pow_succ _ _
        _ ≤ (1 + (2 ^ k - 1) * u) * (1 + u) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ ≤ 1 + (2 ^ (k + 1) - 1) * u := by
          rw [pow_succ]
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h2k) hu0) (sub_nonneg.2 hu1)]
  have hk1 : (1 : ℝ) ≤ 1 + (2 ^ n - 1) * u := by
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  have hreal : (ρ + S) ^ n ≤ (1 + (2 ^ n - 1) * u) * ρ ^ n := by
    calc (ρ + S) ^ n ≤ ((1 + u) * ρ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = (1 + u) ^ n * ρ ^ n := mul_pow _ _ _
      _ ≤ (1 + (2 ^ n - 1) * u) * ρ ^ n :=
          mul_le_mul_of_nonneg_right (hF1 n) (pow_nonneg hρ.le n)
  have hκ : ENNReal.ofReal (ρ + S) ^ n ≤
      ENNReal.ofReal (1 + (2 ^ n - 1) * u) * ENNReal.ofReal ρ ^ n := by
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow hρ.le,
      ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hκ0 : ENNReal.ofReal (1 + (2 ^ n - 1) * u) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hresc : ∀ X : ℝ≥0∞, X / ENNReal.ofReal ρ ^ n ≤
      ENNReal.ofReal (1 + (2 ^ n - 1) * u) * (X / ENNReal.ofReal (ρ + S) ^ n) := by
    intro X
    rw [← ENNReal.mul_div_mul_left X (ENNReal.ofReal ρ ^ n) hκ0 ENNReal.ofReal_ne_top,
      ← mul_div_assoc]
    exact ENNReal.div_le_div_left hκ _
  calc ∑ y ∈ s, μ (closedBall y ρ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < d / 2}) /
        ENNReal.ofReal ρ ^ n
      = ∑ w ∈ Z, ∑ y ∈ s with r y = w,
          μ (closedBall y ρ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < d / 2}) /
            ENNReal.ofReal ρ ^ n :=
        (Finset.sum_fiberwise_of_maps_to hrZ _).symm
    _ = ∑ w ∈ Z, (∑ y ∈ s with r y = w,
          μ (closedBall y ρ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < d / 2})) /
            ENNReal.ofReal ρ ^ n := by
        simp_rw [ENNReal.sum_div]
    _ ≤ ∑ w ∈ Z, μ (closedBall w (ρ + S) ∩
          {z | ‖(z - w) - P.starProjection (z - w)‖ < d / 2 + S}) / ENNReal.ofReal ρ ^ n :=
        Finset.sum_le_sum fun w hw ↦ ENNReal.div_le_div_right (hfib w hw) _
    _ ≤ ∑ w ∈ Z, ENNReal.ofReal (1 + (2 ^ n - 1) * u) * (μ (closedBall w (ρ + S) ∩
          {z | ‖(z - w) - P.starProjection (z - w)‖ < d / 2 + S}) /
            ENNReal.ofReal (ρ + S) ^ n) :=
        Finset.sum_le_sum fun w _ ↦ hresc _
    _ = _ := (Finset.mul_sum _ _ _).symm

private theorem ball_ratio_le_of_monotoneOn :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (x y : EuclideanSpace ℝ (Fin N)) (δ ε σ : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < ε → ε ≤ δ ^ 4 → ‖y - x‖ < ε → MonotoneOn (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (ε * r)) * μ (closedBall y r) / ENNReal.ofReal r ^ n) (Ioo 0 1) → 0 < σ → σ ≤ δ ^ 2 → μ (closedBall y σ) / ENNReal.ofReal σ ^ n ≤ ENNReal.ofReal (1 + 2 ^ (n + 2) * δ ^ 2) * μ (closedBall x 1) := by
  intro N n μ x y δ ε σ hδ hδ2 hε hεδ hyx hmono hσ hσδ
  have hδsq : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have hδ4 : δ ^ 4 ≤ δ ^ 2 := by nlinarith [pow_pos hδ 2]
  have hεδ2 : ε ≤ δ ^ 2 := hεδ.trans hδ4
  have hε4 : ε ≤ 1 / 4 := hεδ2.trans hδsq
  have hσ1 : σ < 1 := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have h1ε1 : 1 - ε < 1 := by linarith
  have hσle : σ ≤ 1 - ε := by linarith
  have hf : ENNReal.ofReal (Real.exp (ε * σ)) * μ (closedBall y σ) / ENNReal.ofReal σ ^ n ≤
      ENNReal.ofReal (Real.exp (ε * (1 - ε))) * μ (closedBall y (1 - ε)) /
        ENNReal.ofReal (1 - ε) ^ n :=
    hmono ⟨hσ, hσ1⟩ ⟨h1ε, h1ε1⟩ hσle
  have hlow : μ (closedBall y σ) / ENNReal.ofReal σ ^ n ≤
      ENNReal.ofReal (Real.exp (ε * σ)) * μ (closedBall y σ) / ENNReal.ofReal σ ^ n := by
    refine ENNReal.div_le_div_right ?_ _
    calc μ (closedBall y σ) = 1 * μ (closedBall y σ) := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp (ε * σ)) * μ (closedBall y σ) :=
        mul_le_mul' (ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))) le_rfl
  have hball : closedBall y (1 - ε) ⊆ closedBall x 1 := by
    apply closedBall_subset_closedBall'
    rw [dist_eq_norm]
    linarith
  have hexp : ENNReal.ofReal (Real.exp (ε * (1 - ε))) ≤ ENNReal.ofReal (Real.exp ε) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
  have hup : ENNReal.ofReal (Real.exp (ε * (1 - ε))) * μ (closedBall y (1 - ε)) /
        ENNReal.ofReal (1 - ε) ^ n ≤
      ENNReal.ofReal (Real.exp ε) * μ (closedBall x 1) / ENNReal.ofReal (1 - ε) ^ n :=
    ENNReal.div_le_div_right (mul_le_mul' hexp (measure_mono hball)) _
  have hrw : ENNReal.ofReal (Real.exp ε) * μ (closedBall x 1) / ENNReal.ofReal (1 - ε) ^ n =
      ENNReal.ofReal (Real.exp ε / (1 - ε) ^ n) * μ (closedBall x 1) := by
    rw [ENNReal.mul_div_right_comm, ← ENNReal.ofReal_pow h1ε.le,
      ← ENNReal.ofReal_div_of_pos (pow_pos h1ε n)]
  have hF1 : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ k : ℕ, (1 + u) ^ k ≤ 1 + (2 ^ k - 1) * u := by
    intro u hu0 hu1 k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      calc (1 + u) ^ (k + 1) = (1 + u) ^ k * (1 + u) := pow_succ _ _
        _ ≤ (1 + (2 ^ k - 1) * u) * (1 + u) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = 1 + 2 ^ k * u + (2 ^ k - 1) * u ^ 2 := by ring
        _ ≤ 1 + 2 ^ k * u + (2 ^ k - 1) * u := by
          have hu2 : u ^ 2 ≤ u := by nlinarith
          have := mul_le_mul_of_nonneg_left hu2 (sub_nonneg.2 h2k)
          linarith
        _ = 1 + (2 ^ (k + 1) - 1) * u := by ring
  have hinv : 1 / (1 - ε) ≤ 1 + 2 * ε := by
    rw [div_le_iff₀ h1ε]
    nlinarith
  have hF2 : Real.exp ε ≤ 1 + 2 * ε :=
    (Real.exp_bound_div_one_sub_of_interval hε.le (by linarith)).trans hinv
  have hpow : 1 / (1 - ε) ^ n ≤ 1 + (2 ^ n - 1) * (2 * ε) := by
    calc 1 / (1 - ε) ^ n = (1 / (1 - ε)) ^ n := (one_div_pow _ _).symm
      _ ≤ (1 + 2 * ε) ^ n := pow_le_pow_left₀ (one_div_nonneg.2 h1ε.le) hinv n
      _ ≤ 1 + (2 ^ n - 1) * (2 * ε) := hF1 (2 * ε) (by linarith) (by linarith) n
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hreal : Real.exp ε / (1 - ε) ^ n ≤ 1 + 2 ^ (n + 2) * δ ^ 2 := by
    calc Real.exp ε / (1 - ε) ^ n = Real.exp ε * (1 / (1 - ε) ^ n) := (mul_one_div _ _).symm
      _ ≤ (1 + 2 * ε) * (1 + (2 ^ n - 1) * (2 * ε)) :=
        mul_le_mul hF2 hpow (one_div_nonneg.2 (pow_nonneg h1ε.le n)) (by linarith)
      _ = 1 + 2 ^ n * (2 * ε) + (2 ^ n - 1) * (4 * ε ^ 2) := by ring
      _ ≤ 1 + 2 ^ n * (2 * ε) + 2 ^ n * (4 * ε ^ 2) := by
        have := mul_le_mul_of_nonneg_right (sub_le_self (2 ^ n : ℝ) zero_le_one)
          (by positivity : (0 : ℝ) ≤ 4 * ε ^ 2)
        linarith
      _ ≤ 1 + 2 ^ n * (2 * ε) + 2 ^ n * (2 * ε) := by
        have h4 : 4 * ε ^ 2 ≤ 2 * ε := by nlinarith
        have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 ^ n)
        linarith
      _ = 1 + 2 ^ (n + 2) * ε := by ring
      _ ≤ 1 + 2 ^ (n + 2) * δ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hεδ2 (by positivity : (0 : ℝ) ≤ 2 ^ (n + 2))
        linarith
  calc μ (closedBall y σ) / ENNReal.ofReal σ ^ n
      ≤ ENNReal.ofReal (Real.exp (ε * σ)) * μ (closedBall y σ) / ENNReal.ofReal σ ^ n := hlow
    _ ≤ ENNReal.ofReal (Real.exp (ε * (1 - ε))) * μ (closedBall y (1 - ε)) /
          ENNReal.ofReal (1 - ε) ^ n := hf
    _ ≤ ENNReal.ofReal (Real.exp ε) * μ (closedBall x 1) / ENNReal.ofReal (1 - ε) ^ n := hup
    _ = ENNReal.ofReal (Real.exp ε / (1 - ε) ^ n) * μ (closedBall x 1) := hrw
    _ ≤ ENNReal.ofReal (1 + 2 ^ (n + 2) * δ ^ 2) * μ (closedBall x 1) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl

private theorem exists_cluster_selection :
    ∀ (N : ℕ) (s : Finset (EuclideanSpace ℝ (Fin N))) (d : ℝ), 2 ≤ s.card → 0 < d → (∃ y ∈ s, ∃ y' ∈ s, y ≠ y' ∧ ‖y - y'‖ ≤ d) → ∃ (Z : Finset (EuclideanSpace ℝ (Fin N))) (S : ℝ), Z ⊆ s ∧ Z.card < s.card ∧ 0 ≤ S ∧ S ≤ (10 * (s.card : ℝ)) ^ s.card * d ∧ (∀ y ∈ s, ∃ z ∈ Z, ‖y - z‖ ≤ S) ∧ ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → 2 * d + 4 * S ≤ ‖z - z'‖ := by
  intro N s d hk hd hclose
  classical
  let Adm : ℕ → Prop := fun m ↦ ∃ (Z : Finset (EuclideanSpace ℝ (Fin N))) (S : ℝ), Z ⊆ s ∧ Z.Nonempty ∧
    Z.card = m ∧ m < s.card ∧ 0 ≤ S ∧ (∀ y ∈ s, ∃ z ∈ Z, ‖y - z‖ ≤ S) ∧
    S ≤ d * ((5 : ℝ) ^ (s.card - m) - 1) / 2
  obtain ⟨y₀, hy₀, y₁, hy₁, hne, hdist⟩ := hclose
  have hstart : Adm (s.card - 1) := by
    refine ⟨s.erase y₁, d, Finset.erase_subset _ _, ⟨y₀, Finset.mem_erase.2 ⟨hne, hy₀⟩⟩,
      Finset.card_erase_of_mem hy₁, by omega, hd.le, fun y hy ↦ ?_, ?_⟩
    · by_cases hyy : y = y₁
      · rw [hyy]
        exact ⟨y₀, Finset.mem_erase.2 ⟨hne, hy₀⟩, by rw [norm_sub_rev]; exact hdist⟩
      · exact ⟨y, Finset.mem_erase.2 ⟨hyy, hy⟩, by simpa using hd.le⟩
    · rw [show s.card - (s.card - 1) = 1 by omega]
      linarith
  have hex : ∃ m, Adm m := ⟨_, hstart⟩
  obtain ⟨Z, S, hZs, ⟨z₀, hz₀⟩, hZcard, hmk, hS0, hcov, hSb⟩ := Nat.find_spec hex
  have hm1 : 1 ≤ Nat.find hex := hZcard ▸ Finset.card_pos.2 ⟨z₀, hz₀⟩
  have hsep : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → 2 * d + 4 * S ≤ ‖z - z'‖ := by
    intro z hz z' hz' hzz'
    refine le_of_not_gt fun hlt ↦ ?_
    have hadm : Adm (Nat.find hex - 1) := by
      refine ⟨Z.erase z', 2 * d + 5 * S, (Finset.erase_subset _ _).trans hZs,
        ⟨z, Finset.mem_erase.2 ⟨hzz', hz⟩⟩, by rw [Finset.card_erase_of_mem hz', hZcard],
        by omega, by linarith, fun y hy ↦ ?_, ?_⟩
      · obtain ⟨z'', hz'', hyz''⟩ := hcov y hy
        by_cases h : z'' = z'
        · rw [h] at hyz''
          refine ⟨z, Finset.mem_erase.2 ⟨hzz', hz⟩, ?_⟩
          calc ‖y - z‖ = ‖(y - z') + (z' - z)‖ := by rw [sub_add_sub_cancel]
            _ ≤ ‖y - z'‖ + ‖z' - z‖ := norm_add_le _ _
            _ ≤ 2 * d + 5 * S := by rw [norm_sub_rev z' z]; linarith
        · exact ⟨z'', Finset.mem_erase.2 ⟨h, hz''⟩, by linarith⟩
      · rw [show s.card - (Nat.find hex - 1) = (s.card - Nat.find hex) + 1 by omega, pow_succ]
        linarith
    have := Nat.find_min' hex hadm
    omega
  refine ⟨Z, S, hZs, hZcard ▸ hmk, hS0, ?_, hcov, hsep⟩
  have h5 : (5 : ℝ) ^ (s.card - Nat.find hex) ≤ 5 ^ s.card :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h10 : (5 : ℝ) ^ s.card ≤ (10 * (s.card : ℝ)) ^ s.card := by
    refine pow_le_pow_left₀ (by norm_num) ?_ _
    have : (2 : ℝ) ≤ s.card := by exact_mod_cast hk
    linarith
  have hpos : (0 : ℝ) ≤ 5 ^ s.card := by positivity
  nlinarith

private theorem cluster_reduction_step :
    ∀ (N n : ℕ) (K : ℝ) (m : ℕ), 0 ≤ K → ∀ δ ε : ℝ, 0 < δ → δ ≤ 1 / (4 * (10 * ((m : ℝ) + 1)) ^ (m + 1)) → 0 < ε → ε ≤ δ ^ 4 → ∀ (μ : Measure (EuclideanSpace ℝ (Fin N))) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (s : Finset (EuclideanSpace ℝ (Fin N))), 2 ≤ s.card → s.card ≤ m + 1 → (∀ y ∈ s, P.starProjection y = x ∧ ‖y - P.starProjection y‖ < ε ∧ ∀ τ σ ρ : ℝ, 0 < τ → τ ≤ 1 → 0 < σ → σ ≤ ρ → ρ < 1 → μ (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) / ENNReal.ofReal σ ^ n ≤ μ (closedBall y ρ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < 2 * τ}) / ENNReal.ofReal ρ ^ n + ENNReal.ofReal (K * ε * ρ / τ)) → ∀ σ τ : ℝ, 0 < σ → σ ≤ δ ^ 2 → 2 * δ ^ 2 * σ ≤ τ → (∀ y ∈ s, ∀ y' ∈ s, y ≠ y' → 4 * τ ≤ ‖y - y'‖) → ∃ (Z : Finset (EuclideanSpace ℝ (Fin N))) (σ' τ' : ℝ), Z ⊆ s ∧ Z.card ≤ m ∧ 0 < σ' ∧ σ' ≤ δ ^ 2 ∧ 2 * δ ^ 2 * σ' ≤ τ' ∧ (∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → 4 * τ' ≤ ‖z - z'‖) ∧ ∑ y ∈ s, μ (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) / ENNReal.ofReal σ ^ n ≤ ENNReal.ofReal (1 + (2 ^ n - 1) * (4 * (10 * ((m : ℝ) + 1)) ^ (m + 1)) * δ ^ 2) * ∑ y ∈ Z, μ (closedBall y σ' ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < τ'}) / ENNReal.ofReal σ' ^ n + ENNReal.ofReal (((m : ℝ) + 1) * K * δ ^ 2) := by
  intro N n K m hK δ ε hδ hδa hε hεδ μ P x s hs2 hsm hy σ τ hσ hσδ hστ hsep
  classical
  set a : ℝ := 4 * (10 * ((m : ℝ) + 1)) ^ (m + 1) with ha_def
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : (1 : ℝ) ≤ 10 * ((m : ℝ) + 1) := by linarith
  have hpow : 10 * ((m : ℝ) + 1) ≤ (10 * ((m : ℝ) + 1)) ^ (m + 1) := by
    calc 10 * ((m : ℝ) + 1) = (10 * ((m : ℝ) + 1)) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hm1 (by omega)
  have ha40 : 40 ≤ a := by rw [ha_def]; linarith
  have ha0 : 0 < a := by linarith
  have haδ : a * δ ≤ 1 := by
    rw [le_div_iff₀ ha0] at hδa
    linarith [mul_comm a δ]
  have h40δ : 40 * δ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ha40 hδ.le
    linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hδ2pos : 0 < δ ^ 2 := by positivity
  have hδ2le : δ ^ 2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_left hδ.le hδ1
  have h2δ2 : 2 * δ ^ 2 ≤ 1 := by linarith
  have hδ4 : δ ^ 4 ≤ δ ^ 2 := by
    have : δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
    rw [this]; exact mul_le_of_le_one_left hδ2pos.le (hδ2le.trans hδ1)
  have hu1 : a * δ ^ 2 ≤ 1 := by
    have : a * δ ^ 2 = (a * δ) * δ := by ring
    rw [this]
    calc (a * δ) * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right haδ hδ.le
      _ ≤ 1 := by linarith
  have hτpos : 0 < τ := lt_of_lt_of_le (by positivity) hστ
  have hyx : ∀ y ∈ s, ‖y - x‖ < ε := fun y hys ↦ by
    have h := hy y hys
    rw [← h.1]; exact h.2.1
  have hne : s.offDiag.Nonempty := by
    obtain ⟨y, hys, y', hy's, hyy'⟩ := Finset.one_lt_card.1 (by omega : 1 < s.card)
    exact ⟨(y, y'), Finset.mem_offDiag.2 ⟨hys, hy's, hyy'⟩⟩
  obtain ⟨q, hq, hqmin⟩ := Finset.exists_min_image s.offDiag (fun q ↦ ‖q.1 - q.2‖) hne
  obtain ⟨hq1, hq2, hq12⟩ := Finset.mem_offDiag.1 hq
  set d : ℝ := ‖q.1 - q.2‖ with hd_def
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hq12)
  have hdmin : ∀ y ∈ s, ∀ y' ∈ s, y ≠ y' → d ≤ ‖y - y'‖ := fun y hys y' hy's hyy' ↦
    hqmin (y, y') (Finset.mem_offDiag.2 ⟨hys, hy's, hyy'⟩)
  have hd2ε : d < 2 * ε := by
    have h1 := hyx q.1 hq1
    have h2 := hyx q.2 hq2
    calc d = ‖(q.1 - x) - (q.2 - x)‖ := by rw [hd_def]; congr 1; abel
      _ ≤ ‖q.1 - x‖ + ‖q.2 - x‖ := norm_sub_le _ _
      _ < 2 * ε := by linarith
  have h4τd : 4 * τ ≤ d := hsep q.1 hq1 q.2 hq2 hq12
  set ρ : ℝ := d / (4 * δ ^ 2) with hρ_def
  have hρ0 : 0 < ρ := by positivity
  have hdρ : d = 4 * δ ^ 2 * ρ := by
    rw [hρ_def]; field_simp
  have hσρ : σ ≤ ρ := by
    have h1 : δ ^ 2 * (2 * σ) ≤ δ ^ 2 * ρ := by linarith
    have h2 : 2 * σ ≤ ρ := le_of_mul_le_mul_left h1 hδ2pos
    linarith
  have hρδ : ρ < δ ^ 2 / 2 := by
    have : 4 * δ ^ 2 * ρ < 4 * δ ^ 2 * (δ ^ 2 / 2) := by
      calc 4 * δ ^ 2 * ρ = d := hdρ.symm
        _ < 2 * ε := hd2ε
        _ ≤ 2 * δ ^ 4 := by linarith
        _ = 4 * δ ^ 2 * (δ ^ 2 / 2) := by ring
    exact lt_of_mul_lt_mul_left this (by positivity)
  have hρ1 : ρ < 1 := by linarith
  have hd4pos : 0 < d / 4 := by positivity
  have hd4le : d / 4 ≤ 1 := by linarith
  have hstep3 : ∀ y ∈ s,
      μ (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) /
          ENNReal.ofReal σ ^ n ≤
        μ (closedBall y ρ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < d / 2}) /
          ENNReal.ofReal ρ ^ n + ENNReal.ofReal (K * δ ^ 2) := by
    intro y hys
    have hC := (hy y hys).2.2 (d / 4) σ ρ hd4pos hd4le hσ hσρ hρ1
    have h2 : 2 * (d / 4) = d / 2 := by ring
    rw [h2] at hC
    have hsub : closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < τ} ⊆
        closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < d / 4} := by
      refine inter_subset_inter_right _ fun z hz ↦ ?_
      have hz' : ‖(z - y) - P.starProjection (z - y)‖ < τ := hz
      change ‖(z - y) - P.starProjection (z - y)‖ < d / 4
      linarith
    have herr : K * ε * ρ / (d / 4) ≤ K * δ ^ 2 := by
      rw [div_le_iff₀ hd4pos]
      have hKε : K * ε ≤ K * δ ^ 4 := mul_le_mul_of_nonneg_left hεδ hK
      have : K * δ ^ 2 * (d / 4) = K * δ ^ 4 * ρ := by rw [hdρ]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hKε hρ0.le
    calc _ ≤ μ (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < d / 4}) /
          ENNReal.ofReal σ ^ n := ENNReal.div_le_div_right (measure_mono hsub) _
      _ ≤ _ := hC
      _ ≤ _ := add_le_add le_rfl (ENNReal.ofReal_le_ofReal herr)
  have hstep4 : ∑ y ∈ s,
      μ (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) /
          ENNReal.ofReal σ ^ n ≤
        ∑ y ∈ s, μ (closedBall y ρ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < d / 2}) /
          ENNReal.ofReal ρ ^ n + ENNReal.ofReal (((m : ℝ) + 1) * K * δ ^ 2) := by
    calc _ ≤ ∑ y ∈ s, (μ (closedBall y ρ ∩
            {z | ‖(z - y) - P.starProjection (z - y)‖ < d / 2}) /
          ENNReal.ofReal ρ ^ n + ENNReal.ofReal (K * δ ^ 2)) := Finset.sum_le_sum hstep3
      _ = _ + s.card • ENNReal.ofReal (K * δ ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const]
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard : (s.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hsm
          have hKδ : 0 ≤ K * δ ^ 2 := by positivity
          calc (s.card : ℝ) * (K * δ ^ 2) ≤ ((m : ℝ) + 1) * (K * δ ^ 2) :=
                mul_le_mul_of_nonneg_right hcard hKδ
            _ = ((m : ℝ) + 1) * K * δ ^ 2 := by ring
  obtain ⟨Z, S, hZs, hZcard, hS0, hSd, hcov, hZsep⟩ :=
    exists_cluster_selection N s d hs2 hd0 ⟨q.1, hq1, q.2, hq2, hq12, le_refl _⟩
  have hcardpow : (10 * (s.card : ℝ)) ^ s.card ≤ (10 * ((m : ℝ) + 1)) ^ (m + 1) := by
    have hcard : (s.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hsm
    calc (10 * (s.card : ℝ)) ^ s.card ≤ (10 * ((m : ℝ) + 1)) ^ s.card :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ hm1 hsm
  have hSu : S ≤ a * δ ^ 2 * ρ := by
    calc S ≤ (10 * (s.card : ℝ)) ^ s.card * d := hSd
      _ ≤ (10 * ((m : ℝ) + 1)) ^ (m + 1) * d := mul_le_mul_of_nonneg_right hcardpow hd0.le
      _ = a * δ ^ 2 * ρ := by rw [hdρ, ha_def]; ring
  have hpx : ∀ y ∈ s, P.starProjection y = x := fun y hys ↦ (hy y hys).1
  have hgroup := cylinder_grouping N n μ P x s Z d ρ S (a * δ ^ 2)
    hpx hZs hd0 hdmin hρ0 hS0 hSu hu1 hcov
  refine ⟨Z, ρ + S, d / 2 + S, hZs, by omega, by linarith, ?_, ?_, ?_, ?_⟩
  · have hSρ : a * δ ^ 2 * ρ ≤ ρ := mul_le_of_le_one_left hρ0.le hu1
    linarith
  · have h1 : 2 * δ ^ 2 * S ≤ S := mul_le_of_le_one_left hS0 h2δ2
    have h2 : 2 * δ ^ 2 * (ρ + S) = d / 2 + 2 * δ ^ 2 * S := by rw [hdρ]; ring
    rw [h2]
    linarith
  · intro z hz z' hz' hzz'
    have := hZsep z hz z' hz' hzz'
    linarith
  have hcoef : (1 + (2 ^ n - 1) * (4 * (10 * ((m : ℝ) + 1)) ^ (m + 1)) * δ ^ 2) =
      1 + (2 ^ n - 1) * (a * δ ^ 2) := by rw [ha_def]; ring
  rw [hcoef]
  calc _ ≤ _ := hstep4
    _ ≤ _ := add_le_add hgroup le_rfl

private theorem affine_bound_comp :
    ∀ (b c c' k δ : ℝ) (X Y M : ℝ≥0∞), 0 ≤ b → 0 ≤ c → 0 ≤ k → δ ^ 2 ≤ 1 → b + c + b * c ≤ c' → (1 + b) * c + k ≤ c' → X ≤ ENNReal.ofReal (1 + b * δ ^ 2) * Y + ENNReal.ofReal (k * δ ^ 2) → Y ≤ ENNReal.ofReal (1 + c * δ ^ 2) * M + ENNReal.ofReal (c * δ ^ 2) → X ≤ ENNReal.ofReal (1 + c' * δ ^ 2) * M + ENNReal.ofReal (c' * δ ^ 2) := by
  intro b c c' k δ X Y M hb hc hk hδ hbc hbck hX hY
  have hδ0 : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hδ4 : b * c * (δ ^ 2 * δ ^ 2) ≤ b * c * δ ^ 2 :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hδ0 hδ) (mul_nonneg hb hc)
  have hp : 0 ≤ 1 + b * δ ^ 2 := by positivity
  have h1 : (1 + b * δ ^ 2) * (1 + c * δ ^ 2) ≤ 1 + c' * δ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hbc hδ0]
  have h2 : (1 + b * δ ^ 2) * (c * δ ^ 2) + k * δ ^ 2 ≤ c' * δ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hbck hδ0]
  calc X ≤ ENNReal.ofReal (1 + b * δ ^ 2) * Y + ENNReal.ofReal (k * δ ^ 2) := hX
    _ ≤ ENNReal.ofReal (1 + b * δ ^ 2) *
          (ENNReal.ofReal (1 + c * δ ^ 2) * M + ENNReal.ofReal (c * δ ^ 2)) +
          ENNReal.ofReal (k * δ ^ 2) := by gcongr
    _ = ENNReal.ofReal ((1 + b * δ ^ 2) * (1 + c * δ ^ 2)) * M +
          ENNReal.ofReal ((1 + b * δ ^ 2) * (c * δ ^ 2) + k * δ ^ 2) := by
      rw [ENNReal.ofReal_add (mul_nonneg hp (mul_nonneg hc hδ0)) (mul_nonneg hk hδ0),
        ENNReal.ofReal_mul hp, ENNReal.ofReal_mul hp]
      ring
    _ ≤ ENNReal.ofReal (1 + c' * δ ^ 2) * M + ENNReal.ofReal (c' * δ ^ 2) := by gcongr

private theorem cylinder_cluster_bound :
    ∀ (N n : ℕ) (K : ℝ) (m : ℕ), 0 ≤ K → ∃ c δm : ℝ, 0 ≤ c ∧ 0 < δm ∧ ∀ δ ε : ℝ, 0 < δ → δ ≤ δm → 0 < ε → ε ≤ δ ^ 4 → ∀ (μ : Measure (EuclideanSpace ℝ (Fin N))) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (s : Finset (EuclideanSpace ℝ (Fin N))), s.card ≤ m → (∀ y ∈ s, P.starProjection y = x ∧ ‖y - P.starProjection y‖ < ε ∧ MonotoneOn (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (ε * r)) * μ (closedBall y r) / ENNReal.ofReal r ^ n) (Ioo 0 1) ∧ ∀ τ σ ρ : ℝ, 0 < τ → τ ≤ 1 → 0 < σ → σ ≤ ρ → ρ < 1 → μ (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) / ENNReal.ofReal σ ^ n ≤ μ (closedBall y ρ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < 2 * τ}) / ENNReal.ofReal ρ ^ n + ENNReal.ofReal (K * ε * ρ / τ)) → ∀ σ τ : ℝ, 0 < σ → σ ≤ δ ^ 2 → 2 * δ ^ 2 * σ ≤ τ → (∀ y ∈ s, ∀ y' ∈ s, y ≠ y' → 4 * τ ≤ ‖y - y'‖) → ∑ y ∈ s, μ (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) / ENNReal.ofReal σ ^ n ≤ ENNReal.ofReal (1 + c * δ ^ 2) * μ (closedBall x 1) + ENNReal.ofReal (c * δ ^ 2) := by
  intro N n K m hK
  induction m with
  | zero =>
    refine ⟨0, 1 / 2, le_rfl, by norm_num, ?_⟩
    intro δ ε _ _ _ _ μ P x s hs _ σ τ _ _ _ _
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hs)]
    simp
  | succ m ih =>
    obtain ⟨c, δm, hc, hδm, H⟩ := ih
    obtain ⟨a, ha⟩ : ∃ a : ℝ, 4 * (10 * ((m : ℝ) + 1)) ^ (m + 1) = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, (2 ^ n - 1) * a = b := ⟨_, rfl⟩
    obtain ⟨c', hc'⟩ : ∃ c' : ℝ,
        max (2 ^ (n + 2)) (max (b + c + b * c) ((1 + b) * c + ((m : ℝ) + 1) * K)) = c' :=
      ⟨_, rfl⟩
    have ha40 : 40 ≤ a := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h10 : (10 : ℝ) ≤ 10 * ((m : ℝ) + 1) := by linarith
      have hpow : 10 * ((m : ℝ) + 1) ≤ (10 * ((m : ℝ) + 1)) ^ (m + 1) :=
        le_self_pow₀ (by linarith) (Nat.succ_ne_zero m)
      rw [← ha]
      linarith
    have hb0 : 0 ≤ b := by
      rw [← hb]
      exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by linarith)
    have hk0 : 0 ≤ ((m : ℝ) + 1) * K := mul_nonneg (by positivity) hK
    have h2n : (2 : ℝ) ^ (n + 2) ≤ c' := by
      rw [← hc']
      exact le_max_left _ _
    have hc'1 : b + c + b * c ≤ c' := by
      rw [← hc']
      exact (le_max_left _ _).trans (le_max_right _ _)
    have hc'2 : (1 + b) * c + ((m : ℝ) + 1) * K ≤ c' := by
      rw [← hc']
      exact (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨c', min δm (1 / a), (by positivity : (0 : ℝ) ≤ 2 ^ (n + 2)).trans h2n,
      lt_min hδm (one_div_pos.mpr (by linarith)), ?_⟩
    intro δ ε hδ hδle hε hεle μ P x s hs hpt σ τ hσ hσle hτ hsep
    have hδa : δ ≤ 1 / a := hδle.trans (min_le_right _ _)
    have hδhalf : δ ≤ 1 / 2 := hδa.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
    rcases Nat.lt_or_ge s.card 2 with hs2 | hs2
    · rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · simp
      have hsy : s = {y} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy, fun y' hy' ↦ Finset.card_le_one.mp (by omega) y' hy' y hy⟩
      obtain ⟨hpy, hyε, hmono, -⟩ := hpt y hy
      rw [hsy, Finset.sum_singleton]
      calc μ (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) /
            ENNReal.ofReal σ ^ n
          ≤ μ (closedBall y σ) / ENNReal.ofReal σ ^ n :=
            ENNReal.div_le_div_right (measure_mono inter_subset_left) _
        _ ≤ ENNReal.ofReal (1 + 2 ^ (n + 2) * δ ^ 2) * μ (closedBall x 1) :=
            ball_ratio_le_of_monotoneOn N n μ x y δ ε σ hδ hδhalf hε hεle
              (by rw [← hpy]; exact hyε) hmono hσ hσle
        _ ≤ ENNReal.ofReal (1 + c' * δ ^ 2) * μ (closedBall x 1) := by gcongr
        _ ≤ _ := le_self_add
    · obtain ⟨Z, σ', τ', hZs, hZm, hσ'0, hσ'le, hτ', hsepZ, hred⟩ :=
        cluster_reduction_step N n K m hK δ ε hδ (by rw [ha]; exact hδa) hε
          hεle μ P x s hs2 hs (fun y hy ↦ ⟨(hpt y hy).1, (hpt y hy).2.1, (hpt y hy).2.2.2⟩)
          σ τ hσ hσle hτ hsep
      rw [ha, hb] at hred
      exact affine_bound_comp b c c' (((m : ℝ) + 1) * K) δ _ _ _ hb0 hc
        hk0 hδ2 hc'1 hc'2 hred (H δ ε hδ (hδle.trans (min_le_left _ _)) hε hεle μ P x Z hZm
          (fun y hy ↦ hpt y (hZs hy)) σ' τ' hσ'0 hσ'le hτ' hsepZ)

theorem fibre_density_sum_bound :
    ∀ (N n : ℕ) (Λ : ℝ), 1 ≤ Λ → ∀ M : ℕ, ∃ δ' : ℝ, 0 < δ' ∧ ∀ δ ε : ℝ, 0 < δ → δ ≤ δ' → 0 < ε → ε ≤ δ ^ 4 → ∀ (U : Set (EuclideanSpace ℝ (Fin N))) (W : Varifold n U) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))), ball (0 : EuclideanSpace ℝ (Fin N)) 3 ⊆ U → ∀ hW : W.hasLocallyBoundedFirstVariation, W.weight (ball (0 : EuclideanSpace ℝ (Fin N)) 3) ≤ ENNReal.ofReal Λ → ∀ (x : EuclideanSpace ℝ (Fin N)) (s : Finset (EuclideanSpace ℝ (Fin N))) (Θ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞), s.card ≤ M → (∀ y ∈ s, P.starProjection y = x ∧ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 ∧ (∀ ρ : ℝ, 0 < ρ → ρ < 1 → W.totalVariationMeasure hW (closedBall y ρ) ≤ ENNReal.ofReal ε * W.weight (closedBall y ρ)) ∧ (∀ ρ : ℝ, 0 < ρ → ρ < 1 → (∫⁻ z in closedBall y ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ENNReal.ofReal ‖z.2.starProjection - P.starProjection‖ ∂W.toMeasure) ≤ ENNReal.ofReal (ε * ρ ^ n)) ∧ ‖y - P.starProjection y‖ < ε ∧ HasDimensionalDensityAt W.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y (Θ y)) → ∑ y ∈ s, Θ y ≤ ENNReal.ofReal (1 + δ) * W.weight (closedBall x 1) / realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) + ENNReal.ofReal δ := by
  intro N n Λ hΛ M
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  obtain ⟨C, hC0, hcyl⟩ := cylinder_monotonicity N n
  set KC : ℝ := C * (1 + Real.exp 1 * Λ)
  have hKC0 : 0 ≤ KC :=
    mul_nonneg hC0 (add_nonneg zero_le_one (mul_nonneg (Real.exp_pos 1).le hΛ0))
  obtain ⟨c, δM, hc0, hδM0, hclu⟩ := cylinder_cluster_bound N n KC M hKC0
  set A : ℝ := 2 + 2 * c + 2 * c / (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal +
    2 * (M : ℝ) * KC / (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal
  have hA0 : 0 < A := by
    have h1 : 0 ≤ 2 * c / (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal :=
      div_nonneg (mul_nonneg zero_le_two hc0) ENNReal.toReal_nonneg
    have h2 : 0 ≤ 2 * (M : ℝ) * KC / (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg M)) hKC0)
        ENNReal.toReal_nonneg
    linarith
  refine ⟨min (min δM (1 / 2)) (min (1 / 2 ^ (n + 2)) (1 / A)),
    lt_min (lt_min hδM0 (by norm_num)) (lt_min (by positivity) (one_div_pos.2 hA0)), ?_⟩
  intro δ ε hδ0 hδ' hε0 hεδ U W P hU hW hWΛ x s Θ hcard hs
  have hδM : δ ≤ δM := hδ'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : δ ≤ 1 / 2 := hδ'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδn : 2 ^ (n + 2) * δ ≤ 1 :=
    (le_div_iff₀' (by positivity)).1 (hδ'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδA : A * δ ≤ 1 :=
    (le_div_iff₀' hA0).1 (hδ'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε16 : ε ≤ 1 / 16 := hεδ.trans ((pow_le_pow_left₀ hδ0.le hδ2 4).trans (by norm_num))
  have hε1 : ε ≤ 1 := hε16.trans (by norm_num)
  have hexp : Real.exp ε ≤ 2 := by
    have h := Real.abs_exp_sub_one_le (x := ε) (by rw [abs_of_pos hε0]; exact hε1)
    rw [abs_of_pos hε0] at h
    linarith [le_abs_self (Real.exp ε - 1)]
  have hpt : ∀ y ∈ s, ‖y - x‖ < ε ∧
      MonotoneOn (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (ε * r)) * W.weight (closedBall y r) /
        ENNReal.ofReal r ^ n) (Ioo 0 1) ∧
      (∀ σ : ℝ, 0 < σ → σ < 1 →
        Θ y ≤ ENNReal.ofReal (Real.exp (ε * σ)) * dimensionalDensityQuotient W.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y σ) ∧
      ∀ τ σ ρ : ℝ, 0 < τ → τ ≤ 1 → 0 < σ → σ ≤ ρ → ρ < 1 →
        W.weight (closedBall y σ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < τ}) /
            ENNReal.ofReal σ ^ n ≤
          W.weight (closedBall y ρ ∩ {z | ‖(z - y) - P.starProjection (z - y)‖ < 2 * τ}) /
            ENNReal.ofReal ρ ^ n + ENNReal.ofReal (KC * ε * ρ / τ) := by
    intro y hy
    obtain ⟨hpy, hy2, hvar, htilt, hyP, hΘ⟩ := hs y hy
    have hsub : ball y 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 3 :=
      ball_subset_ball' (by rw [mem_closedBall] at hy2; linarith)
    obtain ⟨hmono, ⟨θ, hθ, -, hθle⟩, hgrow⟩ :=
      good_point_monotonicity N n U W y ε Λ hW (hsub.trans hU)
        hε0.le ((measure_mono hsub).trans hWΛ) hvar
    have hΘθ : Θ y = θ := tendsto_nhds_unique hΘ hθ
    refine ⟨by rw [← hpy]; exact hyP, hmono, by rw [hΘθ]; exact hθle, ?_⟩
    exact hcyl U W P y ε (Real.exp 1 * Λ) hW (hsub.trans hU) hε0
      (mul_nonneg (Real.exp_pos 1).le hΛ0) hvar htilt fun r hr0 hr1 ↦ (hgrow r hr0 hr1).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hε1) hΛ0) (pow_nonneg hr0.le n)))
  obtain hs0 | hs1 | hs2 : s.card = 0 ∨ s.card = 1 ∨ 2 ≤ s.card := by omega
  · rw [Finset.card_eq_zero.1 hs0, Finset.sum_empty]
    exact zero_le
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 hs1
    obtain ⟨hyx, -, hD, -⟩ := hpt y (Finset.mem_singleton_self y)
    rw [Finset.sum_singleton]
    exact (density_le_unit_ball_ratio N n W.weight x y (Θ y) δ ε hδ0 hδ2 hδn
      hε0 hεδ hyx hD).trans le_self_add
  · exact sum_density_le_of_separated N n W.weight P x s Θ KC c δ ε M hKC0
      hc0 hδ0 hδ2 hε0 hεδ hδA hs2 hcard
      (fun y hy ↦ ⟨(hpt y hy).1, density_le_cylinder_ratio N n W.weight
        P y (Θ y) ε KC hε0.le hexp hKC0 (hpt y hy).2.2.1 (hpt y hy).2.2.2⟩)
      (hclu δ ε hδ0 hδM hε0 hεδ W.weight P x s hcard fun y hy ↦
        ⟨(hs y hy).1, (hs y hy).2.2.2.2.1, (hpt y hy).2.1, (hpt y hy).2.2.2⟩)

end DifferentialGeometry.Analysis.GeometricMeasure.Compactness
