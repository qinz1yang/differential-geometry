/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Compactness.Integral.FlatLimitInteger
public import DifferentialGeometry.Analysis.GeometricMeasure.Compactness.Rectifiable
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.BoundaryLocalization

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal CompactlySupported Pointwise

namespace DifferentialGeometry.Analysis.GeometricMeasure.Compactness

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

private theorem densityQuotient_eq {N : ℕ} (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x r =
      μ (closedBall x r) / (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n) := by
  rw [dimensionalDensityQuotient, univ_inter, ENNReal.rpow_natCast]
  rfl

private theorem measure_le_of_ball_ratio_le :
    ∀ N : ℕ, ∃ C : ℕ, ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin N))) (A : Set (EuclideanSpace ℝ (Fin N))) (ρ₀ : ℝ)
      (t : ℝ≥0∞), (∀ x ∈ A, ∃ σ : ℝ, 0 < σ ∧ σ < ρ₀ ∧
        μ (closedBall x σ) ≤ t * ν (closedBall x σ)) →
      μ A ≤ (C : ℝ≥0∞) * t * ν (thickening ρ₀ A) := by
  intro N
  obtain ⟨C, τ, hτ, hC⟩ := HasBesicovitchCovering.no_satelliteConfig (α := EuclideanSpace ℝ (Fin N))
  refine ⟨C, fun μ ν A ρ₀ t h ↦ ?_⟩
  choose σ hσ0 hσρ hσ using h
  obtain ⟨s, hdisj, hcov⟩ := Besicovitch.exist_disjoint_covering_families hτ hC
    { c := ((↑) : A → EuclideanSpace ℝ (Fin N)), r := fun x ↦ σ x x.2, rpos := fun x ↦ hσ0 x x.2,
      r_bound := ρ₀, r_le := fun x ↦ (hσρ x x.2).le }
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
  have hsub : ∀ x : A, B x ⊆ thickening ρ₀ A := fun x ↦
    (closedBall_subset_ball (hσρ x x.2)).trans (ball_subset_thickening x.2 ρ₀)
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
    _ ≤ ∑ _i : Fin C, t * ν (thickening ρ₀ A) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_right (measure_mono (iUnion₂_subset fun x _ ↦ hsub x)) t
    _ = (C : ℝ≥0∞) * t * ν (thickening ρ₀ A) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private theorem ae_liminf_ball_le_of_cover :
    ∀ (N C : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : ℕ → Measure (EuclideanSpace ℝ (Fin N)))
      (W : Set (EuclideanSpace ℝ (Fin N))) (r : ℝ),
      (∀ (A : Set (EuclideanSpace ℝ (Fin N))) (i : ℕ) (t : ℝ≥0∞),
        (∀ x ∈ A, ∃ σ : ℝ, 0 < σ ∧ σ < r ∧ μ (closedBall x σ) ≤ t * ν i (closedBall x σ)) →
        μ A ≤ (C : ℝ≥0∞) * t * ν i (thickening r A)) →
      ⨆ i, ν i (thickening r W) ≠ ∞ →
      ∀ᵐ x ∂μ, x ∈ W → ∃ c : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < r →
        liminf (fun i ↦ ν i (closedBall x ρ)) atTop ≤ (c : ℝ≥0∞) * μ (closedBall x ρ) := by
  intro N C μ ν W r hH hS
  rw [ae_iff]
  set E := {x | ¬(x ∈ W → ∃ c : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < r →
    liminf (fun i ↦ ν i (closedBall x ρ)) atTop ≤ (c : ℝ≥0∞) * μ (closedBall x ρ))}
  set S := ⨆ i, ν i (thickening r W)
  have key : ∀ j : ℕ, μ E ≤ (C : ℝ≥0∞) * ((j : ℝ≥0∞) + 1)⁻¹ * S := by
    intro j
    have ha0 : (j : ℝ≥0∞) + 1 ≠ 0 := by simp
    have hatop : (j : ℝ≥0∞) + 1 ≠ ∞ := by simp
    set a : ℝ≥0∞ := (j : ℝ≥0∞) + 1
    set A : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun i ↦ {x | x ∈ W ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧
      ∀ k, i ≤ k → a * μ (closedBall x ρ) < ν k (closedBall x ρ)}
    have hA : Monotone A := fun i i' hi x ⟨hxW, ρ, hρ, hρr, hk⟩ ↦
      ⟨hxW, ρ, hρ, hρr, fun k hk' ↦ hk k (hi.trans hk')⟩
    have hEA : E ⊆ ⋃ i, A i := by
      intro x hx
      simp only [E, mem_ofPred_eq, not_imp, not_exists, not_forall, not_le] at hx
      obtain ⟨ρ, hρ, hρr, hlt⟩ := hx.2 (j + 1)
      rw [Nat.cast_add_one] at hlt
      obtain ⟨i, hi⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hlt)
      exact mem_iUnion.2 ⟨i, hx.1, ρ, hρ, hρr, hi⟩
    have hAS : ∀ i, μ (A i) ≤ (C : ℝ≥0∞) * a⁻¹ * S := by
      intro i
      have hcov : ∀ x ∈ A i, ∃ σ : ℝ, 0 < σ ∧ σ < r ∧
          μ (closedBall x σ) ≤ a⁻¹ * ν i (closedBall x σ) := by
        rintro x ⟨-, ρ, hρ, hρr, hk⟩
        refine ⟨ρ, hρ, hρr, ?_⟩
        calc μ (closedBall x ρ) = a⁻¹ * (a * μ (closedBall x ρ)) :=
              (ENNReal.inv_mul_cancel_left ha0 hatop).symm
          _ ≤ a⁻¹ * ν i (closedBall x ρ) := by
              gcongr
              exact (hk i le_rfl).le
      refine (hH _ i _ hcov).trans ?_
      gcongr
      exact (measure_mono (thickening_subset_of_subset r fun x hx ↦ hx.1)).trans
        (le_iSup (fun k ↦ ν k (thickening r W)) i)
    calc μ E ≤ μ (⋃ i, A i) := measure_mono hEA
      _ = ⨆ i, μ (A i) := hA.measure_iUnion
      _ ≤ (C : ℝ≥0∞) * a⁻¹ * S := iSup_le hAS
  have hlim : Tendsto (fun j : ℕ ↦ (C : ℝ≥0∞) * ((j : ℝ≥0∞) + 1)⁻¹ * S) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def, Nat.cast_add_one] at h
    have h' := ENNReal.Tendsto.mul_const
      (ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.natCast_ne_top C))) (Or.inr hS)
    rwa [mul_zero, zero_mul] at h'
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim key)

private theorem ae_liminf_ball_le :
    ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : ℕ → Measure (EuclideanSpace ℝ (Fin N))) (W : Set (EuclideanSpace ℝ (Fin N)))
      (r : ℝ), ⨆ i, ν i (thickening r W) ≠ ∞ → ∀ᵐ x ∂μ, x ∈ W → ∃ c : ℕ, ∀ ρ : ℝ, 0 < ρ →
        ρ < r → liminf (fun i ↦ ν i (closedBall x ρ)) atTop ≤ (c : ℝ≥0∞) * μ (closedBall x ρ) := by
  intro N μ ν W r hS
  obtain ⟨C, hC⟩ := measure_le_of_ball_ratio_le N
  exact ae_liminf_ball_le_of_cover N C μ ν W r
    (fun A i t h ↦ hC μ (ν i) A r t h) hS

private theorem exists_thickening_exhaustion :
    ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))), IsOpen U → ∃ (W : ℕ → Set (EuclideanSpace ℝ (Fin N))) (r : ℕ → ℝ),
      (∀ p, 0 < r p) ∧ (∀ p, isRelCompactOpenIn (thickening (r p) (W p)) U) ∧ U ⊆ ⋃ p, W p := by
  intro N U hU
  have hrad : ∀ x ∈ U, ∃ s : ℝ, 0 < s ∧ ball x (3 * s) ⊆ U := fun x hx ↦ by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
    exact ⟨ε / 3, by positivity, by rwa [mul_div_cancel₀ ε three_ne_zero]⟩
  choose! s hs0 hsU using hrad
  have hrel : ∀ x ∈ U, isRelCompactOpenIn (thickening (s x) (ball x (s x))) U := fun x hx ↦ by
    have hsub : closure (thickening (s x) (ball x (s x))) ⊆ closedBall x (2 * s x) := by
      refine (closure_mono ?_).trans closure_ball_subset_closedBall
      simpa only [two_mul] using Metric.thickening_ball x (s x) (s x)
    refine ⟨isOpen_thickening, (isCompact_closedBall x _).of_isClosed_subset isClosed_closure hsub,
      hsub.trans ((closedBall_subset_ball ?_).trans (hsU x hx))⟩
    linarith [hs0 x hx]
  obtain ⟨T, hTU, hTc, hT⟩ :=
    TopologicalSpace.isOpen_biUnion_countable U (fun x ↦ ball x (s x)) fun _ _ ↦ isOpen_ball
  have hcov : U ⊆ ⋃ x ∈ T, ball x (s x) := by
    rw [hT]
    exact fun x hx ↦ mem_biUnion hx (mem_ball_self (hs0 x hx))
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · rw [biUnion_empty] at hcov
    refine ⟨fun _ ↦ ∅, fun _ ↦ 1, fun _ ↦ one_pos, fun _ ↦ ?_, hcov.trans (empty_subset _)⟩
    rw [thickening_empty]
    refine ⟨isOpen_empty, ?_, ?_⟩ <;> rw [closure_empty]
    exacts [isCompact_empty, empty_subset U]
  · obtain ⟨f, rfl⟩ := hTc.exists_eq_range hTne
    rw [biUnion_range] at hcov
    exact ⟨fun p ↦ ball (f p) (s (f p)), fun p ↦ s (f p), fun p ↦ hs0 _ (hTU ⟨p, rfl⟩),
      fun p ↦ hrel _ (hTU ⟨p, rfl⟩), hcov⟩

private theorem exists_ball_mass_le_of_hasDensity :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (θ : ℝ≥0∞), HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x θ →
      θ ≠ ∞ → ∃ C r : ℝ, 0 < r ∧ ∀ ρ : ℝ, 0 < ρ → ρ < r →
        μ (closedBall x ρ) ≤ ENNReal.ofReal (C * ρ ^ n) := by
  intro N n μ x θ hθ hθ_top
  have hlim : Tendsto (dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x)
      (𝓝[>] 0) (𝓝 θ) := hθ
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x ρ < θ + 1 :=
    hlim.eventually (Iio_mem_nhds (ENNReal.lt_add_right hθ_top one_ne_zero))
  obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hω₀ : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 :=
    (realUnitBallVolume_pos (Nat.cast_nonneg n)).ne'
  have hω_top : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ :=
    realUnitBallVolume_ne_top _ _
  refine ⟨(θ.toReal + 1) * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal, r, hr, fun ρ hρ hρr ↦ ?_⟩
  have hρ' : dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x ρ < θ + 1 := hsub ⟨hρ, hρr⟩
  have hD₀ : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n ≠ 0 :=
    mul_ne_zero hω₀ (pow_ne_zero n (ENNReal.ofReal_pos.2 hρ).ne')
  have hD_top : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n ≠ ∞ :=
    ENNReal.mul_ne_top hω_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  calc μ (closedBall x ρ) ≤ (θ + 1) * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n) :=
        (ENNReal.div_le_iff hD₀ hD_top).1 ((densityQuotient_eq n μ x ρ).symm.trans_lt hρ').le
    _ = ENNReal.ofReal ((θ.toReal + 1) * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * ρ ^ n) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (add_nonneg ENNReal.toReal_nonneg zero_le_one)
            ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (add_nonneg ENNReal.toReal_nonneg zero_le_one),
          ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hθ_top,
          ENNReal.ofReal_one, ENNReal.ofReal_toReal hω_top, ENNReal.ofReal_pow hρ.le, mul_assoc]

private theorem ae_liminf_variation_le :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N)))
      (ν : ℕ → Measure (EuclideanSpace ℝ (Fin N))), IsOpen U → μ Uᶜ = 0 →
      (∀ W : Set (EuclideanSpace ℝ (Fin N)), isRelCompactOpenIn W U → ⨆ i, ν i W ≠ ∞) →
      (∀ᵐ x ∂μ, ∃ θ : ℝ≥0∞, HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x θ ∧ θ ≠ ∞) →
      ∀ᵐ x ∂μ, ∃ c r : ℝ, 0 < r ∧ ∀ ρ : ℝ, 0 < ρ → ρ < r →
        liminf (fun i ↦ ν i (closedBall x ρ)) atTop ≤ ENNReal.ofReal (c * ρ ^ n) := by
  intro N n U μ ν hU hUc hν hdens
  obtain ⟨W, r, hr, hWU, hUW⟩ := exists_thickening_exhaustion N U hU
  have hratio : ∀ᵐ x ∂μ, ∀ p, x ∈ W p → ∃ c : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < r p →
      liminf (fun i ↦ ν i (closedBall x ρ)) atTop ≤ (c : ℝ≥0∞) * μ (closedBall x ρ) :=
    ae_all_iff.2 fun p ↦
      ae_liminf_ball_le N μ ν (W p) (r p) (hν _ (hWU p))
  have hmemU : ∀ᵐ x ∂μ, x ∈ U := mem_ae_iff.2 hUc
  filter_upwards [hratio, hmemU, hdens] with x hx hxU hxθ
  obtain ⟨p, hxp⟩ := mem_iUnion.1 (hUW hxU)
  obtain ⟨c, hc⟩ := hx p hxp
  obtain ⟨θ, hθ, hθtop⟩ := hxθ
  obtain ⟨C, r', hr', hC⟩ := exists_ball_mass_le_of_hasDensity N n μ x θ hθ hθtop
  refine ⟨c * C, min (r p) r', lt_min (hr p) hr', fun ρ hρ hρr ↦ ?_⟩
  calc liminf (fun i ↦ ν i (closedBall x ρ)) atTop
      ≤ (c : ℝ≥0∞) * μ (closedBall x ρ) := hc ρ hρ (hρr.trans_le (min_le_left _ _))
    _ ≤ (c : ℝ≥0∞) * ENNReal.ofReal (C * ρ ^ n) := by
        gcongr
        exact hC ρ hρ (hρr.trans_le (min_le_right _ _))
    _ = ENNReal.ofReal (c * C * ρ ^ n) := by
        rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg c), ENNReal.ofReal_natCast]

private theorem tendsto_integral_rescaled :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (Vi : ℕ → Varifold n U) (V : Varifold n U)
      (ξ : EuclideanSpace ℝ (Fin N)) (t : ℝ) (F : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)),
      radonConverges Vi V → 0 < t → (∀ z ∈ tsupport F, ξ + t • z.1 ∈ U) →
      Tendsto (fun i ↦ ∫ z, F z ∂((ENNReal.ofReal (t⁻¹ ^ n) • (Vi i).toMeasure.map (fun z ↦ (t⁻¹ • (z.1 - ξ), z.2))))) atTop
        (𝓝 (∫ z, F z ∂((ENNReal.ofReal (t⁻¹ ^ n) • V.toMeasure.map (fun z ↦ (t⁻¹ • (z.1 - ξ), z.2)))))) := by
  intro N n U Vi V ξ t F hconv ht hF
  let Φ : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ≃ₜ EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) :=
    { toFun := fun z ↦ (t⁻¹ • (z.1 - ξ), z.2)
      invFun := fun z ↦ (ξ + t • z.1, z.2)
      left_inv := by
        intro z
        ext1
        · simp [smul_smul, ht.ne']
        · rfl
      right_inv := by
        intro z
        ext1
        · simp [smul_smul, ht.ne']
        · rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let H : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ) := F.comp Φ.toCocompactMap
  have hHsupp : tsupport H ⊆ U ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
    intro z hz
    have hz' : Φ z ∈ tsupport F := tsupport_comp_subset_preimage F Φ.continuous hz
    refine ⟨?_, trivial⟩
    have := hF _ hz'
    simpa [Φ, smul_smul, ht.ne'] using this
  have hresc : ∀ V' : Varifold n U,
      ∫ z, F z ∂((ENNReal.ofReal (t⁻¹ ^ n) • V'.toMeasure.map (fun z ↦ (t⁻¹ • (z.1 - ξ), z.2)))) = t⁻¹ ^ n * ∫ z, H z ∂V'.toMeasure := by
    intro V'
    have hm : Continuous (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ (t⁻¹ • (z.1 - ξ), z.2)) := by
      fun_prop
    rw [integral_smul_measure,
      integral_map hm.measurable.aemeasurable (map_continuous F).aestronglyMeasurable,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    rfl
  let Ω := U ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))
  let h : C_c(Ω, ℝ) :=
    { toFun := fun w ↦ H w.1
      continuous_toFun := H.continuous.comp continuous_subtype_val
      hasCompactSupport' := by
        have hK : IsCompact ((Subtype.val : Ω → EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))) ⁻¹' tsupport H) :=
          Topology.IsInducing.subtypeVal.isCompact_preimage' H.hasCompactSupport.isCompact (by
            intro z hz
            exact ⟨⟨z, hHsupp hz⟩, rfl⟩)
        exact hK.of_isClosed_subset (isClosed_tsupport _)
          (tsupport_comp_subset_preimage H continuous_subtype_val) }
  have hdom : ∀ V' : Varifold n U, ∫ w, h w ∂V'.domainMeasure = ∫ z, H z ∂V'.toMeasure := by
    intro V'
    rw [← V'.map_domainMeasure, (MeasurableEmbedding.subtype_coe
      (V'.isOpen_domain.measurableSet.prod MeasurableSet.univ)).integral_map]
    rfl
  have := (hconv h).const_mul (t⁻¹ ^ n)
  simp only [hdom] at this
  simpa only [hresc] using this

private theorem integrable_rescaled :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (ξ : EuclideanSpace ℝ (Fin N)) (t : ℝ)
      (F : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)), 0 < t →
      (∀ z ∈ tsupport F, ξ + t • z.1 ∈ U) → Integrable (fun z ↦ F z) ((ENNReal.ofReal (t⁻¹ ^ n) • V.toMeasure.map (fun z ↦ (t⁻¹ • (z.1 - ξ), z.2)))) := by
  intro N n U V ξ t F ht hF
  let Φ : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ≃ₜ EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) :=
    { toFun := fun z ↦ (t⁻¹ • (z.1 - ξ), z.2)
      invFun := fun z ↦ (ξ + t • z.1, z.2)
      left_inv := by
        intro z
        ext1
        · simp [smul_smul, ht.ne']
        · rfl
      right_inv := by
        intro z
        ext1
        · simp [smul_smul, ht.ne']
        · rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let H : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ) := F.comp Φ.toCocompactMap
  have hHsupp : tsupport H ⊆ U ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
    intro z hz
    have hz' : Φ z ∈ tsupport F := tsupport_comp_subset_preimage F Φ.continuous hz
    refine ⟨?_, trivial⟩
    simpa [Φ, smul_smul, ht.ne'] using hF _ hz'
  let K : Set (EuclideanSpace ℝ (Fin N)) := Prod.fst '' tsupport H
  have hKc : IsCompact K := H.hasCompactSupport.isCompact.image continuous_fst
  have hKU : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hHsupp hz).1
  have hfin := V.finite_on_compact K hKc hKU
  have hsuppK : Function.support H ⊆ K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
    intro z hz
    exact ⟨⟨z, subset_tsupport _ hz, rfl⟩, trivial⟩
  obtain ⟨M, hM⟩ := H.hasCompactSupport.exists_bound_of_continuous H.continuous
  have hHint : Integrable (fun z ↦ H z) V.toMeasure := by
    have hOn : IntegrableOn (fun z ↦ H z) (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) V.toMeasure :=
      Measure.integrableOn_of_bounded (M := M) hfin H.continuous.aestronglyMeasurable
        (Eventually.of_forall hM)
    exact (integrableOn_iff_integrable_of_support_subset hsuppK).mp hOn
  have hmap : Integrable (fun z ↦ F z) (V.toMeasure.map Φ) :=
    (integrable_map_measure (map_continuous F).aestronglyMeasurable
      Φ.continuous.measurable.aemeasurable).mpr hHint
  exact hmap.smul_measure ENNReal.ofReal_ne_top

private theorem exists_dense_seq_ball :
    ∀ (N n : ℕ) (R : ℝ), 0 < R → ∃ g : ℕ → C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ),
      (∀ m, tsupport (g m) ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ∧
      ∀ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ),
        tsupport f ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) →
        ∀ η : ℝ, 0 < η → ∃ m, ∀ z, |f z - g m z| ≤ η := by
  intro N n R hR
  set X := EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))
  set S : Set (Set X) :=
    closure '' {B | B ∈ TopologicalSpace.countableBasis X ∧ IsCompact (closure B)}
  set T : Set (Set ℝ) := TopologicalSpace.countableBasis ℝ
  have hT : TopologicalSpace.IsTopologicalBasis T := TopologicalSpace.isBasis_countableBasis ℝ
  have hS₁ : ∀ K ∈ S, IsCompact K := by
    rintro _ ⟨B, hB, rfl⟩
    exact hB.2
  have hS₂ : ∀ f : C(X, ℝ), ∀ x, ∀ V ∈ T, f x ∈ V → ∃ K ∈ S, K ∈ 𝓝 x ∧ MapsTo f K V := by
    intro f x V hV hxV
    have hpre : f ⁻¹' V ∈ 𝓝 x := ((hT.isOpen hV).preimage f.continuous).mem_nhds hxV
    obtain ⟨C, hCx, hCV, hC⟩ := local_compact_nhds hpre
    obtain ⟨B, hB, hxB, hBC⟩ := (TopologicalSpace.isBasis_countableBasis X).mem_nhds_iff.1 hCx
    have hBC' : closure B ⊆ C := closure_minimal hBC hC.isClosed
    refine ⟨closure B, ⟨B, ⟨hB, hC.of_isClosed_subset isClosed_closure hBC'⟩, rfl⟩, ?_, ?_⟩
    · exact mem_of_superset
        ((TopologicalSpace.isOpen_of_mem_countableBasis hB).mem_nhds hxB) subset_closure
    · exact fun y hy => hCV (hBC' hy)
  have hkey : (ContinuousMap.compactOpen : TopologicalSpace C(X, ℝ)) =
      TopologicalSpace.generateFrom (Set.image2 (fun K t ↦
        {f : C(X, ℝ) | MapsTo f K (⋃₀ t)}) S {t : Set (Set ℝ) | t.Finite ∧ t ⊆ T}) := by
    apply le_antisymm
    · apply_rules [TopologicalSpace.generateFrom_anti, image2_subset_iff.mpr]
      intro K hK t ht
      exact mem_image2_of_mem (hS₁ K hK) (isOpen_sUnion fun _ h ↦ hT.isOpen <| ht.2 h)
    · refine le_of_nhds_le_nhds fun f ↦ ?_
      simp only [ContinuousMap.nhds_compactOpen, le_iInf_iff, le_principal_iff]
      intro K (hK : IsCompact K) U (hU : IsOpen U) hfKU
      simp only [TopologicalSpace.nhds_generateFrom]
      obtain ⟨t, htT, htf, hTU, hKT⟩ :
          ∃ t ⊆ T, t.Finite ∧ (∀ V ∈ t, V ⊆ U) ∧ f '' K ⊆ ⋃₀ t := by
        rw [hT.open_eq_sUnion' hU, mapsTo_iff_image_subset, sUnion_eq_biUnion] at hfKU
        obtain ⟨t, ht, hfin, htK⟩ :=
          (hK.image (map_continuous f)).elim_finite_subcover_image (fun V hV ↦ hT.isOpen hV.1)
            hfKU
        refine ⟨t, fun _ h ↦ (ht h).1, hfin, fun _ h ↦ (ht h).2, ?_⟩
        rwa [sUnion_eq_biUnion]
      rw [image_subset_iff] at hKT
      obtain ⟨s, hsS, hsf, hKs, hst⟩ :
          ∃ s ⊆ S, s.Finite ∧ K ⊆ ⋃₀ s ∧ MapsTo f (⋃₀ s) (⋃₀ t) := by
        have : ∀ x ∈ K, ∃ L ∈ S, L ∈ 𝓝 x ∧ MapsTo f L (⋃₀ t) := by
          intro x hx
          rcases hKT hx with ⟨V, hVt, hxV⟩
          rcases hS₂ f x V (htT hVt) hxV with ⟨L, hLS, hLx, hLV⟩
          exact ⟨L, hLS, hLx, hLV.mono_right <| subset_sUnion_of_mem hVt⟩
        choose! L hLS hLmem hLt using this
        rcases hK.elim_nhds_subcover L hLmem with ⟨s, hsK, hs⟩
        refine ⟨L '' s, image_subset_iff.2 fun x hx ↦ hLS x <| hsK x hx, s.finite_toSet.image _,
          by rwa [sUnion_image], ?_⟩
        rw [mapsTo_sUnion, forall_mem_image]
        exact fun x hx ↦ hLt x <| hsK x hx
      have hsub : (⋂ L ∈ s, {g : C(X, ℝ) | MapsTo g L (⋃₀ t)}) ⊆ {g | MapsTo g K U} := by
        simp only [← ofPred_forall, ← mapsTo_iUnion, ← sUnion_eq_biUnion]
        exact fun g hg ↦ hg.mono hKs (sUnion_subset hTU)
      refine mem_of_superset ((biInter_mem hsf).2 fun L hL ↦ ?_) hsub
      refine mem_iInf_of_mem _ <| mem_iInf_of_mem ?_ <| mem_principal_self _
      exact ⟨hst.mono_left (subset_sUnion_of_mem hL), mem_image2_of_mem (hsS hL) ⟨htf, htT⟩⟩
  have hcount : (Set.image2 (fun K t ↦ {f : C(X, ℝ) | MapsTo f K (⋃₀ t)}) S
      {t : Set (Set ℝ) | t.Finite ∧ t ⊆ T}).Countable :=
    (((TopologicalSpace.countable_countableBasis X).mono fun _ hB => hB.1).image _).image2
      (countable_ofPred_finite_subset (TopologicalSpace.countable_countableBasis ℝ)) _
  have : SecondCountableTopology C(X, ℝ) := ⟨⟨_, hcount, hkey⟩⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → C(X, ℝ), DenseRange d :=
    ⟨TopologicalSpace.denseSeq C(X, ℝ), TopologicalSpace.denseRange_denseSeq C(X, ℝ)⟩
  have happrox : ∀ (h : C(X, ℝ)) (L : Set X), IsCompact L → ∀ η : ℝ, 0 < η →
      ∃ i, ∀ x ∈ L, |h x - d i x| < η := by
    intro h L hL η hη
    have hW : {p : C(X, ℝ) × C(X, ℝ) | ∀ x ∈ L,
        (p.1 x, p.2 x) ∈ {q : ℝ × ℝ | dist q.1 q.2 < η}} ∈ uniformity C(X, ℝ) :=
      ContinuousMap.hasBasis_compactConvergenceUniformity.mem_of_mem
        (i := (L, {q : ℝ × ℝ | dist q.1 q.2 < η})) ⟨hL, Metric.dist_mem_uniformity hη⟩
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hd.inter_nhds_nonempty (UniformSpace.ball_mem_nhds h hW)
    exact ⟨i, fun x hx => by simpa [Real.dist_eq] using hi x hx⟩
  set r : ℕ → ℝ := fun m ↦ R * ((m + 1 : ℝ) / (m + 2)) with hr
  have hrpos : ∀ m, 0 < r m := fun m ↦ by positivity
  have hrlt : ∀ m, r m < R := by
    intro m
    have : ((m : ℝ) + 1) / (m + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    calc r m = R * (((m : ℝ) + 1) / (m + 2)) := rfl
      _ < R * 1 := mul_lt_mul_of_pos_left this hR
      _ = R := mul_one R
  have hrmono : ∀ m, r m < r (m + 1) := by
    intro m
    have h1 : ((m : ℝ) + 1) / (m + 2) < ((m + 1 : ℕ) + 1 : ℝ) / ((m + 1 : ℕ) + 2) := by
      push_cast
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact mul_lt_mul_of_pos_left h1 hR
  have hrlim : ∀ y : EuclideanSpace ℝ (Fin N), ‖y‖ < R → ∃ m, ‖y‖ < r m := by
    intro y hy
    have ht : Tendsto r atTop (𝓝 R) := by
      have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m + 2)) atTop (𝓝 1) := by
        have := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (1 : ℝ)
        have h2 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1)) atTop (𝓝 1) :=
          this.comp (tendsto_add_atTop_nat 1)
        refine h2.congr (fun m ↦ ?_)
        push_cast; ring_nf
      simpa using h1.const_mul R
    exact (ht.eventually (lt_mem_nhds hy)).exists
  set E : ℕ → Set X := fun m ↦ closedBall (0 : EuclideanSpace ℝ (Fin N)) (r m) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))
  have hEc : ∀ m, IsCompact (E m) := fun m ↦ (isCompact_closedBall _ _).prod isCompact_univ
  choose χ hχ1 hχ0 hχc hχI using fun m => exists_continuous_one_zero_of_isCompact (X := X)
    (hEc m)
    ((isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin N))) (ε := r (m + 1))).prod isOpen_univ).isClosed_compl
    (by
      rw [disjoint_compl_right_iff_subset]
      exact prod_mono (closedBall_subset_ball (hrmono m)) subset_rfl)
  have hχsupp : ∀ m,
      tsupport (χ m) ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
    intro m
    have hcl : IsClosed (closedBall (0 : EuclideanSpace ℝ (Fin N)) (r (m + 1)) ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) := isClosed_closedBall.prod isClosed_univ
    refine (closure_minimal ?_ hcl).trans ?_
    · intro x hx
      by_contra hxE
      apply hx
      apply hχ0 m
      intro hxb
      exact hxE (prod_mono ball_subset_closedBall subset_rfl hxb)
    · exact prod_mono (closedBall_subset_ball (hrlt (m + 1))) subset_rfl
  let g : ℕ → C_c(X, ℝ) := fun k =>
    ⟨χ (Nat.unpair k).1 * d (Nat.unpair k).2, (hχc (Nat.unpair k).1).mul_right⟩
  have hgx : ∀ k x, g k x = χ (Nat.unpair k).1 x * d (Nat.unpair k).2 x := fun _ _ => rfl
  have hgsupp : ∀ k, tsupport (g k) ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) :=
    fun k => (tsupport_mul_subset_left (f := χ (Nat.unpair k).1) (g := d (Nat.unpair k).2)).trans
      (hχsupp _)
  clear_value g
  refine ⟨g, hgsupp, fun f hf η hη => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, tsupport f ⊆ E m := by
    have hcov : tsupport f ⊆
        ⋃ m, ball (0 : EuclideanSpace ℝ (Fin N)) (r m) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
      intro z hz
      have hz1 := (hf hz).1
      rw [mem_ball, dist_zero_right] at hz1
      obtain ⟨m, hm⟩ := hrlim z.1 hz1
      exact mem_iUnion.mpr ⟨m, ⟨by rw [mem_ball, dist_zero_right]; exact hm, trivial⟩⟩
    have hmono :
        Monotone (fun m ↦ ball (0 : EuclideanSpace ℝ (Fin N)) (r m) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) := by
      intro a b hab
      apply prod_mono _ subset_rfl
      apply ball_subset_ball
      exact (strictMono_nat_of_lt_succ hrmono).monotone hab
    obtain ⟨m, hm⟩ := f.hasCompactSupport.isCompact.elim_directed_cover _
      (fun m ↦ isOpen_ball.prod isOpen_univ) hcov hmono.directed_le
    exact ⟨m, hm.trans (prod_mono ball_subset_closedBall subset_rfl)⟩
  obtain ⟨i, hi⟩ := happrox f (E (m + 1)) (hEc _) η hη
  refine ⟨Nat.pair m i, fun x => ?_⟩
  have hfx : f x = χ m x * f x := by
    by_cases hx : x ∈ E m
    · rw [hχ1 m hx, Pi.one_apply, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hm h)), mul_zero]
  rw [hgx, Nat.unpair_pair, hfx, ← mul_sub, abs_mul, abs_of_nonneg (hχI m x).1]
  by_cases hx : x ∈ E (m + 1)
  · calc χ m x * |f x - d i x| ≤ 1 * η :=
          mul_le_mul (hχI m x).2 (hi x hx).le (abs_nonneg _) zero_le_one
      _ = η := one_mul η
  · have hx' : x ∈ (ball (0 : EuclideanSpace ℝ (Fin N)) (r (m + 1)) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))ᶜ := by
      intro hb
      exact hx (prod_mono ball_subset_closedBall subset_rfl hb)
    rw [hχ0 m hx', Pi.zero_apply, zero_mul]
    exact hη.le

private theorem exists_blowup_variation_le :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (ξ : EuclideanSpace ℝ (Fin N)) (t R : ℝ),
      ∀ hV : V.hasLocallyBoundedFirstVariation, 0 < t → 0 < R →
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R, ξ + t • y ∈ U) →
      ∃ W : Varifold n (ball (0 : EuclideanSpace ℝ (Fin N)) R),
        W.toMeasure = ((ENNReal.ofReal (t⁻¹ ^ n) • V.toMeasure.map (fun z ↦ (t⁻¹ • (z.1 - ξ), z.2)))).restrict
          (ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ∧
        ∃ hW : W.hasLocallyBoundedFirstVariation,
        W.totalVariationMeasure hW (ball (0 : EuclideanSpace ℝ (Fin N)) R) ≤
          ENNReal.ofReal (t⁻¹ ^ n * t) * V.totalVariationMeasure hV (closedBall ξ (t * R)) := by
  intro N n U V ξ t R hV ht hR hσU
  set O : Set (EuclideanSpace ℝ (Fin N)) := ball (0 : EuclideanSpace ℝ (Fin N)) R with hOdef
  have hOm : MeasurableSet O := measurableSet_ball
  let σ : EuclideanSpace ℝ (Fin N) ≃ₜ EuclideanSpace ℝ (Fin N) :=
    { toFun := fun y ↦ ξ + t • y
      invFun := fun z ↦ t⁻¹ • (z - ξ)
      left_inv := by intro y; simp [smul_smul, ht.ne']
      right_inv := by intro z; simp [smul_smul, ht.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hσ : ∀ y, σ y = ξ + t • y := fun _ ↦ rfl
  have hσO : σ '' O ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hσU y hy
  have hσball : σ '' O ⊆ closedBall ξ (t * R) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hσ, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    rw [hOdef, mem_ball, dist_zero_right] at hy
    exact mul_le_mul_of_nonneg_left hy.le ht.le
  have hΦc : Continuous (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ (t⁻¹ • (z.1 - ξ), z.2)) := by
    fun_prop
  let W : Varifold n O :=
    { isOpen_domain := isOpen_ball
      toMeasure := ((ENNReal.ofReal (t⁻¹ ^ n) • V.toMeasure.map (fun z ↦ (t⁻¹ • (z.1 - ξ), z.2)))).restrict (O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))
      supported := by
        rw [Measure.restrict_apply (hOm.compl.prod MeasurableSet.univ)]
        have : (Oᶜ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ∩ (O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) =
            ∅ := by
          ext z; simp
        rw [this, measure_empty]
      finite_on_compact := by
        intro K hK hKO
        apply ne_top_of_le_ne_top _ (Measure.restrict_apply_le _ _)
        rw [Measure.smul_apply,
          Measure.map_apply hΦc.measurable (hK.measurableSet.prod MeasurableSet.univ), smul_eq_mul]
        apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        have he : (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ (t⁻¹ • (z.1 - ξ), z.2)) ⁻¹'
            (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) =
              (σ '' K) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
          ext z
          simp only [mem_preimage, mem_prod, mem_univ, and_true]
          rw [σ.image_eq_preimage_symm]
          rfl
        rw [he]
        exact V.finite_on_compact _ (hK.image σ.continuous) ((image_mono hKO).trans hσO) }
  have hWmeas :
      W.toMeasure = ((ENNReal.ofReal (t⁻¹ ^ n) • V.toMeasure.map (fun z ↦ (t⁻¹ • (z.1 - ξ), z.2)))).restrict (O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) := rfl
  refine ⟨W, rfl, ?_⟩
  have hη : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin N) ↦ t⁻¹ • (z - ξ)) := by fun_prop
  have hfd : ∀ z : EuclideanSpace ℝ (Fin N), fderiv ℝ (fun z : EuclideanSpace ℝ (Fin N) ↦ t⁻¹ • (z - ξ)) z =
      t⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) :=
    fun z ↦ (((hasFDerivAt_id z).sub_const ξ).const_smul t⁻¹).fderiv
  have hpull : ∀ X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) O, ∃ Y : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U,
      (∀ z, Y z = X (t⁻¹ • (z - ξ))) ∧ tsupport Y.toFun ⊆ σ '' tsupport X.toFun ∧
      W.firstVariation X = t⁻¹ ^ n * t * V.firstVariation Y := by
    intro X
    let Yf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun z ↦ X (t⁻¹ • (z - ξ))
    have hYsupp : tsupport Yf ⊆ σ '' tsupport X.toFun := by
      rw [σ.image_eq_preimage_symm]
      exact tsupport_comp_subset_preimage X.toFun σ.symm.continuous
    let Y : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U :=
      { toFun := Yf
        contDiff := X.contDiff.comp hη
        compactSupport :=
          (X.compactSupport.isCompact.image σ.continuous).of_isClosed_subset (isClosed_tsupport _)
            hYsupp
        support_subset := hYsupp.trans ((image_mono X.support_subset).trans hσO) }
    refine ⟨Y, fun z ↦ rfl, hYsupp, ?_⟩
    have hdiv : ∀ z (S : Grassmannian n (EuclideanSpace ℝ (Fin N))), tangentialDivergence Y z S =
        t⁻¹ * tangentialDivergence X (t⁻¹ • (z - ξ)) S := by
      intro z S
      have hX' : DifferentiableAt ℝ X.toFun (t⁻¹ • (z - ξ)) :=
        (X.contDiff.differentiable one_ne_zero) _
      have hcomp : fderiv ℝ Yf z = t⁻¹ • fderiv ℝ X.toFun (t⁻¹ • (z - ξ)) := by
        have h1 : fderiv ℝ (X.toFun ∘ fun z ↦ t⁻¹ • (z - ξ)) z =
            (fderiv ℝ X.toFun (t⁻¹ • (z - ξ))).comp (fderiv ℝ (fun z ↦ t⁻¹ • (z - ξ)) z) :=
          fderiv_comp z hX' ((hη.differentiable one_ne_zero) z)
        rw [show Yf = X.toFun ∘ fun z ↦ t⁻¹ • (z - ξ) from rfl, h1, hfd]
        ext v
        simp
      rw [tangentialDivergence, tangentialDivergence, hcomp, ContinuousLinearMap.toLinearMap_smul,
        LinearMap.smul_comp, map_smul, smul_eq_mul]
    have hdivX_cont := continuous_tangentialDivergence (n := n) X.contDiff
    have hvanish : ∀ z ∉ O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))),
        tangentialDivergence X.toFun z.1 z.2 = 0 := by
      intro z hz
      by_contra hne
      exact hz (prod_mono X.support_subset subset_rfl
        (Varifold.support_tangentialDivergence_subset X.toFun hne))
    calc W.firstVariation X = ∫ z, tangentialDivergence X.toFun z.1 z.2 ∂W.toMeasure := rfl
      _ = ∫ z, tangentialDivergence X.toFun z.1 z.2 ∂((ENNReal.ofReal (t⁻¹ ^ n) • V.toMeasure.map (fun z ↦ (t⁻¹ • (z.1 - ξ), z.2)))) := by
          rw [hWmeas]; exact setIntegral_eq_integral_of_forall_compl_eq_zero hvanish
      _ = t⁻¹ ^ n *
            ∫ z, tangentialDivergence X.toFun (t⁻¹ • (z.1 - ξ)) z.2 ∂V.toMeasure := by
          rw [integral_smul_measure,
            integral_map hΦc.measurable.aemeasurable hdivX_cont.aestronglyMeasurable,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      _ = t⁻¹ ^ n * ∫ z, t * tangentialDivergence Y z.1 z.2 ∂V.toMeasure := by
          congr 1
          apply integral_congr_ae
          filter_upwards with z
          rw [hdiv]
          field_simp
      _ = t⁻¹ ^ n * t * V.firstVariation Y := by
          rw [integral_const_mul, mul_assoc]
          rfl
  have hc0 : (0 : ℝ) ≤ t⁻¹ ^ n * t := by positivity
  have hcmp : ∀ O' : Set (EuclideanSpace ℝ (Fin N)), W.firstVariationNormOn O' ≤
      ENNReal.ofReal (t⁻¹ ^ n * t) * V.firstVariationNormOn (σ '' O') := by
    intro O'
    classical
    generalize hB : V.firstVariationNormOn (σ '' O') = B
    unfold Varifold.firstVariationNormOn
    refine iSup_le fun X ↦ ?_
    split_ifs with hX
    · obtain ⟨Y, hYz, hYsupp, hδ⟩ := hpull X
      have hY : Y.unitSupportedIn (σ '' O') := by
        refine ⟨hYsupp.trans (image_mono hX.1), fun z ↦ ?_⟩
        rw [hYz]
        exact hX.2 _
      have hle := Varifold.le_firstVariationNormOn V (σ '' O') Y hY
      rw [hB] at hle
      rw [hδ, abs_mul, abs_of_nonneg hc0, ENNReal.ofReal_mul hc0]
      exact mul_le_mul_of_nonneg_left hle zero_le
    · exact zero_le
  have hW : W.hasLocallyBoundedFirstVariation := by
    intro O' hO' hO'c
    have hσO' : IsOpen (σ '' O') := σ.isOpenMap _ hO'
    have hcl : closure (σ '' O') = σ '' closure O' := (σ.image_closure O').symm
    have hfin := hV (σ '' O') hσO'
      ⟨by rw [hcl]; exact hO'c.1.image σ.continuous,
       by rw [hcl]; exact (image_mono hO'c.2).trans hσO⟩
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (hcmp O')
  refine ⟨hW, ?_⟩
  have hpolar : ∀ A, V.firstVariationNormOn A ≤ V.totalVariationMeasure hV A := by
    intro A
    exact V.firstVariationNormOn_le_of_polarRepresentation
      (V.isFirstVariationPolarRepresentation_polarField hV) A
  set r : ℕ → ℝ := fun j ↦ R * (((j : ℝ) + 1) / ((j : ℝ) + 2)) with hr
  have hrpos : ∀ j, 0 < r j := fun j ↦ by positivity
  have hrlt : ∀ j, r j < R := by
    intro j
    have : ((j : ℝ) + 1) / ((j : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    calc r j = R * (((j : ℝ) + 1) / ((j : ℝ) + 2)) := rfl
      _ < R * 1 := mul_lt_mul_of_pos_left this hR
      _ = R := mul_one R
  have hrmono : Monotone r := by
    apply monotone_nat_of_le_succ
    intro j
    apply mul_le_mul_of_nonneg_left _ hR.le
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hrlim : Tendsto r atTop (𝓝 R) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / ((m : ℝ) + 2)) atTop (𝓝 1) := by
      have := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (1 : ℝ)
      have h2 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1)) atTop (𝓝 1) :=
        this.comp (tendsto_add_atTop_nat 1)
      refine h2.congr (fun m ↦ ?_)
      push_cast
      ring_nf
    simpa using h1.const_mul R
  have hunion : O = ⋃ j, ball (0 : EuclideanSpace ℝ (Fin N)) (r j) := by
    ext y
    simp only [hOdef, mem_iUnion, mem_ball, dist_zero_right]
    constructor
    · intro hy
      exact (hrlim.eventually (lt_mem_nhds hy)).exists
    · rintro ⟨j, hj⟩
      exact hj.trans (hrlt j)
  have hmono : Monotone (fun j ↦ ball (0 : EuclideanSpace ℝ (Fin N)) (r j)) :=
    fun a b hab ↦ ball_subset_ball (hrmono hab)
  have hOj : ∀ j, W.totalVariationMeasure hW (ball (0 : EuclideanSpace ℝ (Fin N)) (r j)) ≤
      ENNReal.ofReal (t⁻¹ ^ n * t) * V.totalVariationMeasure hV (closedBall ξ (t * R)) := by
    intro j
    have hclj : closure (ball (0 : EuclideanSpace ℝ (Fin N)) (r j)) = closedBall 0 (r j) :=
      closure_ball _ (hrpos j).ne'
    rw [Varifold.totalVariationMeasure_eq_norm W hW _ isOpen_ball
      ⟨by rw [hclj]; exact isCompact_closedBall _ _,
       by rw [hclj]; exact closedBall_subset_ball (hrlt j)⟩]
    refine (hcmp _).trans (mul_le_mul_of_nonneg_left ((hpolar _).trans (measure_mono ?_)) zero_le)
    exact (image_mono (ball_subset_ball (hrlt j).le)).trans hσball
  calc W.totalVariationMeasure hW O = W.totalVariationMeasure hW (⋃ j, ball (0 : EuclideanSpace ℝ (Fin N)) (r j)) :=
        congrArg _ hunion
    _ = ⨆ j, W.totalVariationMeasure hW (ball (0 : EuclideanSpace ℝ (Fin N)) (r j)) := hmono.measure_iUnion
    _ ≤ _ := iSup_le hOj

private theorem tendsto_of_dense_family :
    ∀ (N n : ℕ) (O : Set (EuclideanSpace ℝ (Fin N))) (g : ℕ → C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ))
      (μ ν : ℕ → Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)))) (C : ℝ≥0∞), MeasurableSet O →
      C ≠ ∞ → (∀ m, tsupport (g m) ⊆ O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) →
      (∀ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ),
        tsupport f ⊆ O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) →
        ∀ η : ℝ, 0 < η → ∃ m, ∀ z, |f z - g m z| ≤ η) →
      (∀ᶠ k in atTop, μ k (O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≤ C) →
      (∀ᶠ k in atTop, ν k (O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≤ C) →
      (∀ m, Tendsto (fun k ↦ ∫ z, g m z ∂(μ k) - ∫ z, g m z ∂(ν k)) atTop (𝓝 0)) →
      ∀ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ),
        tsupport f ⊆ O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) →
        Tendsto (fun k ↦ ∫ z, f z ∂(μ k) - ∫ z, f z ∂(ν k)) atTop (𝓝 0) := by
  intro N n O g μ ν C _hO hC hgsupp hdense hμ hν hconv f hf
  set A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))) := O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))
  set C₀ : ℝ := C.toReal
  have hC₀nn : 0 ≤ C₀ := ENNReal.toReal_nonneg
  have hintegr : ∀ (μ' : Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))))
      (h : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)),
      μ' A ≤ C → tsupport h ⊆ A → Integrable (fun z ↦ h z) μ' := by
    intro μ' h hμ' hh
    obtain ⟨M, hM⟩ := h.hasCompactSupport.exists_bound_of_continuous h.continuous
    have hOn : IntegrableOn (fun z ↦ h z) A μ' :=
      Measure.integrableOn_of_bounded (M := M) (ne_top_of_le_ne_top hC hμ')
        h.continuous.aestronglyMeasurable (Eventually.of_forall hM)
    exact (integrableOn_iff_integrable_of_support_subset ((subset_tsupport _).trans hh)).mp hOn
  have hest : ∀ (μ' : Measure (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))))
      (h : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) → ℝ) (η : ℝ),
      0 ≤ η → μ' A ≤ C → (∀ z, z ∉ A → h z = 0) → (∀ z, |h z| ≤ η) →
      |∫ z, h z ∂μ'| ≤ η * C₀ := by
    intro μ' h η hηnn hμ' h0 hη
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    have hlt : μ' A < ∞ := lt_of_le_of_lt hμ' (lt_top_iff_ne_top.mpr hC)
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := μ') (s := A) (f := h) (C := η) hlt
      (fun z _ ↦ by simpa [Real.norm_eq_abs] using hη z)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hηnn)
    exact ENNReal.toReal_mono hC hμ'
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / (4 * (C₀ + 1)) with hηdef
  have hηpos : 0 < η := by positivity
  obtain ⟨m, hm⟩ := hdense f hf η hηpos
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (hconv m) (ε / 2) (by positivity)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hμ
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp hν
  refine ⟨max K₁ (max K₂ K₃), fun k hk ↦ ?_⟩
  have hk1 : K₁ ≤ k := le_of_max_le_left hk
  have hk2 : K₂ ≤ k := le_trans (le_max_left _ _) (le_of_max_le_right hk)
  have hk3 : K₃ ≤ k := le_trans (le_max_right _ _) (le_of_max_le_right hk)
  have hμk := hK₂ k hk2
  have hνk := hK₃ k hk3
  have hgk := hK₁ k hk1
  rw [Real.dist_eq, sub_zero] at hgk ⊢
  have hfμ := hintegr (μ k) f hμk hf
  have hgμ := hintegr (μ k) (g m) hμk (hgsupp m)
  have hfν := hintegr (ν k) f hνk hf
  have hgν := hintegr (ν k) (g m) hνk (hgsupp m)
  have h0 : ∀ z, z ∉ A → f z - g m z = 0 := by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hf h)),
      image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hgsupp m h)), sub_zero]
  have e1 := hest (μ k) (fun z ↦ f z - g m z) η hηpos.le hμk h0 hm
  have e2 := hest (ν k) (fun z ↦ f z - g m z) η hηpos.le hνk h0 hm
  rw [integral_sub hfμ hgμ] at e1
  rw [integral_sub hfν hgν] at e2
  have hsmall : 2 * (η * C₀) < ε / 2 := by
    have h4 : 0 < C₀ + 1 := by linarith
    have hrw : η * C₀ = ε / 4 * (C₀ / (C₀ + 1)) := by
      rw [hηdef]; field_simp
    have hfrac : C₀ / (C₀ + 1) < 1 := by rw [div_lt_one h4]; linarith
    have hfrac0 : 0 ≤ C₀ / (C₀ + 1) := div_nonneg hC₀nn h4.le
    rw [hrw]; nlinarith
  have a1 := abs_le.mp e1
  have a2 := abs_le.mp e2
  have a3 := abs_lt.mp hgk
  rw [abs_lt]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

private theorem restrict_similarity_image :
    ∀ (N n : ℕ) (ξ : EuclideanSpace ℝ (Fin N)) (t : ℝ) (A : Set (EuclideanSpace ℝ (Fin N))), 0 < t → (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict ((fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) '' A) = ENNReal.ofReal (t ^ n) • ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict A).map (fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) := by
  intro N n ξ t A ht
  have hσ : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) :=
    (show Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) by fun_prop).measurable
  have hscale : ∀ S : Set (EuclideanSpace ℝ (Fin N)),
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ((fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) '' S) =
        ENNReal.ofReal (t ^ n) * μHE[n] S := by
    intro S
    rw [← Set.image_image (fun z : EuclideanSpace ℝ (Fin N) ↦ ξ + z) (fun y : EuclideanSpace ℝ (Fin N) ↦ t • y) S,
      Set.image_smul, (isometry_add_left ξ).euclideanHausdorffMeasure_image,
      Measure.euclideanHausdorffMeasure_smul₀ n ht.ne' S, ENNReal.smul_def, smul_eq_mul,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, coe_nnnorm, Real.norm_of_nonneg ht.le]
  ext B hB
  rw [Measure.restrict_apply hB, Measure.smul_apply, Measure.map_apply hσ hB,
    Measure.restrict_apply (hσ hB), smul_eq_mul, ← hscale, Set.image_preimage_inter]

private theorem countablyRectifiable_similarity_preimage :
    ∀ (N n : ℕ) (ξ : EuclideanSpace ℝ (Fin N)) (t : ℝ) (M : Set (EuclideanSpace ℝ (Fin N))), 0 < t → CountablyRectifiable n M → CountablyRectifiable n ((fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) ⁻¹' M) := by
  intro N n ξ t M ht hM
  have ht0 : t ≠ 0 := ht.ne'
  obtain ⟨M₀, hM₀, F, hF, hcover⟩ := hM
  choose K hK using hF
  have hη : LipschitzWith ‖t⁻¹‖₊ (fun x : EuclideanSpace ℝ (Fin N) ↦ t⁻¹ • (x - ξ)) := by
    refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, coe_nnnorm]
  have hset : (fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) ⁻¹' M₀ =
      t⁻¹ • ((fun x : EuclideanSpace ℝ (Fin N) ↦ -ξ + x) '' M₀) := by
    ext y
    constructor
    · intro hy
      refine ⟨-ξ + (ξ + t • y), mem_image_of_mem _ hy, ?_⟩
      change t⁻¹ • (-ξ + (ξ + t • y)) = y
      rw [neg_add_cancel_left, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      change ξ + t • t⁻¹ • (-ξ + x) ∈ M₀
      rwa [smul_smul, mul_inv_cancel₀ ht0, one_smul, add_neg_cancel_left]
  have hnull : μHE[n] ((fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) ⁻¹' M₀) = 0 := by
    rw [hset, Measure.euclideanHausdorffMeasure_smul₀ n (inv_ne_zero ht0),
      (isometry_add_left (-ξ)).euclideanHausdorffMeasure_image, hM₀, smul_zero]
  refine ⟨_, hnull, fun j v ↦ t⁻¹ • (F j v - ξ), fun j ↦ ⟨‖t⁻¹‖₊ * K j, hη.comp (hK j)⟩, ?_⟩
  intro y hy
  rcases hcover hy with h0 | hrange
  · exact Or.inl h0
  · obtain ⟨j, v, hv⟩ := mem_iUnion.1 hrange
    refine Or.inr (mem_iUnion.2 ⟨j, v, ?_⟩)
    change t⁻¹ • (F j v - ξ) = y
    rw [hv, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0, one_smul]

private theorem hasWeightedApproximateTangentSpaceAt_similarity_iff :
    ∀ (N n : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ) (ξ y : EuclideanSpace ℝ (Fin N)) (t : ℝ)
      (P : Submodule ℝ (EuclideanSpace ℝ (Fin N))), 0 < t →
      (HasWeightedApproximateTangentSpaceAt n ((fun w : EuclideanSpace ℝ (Fin N) ↦ ξ + t • w) ⁻¹' M)
          (fun w : EuclideanSpace ℝ (Fin N) ↦ θ (ξ + t • w)) y P ↔
        HasWeightedApproximateTangentSpaceAt n M θ (ξ + t • y) P) := by
  intro N n M θ ξ y t P ht
  have ht0 : t ≠ 0 := ht.ne'
  have hset : ∀ r : ℝ, blowUp y r '' ((fun w : EuclideanSpace ℝ (Fin N) ↦ ξ + t • w) ⁻¹' M) =
      blowUp (ξ + t • y) (t * r) '' M := by
    intro r
    ext v
    simp only [mem_image, mem_preimage, blowUp]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨ξ + t • w, hw, ?_⟩
      rw [add_sub_add_left_eq_sub, ← smul_sub, smul_smul, mul_inv, mul_comm t⁻¹ r⁻¹, mul_assoc,
        inv_mul_cancel₀ ht0, mul_one]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨t⁻¹ • (z - ξ), ?_, ?_⟩
      · rwa [smul_smul, mul_inv_cancel₀ ht0, one_smul, add_sub_cancel]
      · have hw : t⁻¹ • (z - ξ) - y = t⁻¹ • (z - (ξ + t • y)) := by
          rw [sub_add_eq_sub_sub, smul_sub t⁻¹ (z - ξ) (t • y), smul_smul, inv_mul_cancel₀ ht0,
            one_smul]
        rw [hw, smul_smul, mul_inv, mul_comm t⁻¹ r⁻¹]
  have hmap : map (fun r : ℝ ↦ t * r) (𝓝[>] (0 : ℝ)) = 𝓝[>] 0 := by
    have hsurj : Function.Surjective (fun r : ℝ ↦ t * r) := fun s ↦
      ⟨t⁻¹ * s, by simp only [← mul_assoc, mul_inv_cancel₀ ht0, one_mul]⟩
    conv_lhs => rw [← comap_mulLeft_nhdsGT_zero ht]
    exact map_comap_of_surjective hsurj _
  have key : ∀ (G : ℝ → ℝ) (L : Filter ℝ),
      Tendsto (G ∘ fun r : ℝ ↦ t * r) (𝓝[>] 0) L ↔ Tendsto G (𝓝[>] 0) L := by
    intro G L
    rw [← tendsto_map'_iff, hmap]
  unfold HasWeightedApproximateTangentSpaceAt
  refine and_congr Iff.rfl (forall_congr' fun f ↦ ?_)
  refine Iff.trans ?_ (key (fun s : ℝ ↦ ∫ v in blowUp (ξ + t • y) s '' M,
    f v * θ (ξ + t • y + s • v) ∂μHE[n]) _)
  refine Filter.tendsto_congr fun r ↦ ?_
  simp only [Function.comp_apply]
  rw [hset r]
  simp only [smul_add, smul_smul, add_assoc]

private theorem sigmaFinite_restrict_of_integrableOn :
    ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (U M : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ), IsOpen U → M ⊆ U → (∀ x ∈ M, 0 < θ x) → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → IntegrableOn θ (M ∩ K) μ) → SigmaFinite (μ.restrict M) := by
  intro N μ U M θ hU hMU hpos hint
  obtain ⟨K, hKc, hKU⟩ : IsSigmaCompact U :=
    haveI := hU.locallyCompactSpace
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hKsub : ∀ i, K i ⊆ U := fun i ↦ hKU ▸ subset_iUnion K i
  have hKm : ∀ i, MeasurableSet (K i) := fun i ↦ (hKc i).isClosed.measurableSet
  have hI : ∀ i, Integrable θ (μ.restrict (M ∩ K i)) := fun i ↦ hint (K i) (hKc i) (hKsub i)
  choose g hgm hgeq using fun i ↦ (hI i).aemeasurable
  have hlint : ∀ i, ∫⁻ y, ENNReal.ofReal (g i y) ∂(μ.restrict (M ∩ K i)) < ∞ := fun i ↦
    (lintegral_congr_ae ((hgeq i).mono fun y hy ↦ congrArg ENNReal.ofReal hy.symm)).trans_lt
      (hI i).lintegral_lt_top
  let Z : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun i ↦ K i ∩ {y | g i y ≤ 0}
  let S : ℕ × ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun p ↦ K p.1 ∩ {y | 1 / ((p.2 : ℝ) + 1) ≤ g p.1 y}
  refine Measure.sigmaFinite_of_countable (S := insert Uᶜ (range Z ∪ range S))
    (((countable_range Z).union (countable_range S)).insert _) ?_ ?_
  · rintro s (rfl | ⟨i, rfl⟩ | ⟨⟨i, k⟩, rfl⟩)
    · rw [Measure.restrict_apply hU.isClosed_compl.measurableSet]
      exact (measure_mono_null (fun y hy ↦ hy.1 (hMU hy.2)) measure_empty).trans_lt
        ENNReal.zero_lt_top
    · rw [Measure.restrict_apply ((hKm i).inter (measurableSet_le (hgm i) measurable_const))]
      have hnull : μ ({y | θ y ≠ g i y} ∩ (M ∩ K i)) = 0 :=
        nonpos_iff_eq_zero.mp ((Measure.le_restrict_apply _ _).trans_eq (hgeq i))
      refine (measure_mono_null ?_ hnull).trans_lt ENNReal.zero_lt_top
      rintro y ⟨⟨hyK, hyg⟩, hyM⟩
      refine ⟨?_, hyM, hyK⟩
      have hθ : 0 < θ y := hpos y hyM
      have hg : g i y ≤ 0 := hyg
      exact (hg.trans_lt hθ).ne'
    · have hc : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hL : MeasurableSet {y | 1 / ((k : ℝ) + 1) ≤ g i y} :=
        measurableSet_le measurable_const (hgm i)
      rw [Measure.restrict_apply ((hKm i).inter hL)]
      have hEq : K i ∩ {y | 1 / ((k : ℝ) + 1) ≤ g i y} ∩ M
          = {y | ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ ENNReal.ofReal (g i y)} ∩ (M ∩ K i) := by
        ext y
        simp only [mem_inter_iff, mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff', not_le.mpr hc,
          or_false]
        tauto
      rw [hEq, ← Measure.restrict_apply
        (measurableSet_le measurable_const (hgm i).ennreal_ofReal)]
      have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ.restrict (M ∩ K i))
        (hgm i).ennreal_ofReal.aemeasurable (ENNReal.ofReal (1 / ((k : ℝ) + 1)))
      exact ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top (hlint i).ne hmarkov)
        (ENNReal.ofReal_pos.mpr hc).ne'
  · refine eq_univ_of_forall fun y ↦ ?_
    by_cases hy : y ∈ U
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hKU.symm ▸ hy : y ∈ ⋃ i, K i)
      rcases le_or_gt (g i y) 0 with h | h
      · exact ⟨Z i, Or.inr (Or.inl ⟨i, rfl⟩), hi, h⟩
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt h
        exact ⟨S (i, k), Or.inr (Or.inr ⟨(i, k), rfl⟩), hi, hk.le⟩
    · exact ⟨Uᶜ, Or.inl rfl, hy⟩

private theorem withDensity_preimage_graph_eq {N n : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))}
    {θ : EuclideanSpace ℝ (Fin N) → ℝ} {P : EuclideanSpace ℝ (Fin N) → Grassmannian n (EuclideanSpace ℝ (Fin N))}
    (hM : NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))) (hθ : ∀ x ∈ M, 0 < θ x)
    [SFinite ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M)]
    (htan : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M),
      HasWeightedApproximateTangentSpaceAt n M θ x (P x).toSubmodule)
    (A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)))) :
    ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M).withDensity
        (fun x ↦ ENNReal.ofReal (θ x)) ((fun x ↦ (x, P x)) ⁻¹' A) =
      ∫⁻ x in {x | x ∈ M ∧ ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin N)),
        HasWeightedApproximateTangentSpaceAt n M θ x S.toSubmodule ∧ (x, S) ∈ A},
        ENNReal.ofReal (θ x) ∂μHE[n] := by
  rw [withDensity_apply']
  have hsub : {x | x ∈ M ∧ ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin N)),
      HasWeightedApproximateTangentSpaceAt n M θ x S.toSubmodule ∧ (x, S) ∈ A} ⊆ M :=
    fun x hx ↦ hx.1
  conv_rhs => rw [← Measure.restrict_restrict_of_subset hsub]
  refine congrArg (fun μ' ↦ ∫⁻ x, ENNReal.ofReal (θ x) ∂μ') (Measure.restrict_congr_set ?_)
  filter_upwards [htan, ae_restrict_mem₀ hM] with x hx hxM
  change ((x, P x) ∈ A) = (x ∈ M ∧ ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin N)),
    HasWeightedApproximateTangentSpaceAt n M θ x S.toSubmodule ∧ (x, S) ∈ A)
  refine propext ⟨fun h ↦ ⟨hxM, P x, hx, h⟩, ?_⟩
  rintro ⟨-, S, hS, hSA⟩
  have hPS : P x = S :=
    Grassmannian.ext (HasWeightedApproximateTangentSpaceAt.unique (hθ x hxM).ne' hx hS)
  change (x, P x) ∈ A
  rwa [hPS]

private theorem measure_eq_lintegral_of_isVarifoldOf {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    {V : Varifold n U} {M : Set (EuclideanSpace ℝ (Fin N))} {θ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV : V.isVarifoldOf M θ) :
    ∀ A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))), MeasurableSet A →
      V.toMeasure A = ∫⁻ x in {x | x ∈ M ∧ ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin N)),
        HasWeightedApproximateTangentSpaceAt n M θ x S.toSubmodule ∧ (x, S) ∈ A},
        ENNReal.ofReal (θ x) ∂μHE[n] := by
  obtain ⟨-, ⟨hMU, hM, hθ, -, hθint⟩, P, hP, htan, hVeq⟩ := hV
  have := sigmaFinite_restrict_of_integrableOn N μHE[n] U M θ V.isOpen_domain hMU hθ hθint
  intro A hA
  rw [hVeq, Measure.map_apply_of_aemeasurable (aemeasurable_id'.prodMk hP) hA]
  exact withDensity_preimage_graph_eq hM hθ htan A

private theorem isVarifoldOf_of_measure_eq_lintegral {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    {V : Varifold n U} {M : Set (EuclideanSpace ℝ (Fin N))} {θ : EuclideanSpace ℝ (Fin N) → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → Grassmannian n (EuclideanSpace ℝ (Fin N))}
    (hrect : CountablyRectifiable n M) (hloc : isLocallyIntegrableMultiplicityOn n U M θ)
    (hP : AEMeasurable P (((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M).withDensity
      (fun x ↦ ENNReal.ofReal (θ x))))
    (htan : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M),
      HasWeightedApproximateTangentSpaceAt n M θ x (P x).toSubmodule)
    (hform : ∀ A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))),
      MeasurableSet A →
      V.toMeasure A = ∫⁻ x in {x | x ∈ M ∧ ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin N)),
        HasWeightedApproximateTangentSpaceAt n M θ x S.toSubmodule ∧ (x, S) ∈ A},
        ENNReal.ofReal (θ x) ∂μHE[n]) :
    V.isVarifoldOf M θ := by
  have := sigmaFinite_restrict_of_integrableOn N μHE[n] U M θ V.isOpen_domain hloc.1 hloc.2.2.1
    hloc.2.2.2.2
  refine ⟨hrect, hloc, P, hP, htan, ?_⟩
  ext A hA
  rw [hform A hA, Measure.map_apply_of_aemeasurable (aemeasurable_id'.prodMk hP) hA,
    withDensity_preimage_graph_eq hloc.2.1 hloc.2.2.1 htan A]

private theorem isIntegral_of_rescaled_restriction :
    ∀ (N n : ℕ) (U O : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (W : Varifold n O) (ξ : EuclideanSpace ℝ (Fin N)) (t : ℝ), 0 < t → (∀ y ∈ O, ξ + t • y ∈ U) → V.isIntegral → W.toMeasure = ((ENNReal.ofReal (t⁻¹ ^ n) • V.toMeasure.map (fun z ↦ (t⁻¹ • (z.1 - ξ), z.2)))).restrict (O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) → W.isIntegral := by
  intro N n U O V W ξ t ht hσU hV hW
  have ht0 : t ≠ 0 := ht.ne'
  obtain ⟨M, θ, hVM, hθnat⟩ := hV
  have hVrep := measure_eq_lintegral_of_isVarifoldOf hVM
  obtain ⟨hMrect, ⟨-, hMmeas, hθpos, hθae, hθint⟩, P, hPae, hPtan, -⟩ := hVM
  have hη : ∀ y : EuclideanSpace ℝ (Fin N), t⁻¹ • (ξ + t • y - ξ) = y := fun y ↦ by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  have hσsurj : Function.Surjective (fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) := fun x ↦
    ⟨t⁻¹ • (x - ξ), by simp only [smul_smul, mul_inv_cancel₀ ht0, one_smul, add_sub_cancel]⟩
  have hσemb : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) :=
    ((Homeomorph.smulOfNeZero t ht0).trans (Homeomorph.addLeft ξ)).measurableEmbedding
  have hc0 : ENNReal.ofReal (t ^ n) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos ht n)).ne'
  have hrestr := restrict_similarity_image N n ξ t
  have hqmp : Measure.QuasiMeasurePreserving (fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y)
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) μHE[n] := by
    have h := hrestr univ ht
    rw [image_univ_of_surjective hσsurj, Measure.restrict_univ] at h
    have hac := Measure.absolutelyContinuous_smul (μ := (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).map
      (fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y)) hc0
    rw [← h] at hac
    exact ⟨hσemb.measurable, hac⟩
  have htan : ∀ y ∈ O, ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      HasWeightedApproximateTangentSpaceAt n (O ∩ (fun w : EuclideanSpace ℝ (Fin N) ↦ ξ + t • w) ⁻¹' M)
          (fun w : EuclideanSpace ℝ (Fin N) ↦ θ (ξ + t • w)) y P ↔
        HasWeightedApproximateTangentSpaceAt n M θ (ξ + t • y) P := fun y hy P ↦ by
    have hnull : (μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))
        (symmDiff (O ∩ (fun w : EuclideanSpace ℝ (Fin N) ↦ ξ + t • w) ⁻¹' M)
          ((fun w : EuclideanSpace ℝ (Fin N) ↦ ξ + t • w) ⁻¹' M) ∩ O) = 0 := by
      refine measure_mono_null (fun z hz ↦ ?_) measure_empty
      rcases hz.1 with h | h
      · exact h.2 h.1.2
      · exact h.2 ⟨hz.2, h.1⟩
    have hnull' := hnull
    rw [symmDiff_comm] at hnull'
    exact ⟨fun h ↦ (hasWeightedApproximateTangentSpaceAt_similarity_iff N n M θ ξ y t P ht).1
        (Currents.hasWeightedApproximateTangentSpaceAt_congr_on_open N n _ _ _ _ y O
          W.isOpen_domain hy hnull (ae_of_all _ fun _ ↦ rfl) rfl P h),
      fun h ↦ Currents.hasWeightedApproximateTangentSpaceAt_congr_on_open N n _ _ _ _ y O
          W.isOpen_domain hy hnull' (ae_of_all _ fun _ ↦ rfl) rfl P
          ((hasWeightedApproximateTangentSpaceAt_similarity_iff N n M θ ξ y t P ht).2 h)⟩
  have hchange : ∀ E : Set (EuclideanSpace ℝ (Fin N)),
      ∫⁻ y in E, ENNReal.ofReal (θ (ξ + t • y)) ∂μHE[n] =
        ENNReal.ofReal (t⁻¹ ^ n) *
          ∫⁻ x in (fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) '' E, ENNReal.ofReal (θ x) ∂μHE[n] := by
    intro E
    rw [hrestr E ht, lintegral_smul_measure, hσemb.lintegral_map, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 ht.le) n), ← mul_pow, inv_mul_cancel₀ ht0,
      one_pow, ENNReal.ofReal_one, one_mul]
  set σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun y ↦ ξ + t • y with hσdef
  have hqmpM : Measure.QuasiMeasurePreserving σ
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (σ ⁻¹' M))
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M) := by
    have h := hrestr (σ ⁻¹' M) ht
    rw [image_preimage_eq M hσsurj] at h
    refine ⟨hσemb.measurable, ?_⟩
    rw [h]
    exact Measure.absolutelyContinuous_smul hc0
  have hM'meas : NullMeasurableSet (O ∩ σ ⁻¹' M) (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) :=
    W.isOpen_domain.measurableSet.nullMeasurableSet.inter (hMmeas.preimage hqmp)
  have hmono : (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (O ∩ σ ⁻¹' M) ≪
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (σ ⁻¹' M) :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono inter_subset_right le_rfl)
  have hPae' : AEMeasurable P ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M) :=
    hPae.mono_ac (withDensity_absolutelyContinuous' hθae.ennreal_ofReal
      (by
        filter_upwards [ae_restrict_mem₀ hMmeas] with x hx
        exact (ENNReal.ofReal_pos.2 (hθpos x hx)).ne'))
  have hθ'ae : AEMeasurable (fun y ↦ θ (σ y))
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (O ∩ σ ⁻¹' M)) :=
    (hθae.comp_quasiMeasurePreserving hqmpM).mono_ac hmono
  have hP'ae : AEMeasurable (fun y ↦ P (σ y))
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (O ∩ σ ⁻¹' M)) :=
    (hPae'.comp_quasiMeasurePreserving hqmpM).mono_ac hmono
  have hP'tan : ∀ᵐ y ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (O ∩ σ ⁻¹' M)),
      HasWeightedApproximateTangentSpaceAt n (O ∩ σ ⁻¹' M) (fun y ↦ θ (σ y)) y
        (P (σ y)).toSubmodule := by
    filter_upwards [hmono.ae_le (hqmpM.ae hPtan), ae_restrict_mem₀ hM'meas] with y hy hyM'
    exact (htan y hyM'.1 _).2 hy
  have hint' : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ O →
      IntegrableOn (fun y ↦ θ (σ y)) ((O ∩ σ ⁻¹' M) ∩ K) μHE[n] := by
    intro K hK hKO
    have hσK : (fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) '' K ⊆ U := by
      rintro _ ⟨y, hy, rfl⟩
      exact hσU y (hKO hy)
    have hθK := hθint _ (hK.image (show Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) by fun_prop))
      hσK
    rw [← image_preimage_inter, IntegrableOn, hrestr _ ht,
      integrable_smul_measure hc0 ENNReal.ofReal_ne_top, hσemb.integrable_map_iff] at hθK
    have hset : (O ∩ (fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) ⁻¹' M) ∩ K =
        (fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) ⁻¹' M ∩ K :=
      Subset.antisymm (fun y hy ↦ ⟨hy.1.2, hy.2⟩) (fun y hy ↦ ⟨⟨hKO hy.2, hy.1⟩, hy.2⟩)
    rw [hset]
    exact hθK
  have hform : ∀ A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))),
      MeasurableSet A → W.toMeasure A = ∫⁻ x in {x | x ∈ O ∩ σ ⁻¹' M ∧
        ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin N)),
          HasWeightedApproximateTangentSpaceAt n (O ∩ σ ⁻¹' M) (fun y ↦ θ (σ y)) x S.toSubmodule ∧
            (x, S) ∈ A}, ENNReal.ofReal (θ (σ x)) ∂μHE[n] := by
    intro A hA
    have hOA : MeasurableSet (A ∩ O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) :=
      hA.inter (W.isOpen_domain.measurableSet.prod MeasurableSet.univ)
    have hΦ : Measurable (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ (t⁻¹ • (z.1 - ξ), z.2)) := by
      fun_prop
    rw [hW, Measure.restrict_apply hA, Measure.smul_apply,
      Measure.map_apply hΦ hOA, smul_eq_mul, hVrep _ (hΦ hOA), hchange]
    refine congrArg (fun s ↦ ENNReal.ofReal (t⁻¹ ^ n) * ∫⁻ x in s, ENNReal.ofReal (θ x) ∂μHE[n])
      ((image_preimage_eq _ hσsurj).symm.trans (congrArg _ ?_))
    ext y
    simp only [hσdef, mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, hη]
    constructor
    · rintro ⟨hyM, S, hS, hyA, hyO⟩
      exact ⟨⟨hyO, hyM⟩, S, (htan y hyO _).2 hS, hyA⟩
    · rintro ⟨⟨hyO, hyM⟩, S, hS, hyA⟩
      exact ⟨hyM, S, (htan y hyO _).1 hS, hyA, hyO⟩
  refine ⟨O ∩ σ ⁻¹' M, fun y ↦ θ (σ y), isVarifoldOf_of_measure_eq_lintegral
    ((countablyRectifiable_similarity_preimage N n ξ t M ht hMrect).mono inter_subset_right)
    ⟨inter_subset_left, hM'meas, fun y hy ↦ hθpos _ hy.2, hθ'ae, hint'⟩
    (hP'ae.mono_ac (withDensity_absolutelyContinuous _ _)) hP'tan hform, ?_⟩
  · have h := hrestr ((fun y : EuclideanSpace ℝ (Fin N) ↦ ξ + t • y) ⁻¹' M) ht
    rw [image_preimage_eq M hσsurj] at h
    rw [h, Measure.ae_ennreal_smul_measure_iff hc0, hσemb.ae_map_iff] at hθnat
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_right hθnat

private theorem exists_integral_blowup :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (Vi : ℕ → Varifold n U) (V : Varifold n U)
      (ξ : EuclideanSpace ℝ (Fin N)) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ₀ c r : ℝ), radonConverges Vi V →
      (∀ i, (Vi i).isIntegral) → ∀ hVi : (∀ i, (Vi i).hasLocallyBoundedFirstVariation),
      V.hasTangentPlane ξ P θ₀ → 0 < r →
      (∀ ρ : ℝ, 0 < ρ → ρ < r →
        liminf (fun i ↦ (Vi i).totalVariationMeasure (hVi i) (closedBall ξ ρ)) atTop ≤
          ENNReal.ofReal (c * ρ ^ n)) →
      ∃ W : ℕ → Varifold n (ball (0 : EuclideanSpace ℝ (Fin N)) 5), (∀ k, (W k).isIntegral) ∧
        ∃ hW : (∀ k, (W k).hasLocallyBoundedFirstVariation),
        Tendsto (fun k ↦ (W k).totalVariationMeasure (hW k) (ball (0 : EuclideanSpace ℝ (Fin N)) 5)) atTop (𝓝 0) ∧
        ∀ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ),
          tsupport f ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 5 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) →
          Tendsto (fun k ↦ ∫ z, f z ∂(W k).toMeasure) atTop
            (𝓝 (θ₀ * ∫ z, f z ∂(planeVarifoldMeasure P))) := by
  intro N n U Vi V ξ P θ₀ c r hconv hint hlbfv htan hr hlim
  obtain ⟨hξU, -, htanf'⟩ := hasTangentPlane_iff.1 htan
  have htanf : ∀ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ),
      Tendsto (fun t : ℝ ↦ ∫ z, f z ∂(ENNReal.ofReal (t⁻¹ ^ n) •
        V.toMeasure.map (fun z ↦ (t⁻¹ • (z.1 - ξ), z.2))))
        (𝓝[>] 0) (𝓝 (θ₀ * ∫ z, f z ∂(planeVarifoldMeasure P))) := htanf'
  set O : Set (EuclideanSpace ℝ (Fin N)) := ball (0 : EuclideanSpace ℝ (Fin N)) 5 with hO
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp V.isOpen_domain ξ hξU
  set δ₀ : ℝ := min r ε / 7 with hδ₀
  have hδ₀pos : 0 < δ₀ := by positivity
  set lam : ℕ → ℝ := fun k ↦ δ₀ * (1 / ((k : ℝ) + 1)) with hlam
  have hlampos : ∀ k, 0 < lam k := fun k ↦ by positivity
  have hlamle : ∀ k, lam k ≤ δ₀ := by
    intro k
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc lam k = δ₀ * (1 / ((k : ℝ) + 1)) := rfl
      _ ≤ δ₀ * 1 := mul_le_mul_of_nonneg_left h1 hδ₀pos.le
      _ = δ₀ := mul_one _
  have hlamr : ∀ k, lam k * 5 < r := by
    intro k
    have : δ₀ * 5 < r := by
      have := min_le_left r ε
      rw [hδ₀]; nlinarith
    nlinarith [hlamle k]
  have hlamε : ∀ k, lam k * 6 < ε := by
    intro k
    have : δ₀ * 6 < ε := by
      have := min_le_right r ε
      rw [hδ₀]; nlinarith
    nlinarith [hlamle k]
  have hlamlim : Tendsto lam atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul δ₀
    simpa [hlam] using this
  have hlamwithin : Tendsto lam atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlamlim, Eventually.of_forall hlampos⟩
  have hinU : ∀ k (y : EuclideanSpace ℝ (Fin N)), ‖y‖ ≤ 6 → ξ + lam k • y ∈ U := by
    intro k y hy
    apply hεU
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hlampos k)]
    calc lam k * ‖y‖ ≤ lam k * 6 := mul_le_mul_of_nonneg_left hy (hlampos k).le
      _ < ε := hlamε k
  have hballU : ∀ k, ∀ y ∈ O, ξ + lam k • y ∈ U := by
    intro k y hy
    apply hinU
    rw [hO, mem_ball, dist_zero_right] at hy
    linarith
  obtain ⟨χ0, hχ1, hχ0, hχc, hχI⟩ := exists_continuous_one_zero_of_isCompact
    (X := EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)))
    (s := closedBall (0 : EuclideanSpace ℝ (Fin N)) 5 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))
    (t := (ball (0 : EuclideanSpace ℝ (Fin N)) 6)ᶜ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))
    ((isCompact_closedBall _ _).prod isCompact_univ)
    (isOpen_ball.isClosed_compl.prod isClosed_univ)
    (by
      rw [Set.disjoint_left]
      rintro z ⟨hz, -⟩ ⟨hz', -⟩
      exact hz' (closedBall_subset_ball (by norm_num) hz))
  let χ : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ) := ⟨χ0, hχc⟩
  have hχnn : ∀ z, 0 ≤ χ z := fun z ↦ (hχI z).1
  have hχone : ∀ z ∈ O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), χ z = 1 := by
    intro z hz
    exact hχ1 ⟨ball_subset_closedBall hz.1, trivial⟩
  have hχsupp : ∀ z ∈ tsupport χ, ‖z.1‖ ≤ 6 := by
    have hsub : tsupport χ ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin N)) 6 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
      apply closure_minimal _ (isClosed_closedBall.prod isClosed_univ)
      intro z hz
      refine ⟨?_, trivial⟩
      by_contra h
      apply hz
      exact hχ0 ⟨fun h' ↦ h (ball_subset_closedBall h'), trivial⟩
    intro z hz
    simpa using (hsub hz).1
  have hχU : ∀ k, ∀ z ∈ tsupport χ, ξ + lam k • z.1 ∈ U :=
    fun k z hz ↦ hinU k z.1 (hχsupp z hz)
  obtain ⟨g, hgsupp, hgdense⟩ := exists_dense_seq_ball N n 5 (by norm_num)
  have hgU : ∀ k m, ∀ z ∈ tsupport (g m), ξ + lam k • z.1 ∈ U := by
    intro k m z hz
    apply hinU
    have := (hgsupp m hz).1
    rw [mem_ball, dist_zero_right] at this
    linarith
  set c' : ℝ := max c 1 with hc'
  have hc'pos : 0 < c' := lt_of_lt_of_le one_pos (le_max_right c 1)
  have hsel : ∀ k, ∃ i, (Vi i).totalVariationMeasure (hlbfv i) (closedBall ξ (lam k * 5)) <
        ENNReal.ofReal (2 * c' * (lam k * 5) ^ n) ∧
      (∀ m ∈ Finset.range (k + 1), |∫ z, g m z ∂((ENNReal.ofReal ((lam k)⁻¹ ^ n) • (Vi i).toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2)))) -
          ∫ z, g m z ∂((ENNReal.ofReal ((lam k)⁻¹ ^ n) • V.toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2))))| < 1 / ((k : ℝ) + 1)) ∧
      ∫ z, χ z ∂((ENNReal.ofReal ((lam k)⁻¹ ^ n) • (Vi i).toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2)))) <
        ∫ z, χ z ∂((ENNReal.ofReal ((lam k)⁻¹ ^ n) • V.toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2)))) + 1 := by
    intro k
    have hρ : 0 < lam k * 5 := by have := hlampos k; positivity
    have hv : ∃ᶠ i in atTop, (Vi i).totalVariationMeasure (hlbfv i) (closedBall ξ (lam k * 5)) <
        ENNReal.ofReal (2 * c' * (lam k * 5) ^ n) := by
      have hp : 0 < c' * (lam k * 5) ^ n := by positivity
      have hlt : liminf (fun i ↦ (Vi i).totalVariationMeasure (hlbfv i) (closedBall ξ (lam k * 5))) atTop <
          ENNReal.ofReal (2 * c' * (lam k * 5) ^ n) := by
        refine lt_of_le_of_lt (hlim _ hρ (hlamr k)) ?_
        calc ENNReal.ofReal (c * (lam k * 5) ^ n) ≤ ENNReal.ofReal (c' * (lam k * 5) ^ n) :=
              ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right (le_max_left c 1) (by positivity))
          _ < ENNReal.ofReal (2 * c' * (lam k * 5) ^ n) := by
              rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
              nlinarith
      exact frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    have hvi : ∀ᶠ i in atTop, ∀ m ∈ Finset.range (k + 1),
        |∫ z, g m z ∂((ENNReal.ofReal ((lam k)⁻¹ ^ n) • (Vi i).toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2)))) -
          ∫ z, g m z ∂((ENNReal.ofReal ((lam k)⁻¹ ^ n) • V.toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2))))| < 1 / ((k : ℝ) + 1) := by
      rw [Filter.eventually_all_finset]
      intro m _
      have ht := tendsto_integral_rescaled N n U Vi V ξ (lam k) (g m) hconv
        (hlampos k) (hgU k m)
      have := Metric.tendsto_nhds.mp ht (1 / ((k : ℝ) + 1)) (by positivity)
      filter_upwards [this] with i hi
      simpa [Real.dist_eq] using hi
    have hvii : ∀ᶠ i in atTop, ∫ z, χ z ∂((ENNReal.ofReal ((lam k)⁻¹ ^ n) • (Vi i).toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2)))) <
        ∫ z, χ z ∂((ENNReal.ofReal ((lam k)⁻¹ ^ n) • V.toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2)))) + 1 := by
      have ht := tendsto_integral_rescaled N n U Vi V ξ (lam k) χ hconv
        (hlampos k) (hχU k)
      exact ht.eventually_lt_const (lt_add_one _)
    exact (hv.and_eventually (hvi.and hvii)).exists
  choose i hi using hsel
  have hD : ∀ k, ∃ W : Varifold n O,
      W.toMeasure = ((ENNReal.ofReal ((lam k)⁻¹ ^ n) • (Vi (i k)).toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2)))).restrict
        (O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ∧
      ∃ hW : W.hasLocallyBoundedFirstVariation, W.totalVariationMeasure hW O ≤ ENNReal.ofReal ((lam k)⁻¹ ^ n * lam k) *
        (Vi (i k)).totalVariationMeasure (hlbfv (i k)) (closedBall ξ (lam k * 5)) :=
    fun k ↦ exists_blowup_variation_le N n U (Vi (i k)) ξ (lam k) 5
      (hlbfv _) (hlampos k) (by norm_num) (hballU k)
  choose W hWmeas hWlbfv hWvar using hD
  refine ⟨W, fun k ↦ ?_, hWlbfv, ?_, ?_⟩
  · exact isIntegral_of_rescaled_restriction N n U O (Vi (i k)) (W k) ξ (lam k)
      (hlampos k) (hballU k) (hint _) (hWmeas k)
  · have hbound : ∀ k, (W k).totalVariationMeasure (hWlbfv k) O ≤ ENNReal.ofReal (2 * c' * 5 ^ n * lam k) := by
      intro k
      refine (hWvar k).trans ?_
      calc ENNReal.ofReal ((lam k)⁻¹ ^ n * lam k) *
            (Vi (i k)).totalVariationMeasure (hlbfv (i k)) (closedBall ξ (lam k * 5))
          ≤ ENNReal.ofReal ((lam k)⁻¹ ^ n * lam k) *
            ENNReal.ofReal (2 * c' * (lam k * 5) ^ n) := by gcongr; exact (hi k).1.le
        _ = ENNReal.ofReal ((lam k)⁻¹ ^ n * lam k * (2 * c' * (lam k * 5) ^ n)) :=
            (ENNReal.ofReal_mul (p := (lam k)⁻¹ ^ n * lam k)
              (q := 2 * c' * (lam k * 5) ^ n) (by have := hlampos k; positivity)).symm
        _ = ENNReal.ofReal (2 * c' * 5 ^ n * lam k) := by
            congr 1
            have hl := (hlampos k).ne'
            rw [mul_pow, inv_pow]
            field_simp
    have hupper : Tendsto (fun k ↦ ENNReal.ofReal (2 * c' * 5 ^ n * lam k)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (hlamlim.const_mul (2 * c' * 5 ^ n))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ zero_le) hbound
  · intro f hf
    set A : ℝ := θ₀ * ∫ z, χ z ∂(planeVarifoldMeasure P) with hA
    have hχtan : ∀ᶠ k in atTop, ∫ z, χ z ∂((ENNReal.ofReal ((lam k)⁻¹ ^ n) • V.toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2)))) < A + 1 :=
      ((htanf χ).comp hlamwithin).eventually_lt_const (lt_add_one _)
    have hmass : ∀ (V' : Varifold n U) (k : ℕ),
        (ENNReal.ofReal ((lam k)⁻¹ ^ n) • V'.toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2))) (O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≤
          ENNReal.ofReal (∫ z, χ z ∂((ENNReal.ofReal ((lam k)⁻¹ ^ n) • V'.toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2))))) := by
      intro V' k
      have hint' :=
        integrable_rescaled N n U V' ξ (lam k) χ (hlampos k) (hχU k)
      rw [ofReal_integral_eq_lintegral_ofReal hint' (Eventually.of_forall hχnn),
        ← lintegral_indicator_one (measurableSet_ball.prod MeasurableSet.univ)]
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))
      · change (O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))).indicator 1 z ≤ ENNReal.ofReal (χ z)
        rw [indicator_of_mem hz, hχone z hz]; simp
      · change (O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))).indicator 1 z ≤ ENNReal.ofReal (χ z)
        rw [indicator_of_notMem hz]; exact zero_le
    have hmassμ : ∀ᶠ k in atTop,
        (W k).toMeasure (O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≤ ENNReal.ofReal (A + 2) := by
      filter_upwards [hχtan] with k hk
      rw [hWmeas k, Measure.restrict_apply_self]
      refine (hmass (Vi (i k)) k).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith [(hi k).2.2]
    have hmassν : ∀ᶠ k in atTop,
        (ENNReal.ofReal ((lam k)⁻¹ ^ n) • V.toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2))) (O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≤
          ENNReal.ofReal (A + 2) := by
      filter_upwards [hχtan] with k hk
      refine (hmass V k).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith
    have hrestrict : ∀ (h : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)),
        tsupport h ⊆ O ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) → ∀ k,
        ∫ z, h z ∂(W k).toMeasure = ∫ z, h z ∂((ENNReal.ofReal ((lam k)⁻¹ ^ n) • (Vi (i k)).toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2)))) := by
      intro h hh k
      rw [hWmeas k]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz ↦ image_eq_zero_of_notMem_tsupport (fun h' ↦ hz (hh h')))
    have hconvg : ∀ m, Tendsto (fun k ↦ ∫ z, g m z ∂(W k).toMeasure -
        ∫ z, g m z ∂((ENNReal.ofReal ((lam k)⁻¹ ^ n) • V.toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2))))) atTop (𝓝 0) := by
      intro m
      apply squeeze_zero_norm' _ tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [eventually_ge_atTop m] with k hk
      rw [hrestrict (g m) (hgsupp m) k, Real.norm_eq_abs]
      exact ((hi k).2.1 m (Finset.mem_range.mpr (by omega))).le
    have hdiff := tendsto_of_dense_family N n O g (fun k ↦ (W k).toMeasure)
      (fun k ↦ (ENNReal.ofReal ((lam k)⁻¹ ^ n) • V.toMeasure.map (fun z ↦ ((lam k)⁻¹ • (z.1 - ξ), z.2)))) (ENNReal.ofReal (A + 2)) measurableSet_ball
      ENNReal.ofReal_ne_top hgsupp hgdense hmassμ hmassν hconvg f hf
    have hb := (htanf f).comp hlamwithin
    have := hdiff.add hb
    simpa using this

private theorem weight_densityFailure_eq_zero {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    {V : Varifold n U} (hV : V.isIntegral) :
    V.weight {x | ¬ ∃ θ : ℝ≥0∞, HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ)
      (Nat.cast_nonneg n) univ x θ ∧ 1 ≤ θ} = 0 := ae_iff.1 <| by
  filter_upwards [integral_density_integer N n U V hV] with x ⟨k, hk, hx⟩
  exact ⟨k, hx, by exact_mod_cast hk⟩

private theorem le_of_isIntegral {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    {V : Varifold n U} (hV : V.isIntegral) : n ≤ N := by
  obtain ⟨-, -, ⟨-, -, P, -⟩, -⟩ := hV
  have h := Submodule.finrank_le (P 0).toSubmodule
  rwa [(P 0).finrank_eq, finrank_euclideanSpace_fin] at h

theorem isIntegral_of_radonConverges_of_isIntegral :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (Vi : ℕ → Varifold n U) (V : Varifold n U),
      (∀ i, (Vi i).isIntegral) → ∀ hVi : (∀ i, (Vi i).hasLocallyBoundedFirstVariation),
      (∀ W, isRelCompactOpenIn W U →
        ⨆ i, ((Vi i).weight W + (Vi i).totalVariationMeasure (hVi i) W) ≠ ∞) →
      radonConverges Vi V → V.isIntegral := by
  intro N n U Vi V hint hδ hbound hV
  have hδle : ∀ W i, (Vi i).totalVariationMeasure (hδ i) W ≤
      ⨆ i, ((Vi i).weight W + (Vi i).totalVariationMeasure (hδ i) W) := fun W i ↦
    le_add_self.trans (le_iSup (fun i ↦ (Vi i).weight W + (Vi i).totalVariationMeasure (hδ i) W) i)
  obtain ⟨hVδ, -, hV1⟩ := Density.density_semicontinuity N n U Vi V
    (fun i ↦ {x | ¬ ∃ θ : ℝ≥0∞, HasDimensionalDensityAt (Vi i).weight.toOuterMeasure (n : ℝ)
      (Nat.cast_nonneg n) univ x θ ∧ 1 ≤ θ}) hV hδ
    (fun W hW ↦ ne_top_of_le_ne_top (hbound W hW)
      (liminf_le_of_frequently_le' (Frequently.of_forall fun i ↦ hδle W i)))
    (fun i y hy ↦ not_not.1 hy.2)
    (fun W _ ↦ tendsto_const_nhds.congr fun i ↦
      (measure_mono_null inter_subset_left (weight_densityFailure_eq_zero (hint i))).symm)
  have hpos : ∀ᵐ x ∂V.weight, ∃ θ : ℝ≥0∞, HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ)
      (Nat.cast_nonneg n) univ x θ ∧ 0 < θ :=
    hV1.mono fun x ⟨t, ht, h1t⟩ ↦ ⟨t, ht, zero_lt_one.trans_le h1t⟩
  obtain ⟨θ, hVM, hM, hMnull⟩ := canonical_tangent_representation N n U V hVδ hpos
  obtain ⟨Θ, -, hΘ⟩ := Monotonicity.ae_exists_hasDensity N n U V hVδ
  have hc := ae_liminf_variation_le N n U V.weight (fun i ↦ (Vi i).totalVariationMeasure (hδ i))
    V.isOpen_domain ((V.weight_apply V.isOpen_domain.isClosed_compl.measurableSet).trans V.supported)
    (fun W hW ↦ ne_top_of_le_ne_top (hbound W hW) (iSup_le fun i ↦ hδle W i))
    (hΘ.mono fun x hx ↦ ⟨Θ x, hx.2, hx.1⟩)
  have hθ : ∀ᵐ ξ ∂V.weight, ξ ∈ {x | x ∈ V.weight.support ∧
      ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'} →
        ∃ m : ℕ, θ ξ = m := by
    filter_upwards [hc] with ξ ⟨c, r, hr, hcr⟩ hξ
    obtain ⟨P, hP⟩ := (hM ξ hξ).1
    obtain ⟨W, hW, hWδ, hWδ0, hWP⟩ :=
      exists_integral_blowup N n U Vi V ξ P (θ ξ) c r hV hint hδ hP hr hcr
    exact flat_limit_integer_multiplicity N n P (θ ξ) W hP.2.1 hW hWδ hWδ0 hWP
  have hθM : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict {x | x ∈ V.weight.support ∧
      ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ), V.hasTangentPlane x T θ'}),
        ∃ m : ℕ, θ x = m := by
    rw [ae_iff, Measure.restrict_apply₀' hVM.2.1]
    refine hMnull _ inter_subset_right (measure_mono_null ?_ (ae_iff.1 hθ))
    exact fun x hx h ↦ hx.1 (h hx.2)
  have hnN : n ≤ N := le_of_isIntegral (hint 0)
  obtain ⟨θ', hθ'T, hVM'⟩ := isRectifiable_of_ae_hasTangentPlane N n U V hnN
    (Allard.isRectifiable_and_ae_hasTangentPlane_of_density_pos N n U V hnN hVδ hpos).2
  refine ⟨_, θ', hVM', ?_⟩
  filter_upwards [hθM, ae_restrict_mem₀ hVM.2.1] with x hx hxM
  obtain ⟨T, hT⟩ := hθ'T x hxM
  obtain ⟨T', hT'⟩ := (hM x hxM).1
  rw [(hasTangentPlane_unique N n U V x T' T (θ x) (θ' x) hT' hT).2]
  exact hx

theorem exists_radonConverges_integral_of_uniform_mass :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (Vj : ℕ → Varifold n U),
      (∀ j, (Vj j).isIntegral) → ∀ hVj : (∀ j, (Vj j).hasLocallyBoundedFirstVariation),
      (∀ W, isRelCompactOpenIn W U →
        ⨆ j, ((Vj j).weight W + (Vj j).totalVariationMeasure (hVj j) W) ≠ ∞) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V : Varifold n U,
        radonConverges (fun j ↦ Vj (φ j)) V ∧ V.isIntegral ∧
        ∃ hV : V.hasLocallyBoundedFirstVariation, ∀ W, isRelCompactOpenIn W U →
          V.totalVariationMeasure hV W ≤
            liminf (fun j ↦ (Vj (φ j)).totalVariationMeasure (hVj (φ j)) W) atTop := by
  intro N n U Vj hint hδ hbound
  obtain ⟨φ, hφ, V, hV, -, hVδ, -, hVlim⟩ := exists_radonConverges_rectifiable_of_uniform_mass N n U
    Vj (fun j ↦ {x | ¬ ∃ θ : ℝ≥0∞, HasDimensionalDensityAt (Vj j).weight.toOuterMeasure (n : ℝ)
      (Nat.cast_nonneg n) univ x θ ∧ 1 ≤ θ}) hδ (le_of_isIntegral (hint 0)) hbound
    (fun j x hx ↦ not_not.1 hx.2)
    (fun W _ ↦ tendsto_const_nhds.congr fun j ↦
      (measure_mono_null inter_subset_left (weight_densityFailure_eq_zero (hint j))).symm)
  refine ⟨φ, hφ, V, hV, isIntegral_of_radonConverges_of_isIntegral N n U (fun j ↦ Vj (φ j)) V
    (fun j ↦ hint (φ j)) (fun j ↦ hδ (φ j)) (fun W hW ↦ ?_) hV, hVδ, hVlim⟩
  exact ne_top_of_le_ne_top (hbound W hW) (iSup_le fun j ↦
    le_iSup (fun j ↦ (Vj j).weight W + (Vj j).totalVariationMeasure (hδ j) W) (φ j))

end DifferentialGeometry.Analysis.GeometricMeasure.Compactness
