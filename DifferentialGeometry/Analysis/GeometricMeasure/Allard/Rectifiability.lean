/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.FirstRectifiability
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.TangentCone
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.Representation

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal CompactlySupported Pointwise

namespace DifferentialGeometry.Analysis.GeometricMeasure.Allard

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

private theorem densityQuotient_eq {N : ℕ} (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) (ρ : ℝ) :
    dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x ρ =
      μ (closedBall x ρ) /
        (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n) := by
  rw [dimensionalDensityQuotient, univ_inter, ENNReal.rpow_natCast]
  rfl

private theorem sigmaFinite_restrict_of_countablyRectifiable :
    ∀ (N n : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))), CountablyRectifiable n M → SigmaFinite ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M) := by
  intro N n M hM
  obtain ⟨M₀, hM₀, F, hF, hcover⟩ := hM
  choose K hK using hF
  let C : ℕ × ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun p ↦ F p.1 '' closedBall 0 p.2
  have hCmeas : ∀ p, MeasurableSet (C p) := fun p ↦
    ((isCompact_closedBall _ _).image (hK p.1).continuous).isClosed.measurableSet
  have hCfin : ∀ p, (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (C p) < ∞ := by
    intro p
    have hball : (μHE[n] : Measure (EuclideanSpace ℝ (Fin n)))
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) p.2) < ∞ := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      exact measure_closedBall_lt_top
    have hle : (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (C p) ≤
        (K p.1 : ℝ≥0∞) ^ (n : ℝ) * (μHE[n] : Measure (EuclideanSpace ℝ (Fin n)))
          (closedBall (0 : EuclideanSpace ℝ (Fin n)) p.2) := by
      simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def,
        smul_eq_mul]
      rw [mul_left_comm]
      gcongr
      exact (hK p.1).hausdorffMeasure_image_le (Nat.cast_nonneg n) _
    exact hle.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg n) ENNReal.coe_ne_top) hball)
  let T := toMeasurable (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) M₀
  let S := T ∪ ⋃ p, C p
  have hSmeas : MeasurableSet S :=
    (measurableSet_toMeasurable _ _).union (MeasurableSet.iUnion hCmeas)
  have hMS : M ⊆ S := by
    intro x hx
    rcases hcover hx with h0 | hr
    · exact Or.inl (subset_toMeasurable _ _ h0)
    · obtain ⟨j, y, rfl⟩ := mem_iUnion.1 hr
      obtain ⟨k, hk⟩ := exists_nat_ge ‖y‖
      exact Or.inr (mem_iUnion.2 ⟨(j, k), y, mem_closedBall_zero_iff.2 hk, rfl⟩)
  refine Measure.sigmaFinite_of_countable (S := insert Sᶜ (insert T (range C)))
    (((countable_range C).insert _).insert _) ?_ ?_
  · rintro s (rfl | rfl | ⟨p, rfl⟩)
    · rw [Measure.restrict_apply hSmeas.compl,
        measure_mono_null (fun x hx ↦ (hx.1 (hMS hx.2)).elim) measure_empty]
      exact ENNReal.zero_lt_top
    · refine (Measure.restrict_apply_le _ _).trans_lt ?_
      rw [measure_toMeasurable, hM₀]
      exact ENNReal.zero_lt_top
    · exact (Measure.restrict_apply_le _ _).trans_lt (hCfin p)
  · rw [sUnion_insert, sUnion_insert, sUnion_range]
    exact compl_union_self S

private theorem hausdorff_null_of_weight_null_of_density_pos :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (Z : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ), (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → μ K ≠ ∞) → μ Z = 0 → (∀ x ∈ Z, 0 < θ x ∧ HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x (ENNReal.ofReal (θ x))) → μHE[n] Z = 0 := by
  intro N n μ Z θ hμK hμZ hZ
  have : IsFiniteMeasureOnCompacts μ := ⟨fun K hK ↦ (hμK K hK).lt_top⟩
  suffices hH : μH[(n : ℝ)] Z = 0 by
    rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, hH, smul_zero]
  have hω0 : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 :=
    (realUnitBallVolume_pos _).ne'
  have hωt : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := (realUnitBallVolume_ne_top _ _)
  have hcover : Z ⊆ ⋃ k : ℕ, {x | x ∈ Z ∧ 1 / ((k : ℝ) + 1) < θ x} := fun x hx ↦
    mem_iUnion.2 ((exists_nat_one_div_lt (hZ x hx).1).imp fun _ hk ↦ ⟨hx, hk⟩)
  refine measure_mono_null hcover (measure_iUnion_null fun k ↦ ?_)
  set A := {x | x ∈ Z ∧ 1 / ((k : ℝ) + 1) < θ x} with hA
  have hs : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hμA : μ A = 0 := measure_mono_null (fun x hx ↦ hx.1) hμZ
  set c : ℝ≥0∞ := ENNReal.ofReal (1 / ((k : ℝ) + 1)) * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) with hc
  have hc0 : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 hs).ne' hω0
  have hct : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωt
  have hball : ∀ x ∈ A, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      c * ENNReal.ofReal ρ ^ n ≤ μ (closedBall x ρ) := by
    intro x hx
    have hlt : ENNReal.ofReal (1 / ((k : ℝ) + 1)) < ENNReal.ofReal (θ x) :=
      (ENNReal.ofReal_lt_ofReal_iff (hs.trans hx.2)).2 hx.2
    filter_upwards [(hZ x hx.1).2.eventually (lt_mem_nhds hlt)] with ρ hρ
    rw [densityQuotient_eq] at hρ
    rw [hc, mul_assoc]
    exact ENNReal.mul_le_of_le_div hρ.le
  have hcov : ∀ O : Set (EuclideanSpace ℝ (Fin N)), IsOpen O → A ⊆ O →
      μH[(n : ℝ)] A ≤ 8 ^ n * c⁻¹ * μ O := by
    intro O hO hAO
    have hrad : ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin N)), ∃ ρ : ℝ, x ∈ A → 0 < ρ ∧ ρ ≤ 1 / ((m : ℝ) + 1) ∧
        closedBall x ρ ⊆ O ∧ c * ENNReal.ofReal ρ ^ n ≤ μ (closedBall x ρ) := by
      intro m x
      by_cases hx : x ∈ A
      · obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO x (hAO hx)
        have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < min δ (1 / ((m : ℝ) + 1)) :=
          nhdsWithin_le_nhds (gt_mem_nhds (lt_min hδ Nat.one_div_pos_of_nat))
        obtain ⟨ρ, ⟨hρc, hρs⟩, hρ0⟩ := (((hball x hx).and hsmall).and self_mem_nhdsWithin).exists
        exact ⟨ρ, fun _ ↦ ⟨hρ0, (hρs.trans_le (min_le_right _ _)).le,
          (closedBall_subset_ball (hρs.trans_le (min_le_left _ _))).trans hδO, hρc⟩⟩
      · exact ⟨1, fun h ↦ absurd h hx⟩
    choose r hr using hrad
    have hvit : ∀ m : ℕ, ∃ u ⊆ A, (u.PairwiseDisjoint fun b ↦ closedBall b (r m b)) ∧
        ∀ a ∈ A, ∃ b ∈ u, closedBall a (r m a) ⊆ closedBall b (4 * r m b) := fun m ↦
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall A id (r m)
        (1 / ((m : ℝ) + 1)) (fun a ha ↦ (hr m a ha).2.1) 4 (by norm_num)
    choose u huA hud huc using hvit
    have hcount : ∀ m, (u m).Countable := fun m ↦
      (hud m).countable_of_nonempty_interior fun b hb ↦
        ⟨b, ball_subset_interior_closedBall (mem_ball_self (hr m b (huA m hb)).1)⟩
    have : ∀ m, Countable (u m) := fun m ↦ (hcount m).to_subtype
    have hdiam : ∀ (b : EuclideanSpace ℝ (Fin N)) (R : ℝ), ediam (closedBall b R) ≤ ENNReal.ofReal (2 * R) :=
      fun b R ↦ ediam_le_of_forall_dist_le fun x hx y hy ↦
        calc dist x y ≤ dist x b + dist y b := dist_triangle_right _ _ _
          _ ≤ R + R := add_le_add hx hy
          _ = 2 * R := by ring
    have hsum : ∀ m, ∑' b : u m, ediam (closedBall (b : EuclideanSpace ℝ (Fin N)) (4 * r m b)) ^ (n : ℝ) ≤
        8 ^ n * c⁻¹ * μ O := by
      intro m
      calc ∑' b : u m, ediam (closedBall (b : EuclideanSpace ℝ (Fin N)) (4 * r m b)) ^ (n : ℝ)
          ≤ ∑' b : u m, 8 ^ n * c⁻¹ * μ (closedBall (b : EuclideanSpace ℝ (Fin N)) (r m b)) := by
            refine ENNReal.tsum_le_tsum fun b ↦ ?_
            obtain ⟨hb0, -, -, hbμ⟩ := hr m b (huA m b.2)
            have hd : ediam (closedBall (b : EuclideanSpace ℝ (Fin N)) (4 * r m b)) ≤
                8 * ENNReal.ofReal (r m b) := by
              refine (hdiam _ _).trans (le_of_eq ?_)
              rw [show 2 * (4 * r m b) = 8 * r m b by ring, ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_ofNat]
            rw [ENNReal.rpow_natCast, mul_assoc]
            calc ediam (closedBall (b : EuclideanSpace ℝ (Fin N)) (4 * r m b)) ^ n
                ≤ (8 * ENNReal.ofReal (r m b)) ^ n := by gcongr
              _ = 8 ^ n * ENNReal.ofReal (r m b) ^ n := mul_pow _ _ _
              _ ≤ 8 ^ n * (c⁻¹ * μ (closedBall (b : EuclideanSpace ℝ (Fin N)) (r m b))) := by
                gcongr
                exact (ENNReal.mul_le_iff_le_inv hc0 hct).1 hbμ
        _ = 8 ^ n * c⁻¹ * μ (⋃ b ∈ u m, closedBall b (r m b)) := by
            rw [ENNReal.tsum_mul_left, measure_biUnion (hcount m) (hud m)
              fun b _ ↦ measurableSet_closedBall]
        _ ≤ 8 ^ n * c⁻¹ * μ O := by
            gcongr
            exact iUnion₂_subset fun b hb ↦ (hr m b (huA m hb)).2.2.1
    calc μH[(n : ℝ)] A
        ≤ liminf (fun m ↦ ∑' b : u m, ediam (closedBall (b : EuclideanSpace ℝ (Fin N)) (4 * r m b)) ^ (n : ℝ))
            atTop :=
          Measure.hausdorffMeasure_le_liminf_tsum (n : ℝ) A
            (fun m : ℕ ↦ ENNReal.ofReal (8 * (1 / ((m : ℝ) + 1)))) ?_
            (fun m (b : u m) ↦ closedBall (b : EuclideanSpace ℝ (Fin N)) (4 * r m b)) ?_ ?_
      _ ≤ 8 ^ n * c⁻¹ * μ O := liminf_le_of_frequently_le' (Frequently.of_forall hsum)
    · have h := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 8)
      rwa [mul_zero, ENNReal.ofReal_zero] at h
    · refine Eventually.of_forall fun m b ↦ (hdiam _ _).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith [(hr m b (huA m b.2)).2.1]
    · refine Eventually.of_forall fun m a ha ↦ ?_
      obtain ⟨b, hb, hsub⟩ := huc m a ha
      exact mem_iUnion.2 ⟨⟨b, hb⟩, hsub (mem_closedBall_self (hr m a ha).1.le)⟩
  have hle : ∀ m : ℕ, μH[(n : ℝ)] A ≤ 8 ^ n * c⁻¹ * (m : ℝ≥0∞)⁻¹ := by
    intro m
    obtain ⟨O, hAO, hO, hμO⟩ := Set.exists_isOpen_lt_of_lt A ((m : ℝ≥0∞)⁻¹)
      (hμA.symm ▸ ENNReal.inv_pos.2 (ENNReal.natCast_ne_top m))
    exact (hcov O hO hAO).trans (by gcongr)
  have htend : Tendsto (fun m : ℕ ↦ 8 ^ n * c⁻¹ * (m : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
        (ENNReal.inv_ne_top.2 hc0)) : (0 : ℝ≥0∞) ≠ 0 ∨ 8 ^ n * c⁻¹ ≠ ∞)
    rwa [mul_zero] at h
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' htend hle)

private theorem weight_eq_setLIntegral_of_density :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (M E : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ), (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → μ K ≠ ∞) → SFinite ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M) → E ⊆ M → (∀ x ∈ M, 0 < θ x ∧ HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x (ENNReal.ofReal (θ x))) → (∀ B : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet B → μ B = ∫⁻ x in E ∩ B, ENNReal.ofReal (θ x) ∂μHE[n]) → ∀ B : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet B → μ B = ∫⁻ x in M ∩ B, ENNReal.ofReal (θ x) ∂μHE[n] := by
  intro N n μ M E θ hμK hSF hEM hθ hrep B hB
  set H : Measure (EuclideanSpace ℝ (Fin N)) := μHE[n]
  set ν : Measure (EuclideanSpace ℝ (Fin N)) := H.restrict M with hν
  set Bs : Set (EuclideanSpace ℝ (Fin N)) := toMeasurable ν E
  have hBs : MeasurableSet Bs := measurableSet_toMeasurable ν E
  have hEBs : E ⊆ Bs := subset_toMeasurable ν E
  have hμc : μ Bsᶜ = 0 := by
    have hempty : E ∩ Bsᶜ = ∅ := subset_empty_iff.1 fun x hx ↦ hx.2 (hEBs hx.1)
    rw [hrep Bsᶜ hBs.compl, hempty, Measure.restrict_empty, lintegral_zero_measure]
  have hμZ : μ (M \ Bs) = 0 := measure_mono_null (fun x hx ↦ hx.2) hμc
  have hHZ : H (M \ Bs) = 0 :=
    hausdorff_null_of_weight_null_of_density_pos N n μ (M \ Bs) θ hμK hμZ
      fun x hx ↦ hθ x hx.1
  have hres : H.restrict (E ∩ B) = H.restrict (M ∩ B) := by
    refine Measure.ext fun D hD ↦ ?_
    rw [Measure.restrict_apply hD, Measure.restrict_apply hD]
    refine le_antisymm (measure_mono (inter_subset_inter_right D
      (inter_subset_inter_left B hEM))) ?_
    have hDB : MeasurableSet (D ∩ B) := hD.inter hB
    calc H (D ∩ (M ∩ B)) ≤ H (Bs ∩ (D ∩ B) ∩ M ∪ M \ Bs) := by
          refine measure_mono fun x hx ↦ ?_
          by_cases hx' : x ∈ Bs
          · exact Or.inl ⟨⟨hx', hx.1, hx.2.2⟩, hx.2.1⟩
          · exact Or.inr ⟨hx.2.1, hx'⟩
      _ ≤ H (Bs ∩ (D ∩ B) ∩ M) + H (M \ Bs) := measure_union_le _ _
      _ = ν (Bs ∩ (D ∩ B)) := by
          rw [hHZ, add_zero, hν, Measure.restrict_apply (hBs.inter hDB)]
      _ = ν (E ∩ (D ∩ B)) := Measure.measure_toMeasurable_inter_of_sFinite hDB E
      _ = H (E ∩ (D ∩ B)) := Measure.restrict_eq_self H fun x hx ↦ hEM hx.1
      _ = H (D ∩ (E ∩ B)) := by rw [inter_left_comm]
  rw [hrep B hB, hres]

private theorem lintegral_dilation_hausdorff :
    ∀ (N n : ℕ) (s : ℝ) (D : Set (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → ℝ≥0∞), 0 < s → ∫⁻ x in D, f x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) = ENNReal.ofReal s ^ n * ∫⁻ w in {w : EuclideanSpace ℝ (Fin N) | s • w ∈ D}, f (s • w) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
  intro N n s D f hs
  let σ : EuclideanSpace ℝ (Fin N) ≃ᵐ EuclideanSpace ℝ (Fin N) := MeasurableEquiv.smul₀ s hs.ne'
  have hmap : (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).map σ =
      ENNReal.ofReal s⁻¹ ^ n • (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
    ext E hE
    rw [Measure.map_apply σ.measurable hE, Measure.smul_apply, smul_eq_mul,
      show (σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) ⁻¹' E = s⁻¹ • E from Set.preimage_smul₀ hs.ne' E,
      Measure.euclideanHausdorffMeasure_smul₀ n (inv_ne_zero hs.ne'), ENNReal.smul_def,
      smul_eq_mul, ENNReal.coe_pow, ← enorm_eq_nnnorm, Real.enorm_eq_ofReal (inv_nonneg.2 hs.le)]
  have hH : (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) =
      ENNReal.ofReal s ^ n • (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).map σ := by
    rw [hmap, smul_smul, ← mul_pow, ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne',
      ENNReal.ofReal_one, one_pow, one_smul]
  conv_lhs => rw [hH]
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, MeasurableEquiv.restrict_map,
    lintegral_map_equiv]
  rfl

private theorem rescaled_measure_eq_lintegral :
    ∀ (N n : ℕ) (C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N)))) (M : Set (EuclideanSpace ℝ (Fin N))) (P : EuclideanSpace ℝ (Fin N) → Grassmannian n (EuclideanSpace ℝ (Fin N)) → Prop) (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞), (∀ A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))), MeasurableSet A → C.toMeasure A = ∫⁻ x in {x | x ∈ M ∧ ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), P x T ∧ (x, T) ∈ A}, g x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))) → ∀ s : ℝ, 0 < s → ∀ A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))), MeasurableSet A → (ENNReal.ofReal (s⁻¹ ^ n) • C.toMeasure.map (rescalePointMap (n := n) 0 s)) A = ∫⁻ w in {w : EuclideanSpace ℝ (Fin N) | s • w ∈ M ∧ ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), P (s • w) T ∧ (w, T) ∈ A}, g (s • w) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
  intro N n C M P g hrep s hs A hA
  have hΦ : Measurable (rescalePointMap (n := n) (0 : EuclideanSpace ℝ (Fin N)) s) := by
    unfold rescalePointMap; fun_prop
  have hconst : ENNReal.ofReal (s⁻¹ ^ n) * ENNReal.ofReal s ^ n = 1 := by
    rw [ENNReal.ofReal_pow (inv_nonneg.2 hs.le), ← mul_pow,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le), inv_mul_cancel₀ hs.ne', ENNReal.ofReal_one,
      one_pow]
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hΦ hA]
  rw [hrep _ (hΦ hA), lintegral_dilation_hausdorff N n s _ g hs,
    ← mul_assoc, hconst, one_mul]
  congr 2
  ext w
  simp only [mem_ofPred_eq, mem_preimage, rescalePointMap, sub_zero, inv_smul_smul₀ hs.ne']

private theorem carrier_dilation_null :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (M : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ), NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) → (∀ x ∈ M, 0 < θ x) → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → IntegrableOn θ (M ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))) → (∀ B : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet B → μ B = ∫⁻ x in M ∩ B, ENNReal.ofReal (θ x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))) → (∀ (s : ℝ) (A : Set (EuclideanSpace ℝ (Fin N))), 0 < s → μ (s • A) = ENNReal.ofReal s ^ n * μ A) → ∀ s : ℝ, 0 < s → (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) {w : EuclideanSpace ℝ (Fin N) | w ∈ M ∧ s • w ∉ M} = 0 ∧ (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) {w : EuclideanSpace ℝ (Fin N) | s • w ∈ M ∧ w ∉ M} = 0 := by
  intro N n μ M θ hM hθ hint hμ hhom s hs
  obtain ⟨M₀, hM₀M, hM₀, hM₀ae⟩ := hM.exists_measurable_subset_ae_eq
  have hdiff : (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (M \ M₀) = 0 := (ae_eq_set.1 hM₀ae).2
  have hμc : μ M₀ᶜ = 0 := by
    rw [hμ _ hM₀.compl, ← Set.sdiff_eq]
    exact setLIntegral_measure_zero _ _ hdiff
  have hnull : ∀ E : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet E → E ⊆ M₀ → μ E = 0 →
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) E = 0 := by
    intro E hE hEM₀ hμE
    have hEM : E ⊆ M := hEM₀.trans hM₀M
    have hk : ∀ k : ℕ, (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (E ∩ closedBall 0 k) = 0 := by
      intro k
      have hEk : MeasurableSet (E ∩ closedBall (0 : EuclideanSpace ℝ (Fin N)) k) :=
        hE.inter measurableSet_closedBall
      have h0 : ∫⁻ x in E ∩ closedBall (0 : EuclideanSpace ℝ (Fin N)) k, ENNReal.ofReal (θ x)
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) = 0 := by
        rw [← Set.inter_eq_right.2 (inter_subset_left.trans hEM), ← hμ _ hEk]
        exact measure_mono_null inter_subset_left hμE
      have hθk : AEMeasurable (fun x ↦ ENNReal.ofReal (θ x))
          ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (E ∩ closedBall 0 k)) :=
        ((hint _ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) k)).mono_set
          (inter_subset_inter_left _ hEM)).aemeasurable.ennreal_ofReal
      rw [lintegral_eq_zero_iff' hθk] at h0
      have hfalse : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (E ∩ closedBall 0 k),
          False := by
        filter_upwards [h0, ae_restrict_mem hEk] with x hx hxE
        exact absurd (ENNReal.ofReal_eq_zero.1 hx) (not_le.2 (hθ x (hEM hxE.1)))
      rwa [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hfalse
    refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hk)
    obtain ⟨k, hxk⟩ := exists_nat_ge ‖x‖
    exact mem_iUnion.2 ⟨k, hx, mem_closedBall_zero_iff.2 hxk⟩
  have hkey : ∀ t : ℝ, 0 < t →
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) {w : EuclideanSpace ℝ (Fin N) | w ∈ M ∧ t • w ∉ M} = 0 := by
    intro t ht
    have hEm : MeasurableSet (M₀ ∩ (fun w : EuclideanSpace ℝ (Fin N) ↦ t • w) ⁻¹' M₀ᶜ) :=
      hM₀.inter (hM₀.compl.preimage (measurable_const_smul t))
    have hμE : μ (M₀ ∩ (fun w : EuclideanSpace ℝ (Fin N) ↦ t • w) ⁻¹' M₀ᶜ) = 0 := by
      refine measure_mono_null inter_subset_right ?_
      rw [Set.preimage_smul₀ ht.ne', hhom _ _ (inv_pos.2 ht), hμc, mul_zero]
    refine measure_mono_null ?_ (measure_union_null hdiff (hnull _ hEm inter_subset_left hμE))
    rintro w ⟨hwM, hwt⟩
    by_cases hw : w ∈ M₀
    · exact Or.inr ⟨hw, fun h ↦ hwt (hM₀M h)⟩
    · exact Or.inl ⟨hwM, hw⟩
  refine ⟨hkey s hs, ?_⟩
  have hset : {w : EuclideanSpace ℝ (Fin N) | s • w ∈ M ∧ w ∉ M} =
      s⁻¹ • {y : EuclideanSpace ℝ (Fin N) | y ∈ M ∧ s⁻¹ • y ∉ M} := by
    ext w
    rw [Set.mem_inv_smul_set_iff₀ hs.ne']
    change s • w ∈ M ∧ w ∉ M ↔ s • w ∈ M ∧ s⁻¹ • s • w ∉ M
    rw [inv_smul_smul₀ hs.ne']
  rw [hset, Measure.euclideanHausdorffMeasure_smul₀ n (inv_ne_zero hs.ne'),
    hkey _ (inv_pos.2 hs), smul_zero]

private theorem setLIntegral_congr_off_null :
    ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (G D D' : Set (EuclideanSpace ℝ (Fin N))) (f g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞), NullMeasurableSet G μ → μ (D \ G) = 0 → μ (D' \ G) = 0 → (∀ x ∈ G, x ∈ D ↔ x ∈ D') → (∀ x ∈ G, f x = g x) → ∫⁻ x in D, f x ∂μ = ∫⁻ x in D', g x ∂μ := by
  intro N μ G D D' f g hG hD hD' hDD' hfg
  have hDeq : D =ᵐ[μ] D' := by
    refine ae_eq_set.2 ⟨measure_mono_null ?_ hD, measure_mono_null ?_ hD'⟩
    · rintro x ⟨hxD, hxD'⟩
      exact ⟨hxD, fun hxG ↦ hxD' ((hDD' x hxG).1 hxD)⟩
    · rintro x ⟨hxD', hxD⟩
      exact ⟨hxD', fun hxG ↦ hxD ((hDD' x hxG).2 hxD')⟩
  obtain ⟨Z, hZG, hZ, hZae⟩ := hG.exists_measurable_subset_ae_eq
  have hGZ : μ (G \ Z) = 0 := (ae_eq_set.1 hZae).2
  have hZc : μ.restrict D Zᶜ = 0 := by
    rw [Measure.restrict_apply hZ.compl]
    refine measure_mono_null ?_ (measure_union_null hD hGZ)
    rintro x ⟨hxZ, hxD⟩
    by_cases hxG : x ∈ G
    · exact Or.inr ⟨hxG, hxZ⟩
    · exact Or.inl ⟨hxD, hxG⟩
  have hfg_ae : f =ᵐ[μ.restrict D] g :=
    ae_iff.2 (measure_mono_null (fun x hx hxZ ↦ hx (hfg x (hZG hxZ))) hZc)
  exact (lintegral_congr_ae hfg_ae).trans (setLIntegral_congr hDeq)

private theorem plane_eq_of_setIntegral_eq :
    ∀ (N n : ℕ) (T T' : Grassmannian n (EuclideanSpace ℝ (Fin N))), (∀ g : C_c(EuclideanSpace ℝ (Fin N), ℝ), ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g y ∂μHE[n] = ∫ y in (T'.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g y ∂μHE[n]) → T' = T := by
  intro N n T T' h
  have : ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N)))).Regular :=
    regular_euclideanHausdorffMeasure_restrict_submodule T.finrank_eq
  have : ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T'.toSubmodule : Set (EuclideanSpace ℝ (Fin N)))).Regular :=
    regular_euclideanHausdorffMeasure_restrict_submodule T'.finrank_eq
  have hμ : (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T'.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) =
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) :=
    Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ (h g).symm
  have hplane : T'.toSubmodule = T.toSubmodule := by
    apply SetLike.coe_injective
    rw [← support_euclideanHausdorffMeasure_restrict_submodule T'.finrank_eq,
      ← support_euclideanHausdorffMeasure_restrict_submodule T.finrank_eq, hμ]
  exact Grassmannian.ext hplane

private theorem plane_measure_closedBall_and_ball :
    ∀ (N n : ℕ) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (r : ℝ), 0 < r → (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ((T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 r) = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n ∧ (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ((T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ ball 0 r) = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n := by
  intro N n T r hr
  let b : OrthonormalBasis (Fin n) ℝ T.toSubmodule :=
    (stdOrthonormalBasis ℝ T.toSubmodule).reindex (finCongr T.finrank_eq)
  let J : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    T.toSubmodule.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have hmeas : ∀ E : Set (EuclideanSpace ℝ (Fin n)),
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) (J '' E) = volume E := by
    intro E
    rw [J.isometry.euclideanHausdorffMeasure_image,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  have himage : ∀ A : Set ℝ,
      (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ {w | ‖w‖ ∈ A} = J '' {y | ‖y‖ ∈ A} := by
    intro A
    ext w
    constructor
    · rintro ⟨hw, hwA⟩
      refine ⟨b.repr ⟨w, hw⟩, ?_, ?_⟩
      · simpa using hwA
      · simp [J]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by simp [J], by simpa using hy⟩
  have hop : (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ ball 0 r = J '' ball 0 r := by
    simpa only [Set.mem_Iio, ← mem_ball_zero_iff, Set.ofPred_mem_eq] using himage (Set.Iio r)
  have hop_vol : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n := by
    rw [Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow hr.le, volume_ball_zero_one_eq_realUnitBallVolume, mul_comm]
  exact ⟨plane_measure_closedBall N n T r hr.le, by rw [hop, hmeas, hop_vol]⟩

private theorem stationary_density_identity_and_monotone :
    ∀ (N n : ℕ) (C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N)))), C.isStationary → ∀ y : EuclideanSpace ℝ (Fin N), (∃ θ : ℝ≥0∞, HasDimensionalDensityAt C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y θ ∧ ∀ ρ : ℝ, 0 < ρ → θ + (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n))⁻¹ * normalDefect C y (closedBall y ρ) = dimensionalDensityQuotient C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y ρ) ∧ MonotoneOn (dimensionalDensityQuotient C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y) (Ioi 0) := by
  intro N n C hC y
  have hlocal : ∀ k : ℕ, ∃ θ : ℝ≥0∞, HasDimensionalDensityAt C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y θ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < (k : ℝ) + 1 →
        θ + (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n))⁻¹ * normalDefect C y (closedBall y ρ) =
          dimensionalDensityQuotient C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y ρ := fun k ↦
    Monotonicity.stationary_monotonicity_identity N n univ C y ((k : ℝ) + 1) (by positivity)
      (subset_univ _) (fun X _ ↦ hC X)
  choose θ hθ hid using hlocal
  have hθk : ∀ k, θ k = θ 0 := fun k ↦ tendsto_nhds_unique (hθ k) (hθ 0)
  have hall : ∀ ρ : ℝ, 0 < ρ →
      θ 0 + (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n))⁻¹ * normalDefect C y (closedBall y ρ) =
        dimensionalDensityQuotient C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y ρ := by
    intro ρ hρ
    obtain ⟨k, hk⟩ := exists_nat_gt ρ
    rw [← hθk k]
    exact hid k ρ hρ (by linarith)
  refine ⟨⟨θ 0, hθ 0, hall⟩, ?_⟩
  intro ρ hρ ρ' hρ' hle
  rw [← hall ρ hρ, ← hall ρ' hρ']
  gcongr
  exact lintegral_mono_set (prod_mono (sdiff_subset_sdiff_left (closedBall_subset_closedBall hle))
    subset_rfl)

private theorem densityQuotient_le_of_cone_mass :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (a : ℝ≥0∞), (∀ y : EuclideanSpace ℝ (Fin N), MonotoneOn (dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y) (Ioi 0)) → (∀ ρ : ℝ, 0 < ρ → μ (closedBall 0 ρ) = a * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n) → ∀ (y : EuclideanSpace ℝ (Fin N)) (ρ : ℝ), 0 < ρ → dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y ρ ≤ a := by
  intro N n μ a hmono hball y ρ hρ
  have hω₀ : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 := (realUnitBallVolume_pos _).ne'
  have hω : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := (realUnitBallVolume_ne_top _ _)
  have hbound : ∀ ρ' : ℝ, ρ ≤ ρ' →
      dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y ρ ≤ a * ENNReal.ofReal ((1 + ‖y‖ / ρ') ^ n) := by
    intro ρ' hρρ'
    have hρ' : 0 < ρ' := hρ.trans_le hρρ'
    have hsub : closedBall y ρ' ⊆ closedBall 0 (ρ' + ‖y‖) :=
      closedBall_subset_closedBall' (by rw [dist_zero_right])
    have hmass : μ (closedBall y ρ') ≤ a * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal (ρ' + ‖y‖) ^ n :=
      (measure_mono hsub).trans_eq (hball _ (by positivity))
    calc dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y ρ ≤ dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y ρ' := hmono y hρ hρ' hρρ'
      _ ≤ a * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal (ρ' + ‖y‖) ^ n /
            (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ' ^ n) :=
          (densityQuotient_eq _ _ _ _).trans_le (ENNReal.div_le_div_right hmass _)
      _ = a * (ENNReal.ofReal (ρ' + ‖y‖) ^ n / ENNReal.ofReal ρ' ^ n) := by
        rw [mul_comm a, mul_assoc, ENNReal.mul_div_mul_left _ _ hω₀ hω, mul_div_assoc]
      _ = a * ENNReal.ofReal ((1 + ‖y‖ / ρ') ^ n) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hρ'.le,
          ← ENNReal.ofReal_div_of_pos (pow_pos hρ' n), ← div_pow, add_div, div_self hρ'.ne']
  have hlim : Tendsto (fun ρ' : ℝ ↦ a * ENNReal.ofReal ((1 + ‖y‖ / ρ') ^ n)) atTop (𝓝 a) := by
    have h : Tendsto (fun ρ' : ℝ ↦ (1 + ‖y‖ / ρ') ^ n) atTop (𝓝 ((1 + 0) ^ n)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).pow n
    rw [add_zero, one_pow] at h
    have h' := ENNReal.Tendsto.const_mul (a := a) (ENNReal.tendsto_ofReal h)
      (Or.inl (by rw [ENNReal.ofReal_one]; exact one_ne_zero))
    rwa [ENNReal.ofReal_one, mul_one] at h'
  exact ge_of_tendsto hlim ((eventually_ge_atTop ρ).mono hbound)

private theorem le_densityQuotient_of_mem_support :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (a : ℝ≥0∞), (∀ (y : EuclideanSpace ℝ (Fin N)) (ρ : ℝ), μ (closedBall y ρ) ≠ ∞) → (∀ y : EuclideanSpace ℝ (Fin N), MonotoneOn (dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y) (Ioi 0)) → (∀ᵐ y ∂μ, ∃ θ : ℝ≥0∞, HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y θ ∧ a ≤ θ) → ∀ y ∈ μ.support, ∀ ρ : ℝ, 0 < ρ → a ≤ dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y ρ := by
  intro N n μ a hfin hmono hae y hy ρ hρ
  have hω0 : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 :=
    (realUnitBallVolume_pos _).ne'
  have hωt : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := (realUnitBallVolume_ne_top _ _)
  have hc0 : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n ≠ 0 :=
    mul_ne_zero hω0 (pow_ne_zero _ (ENNReal.ofReal_pos.2 hρ).ne')
  have hct : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n ≠ ∞ :=
    ENNReal.mul_ne_top hωt (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hdens : ∀ (x : EuclideanSpace ℝ (Fin N)) (θ : ℝ≥0∞), HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x θ →
      θ ≤ dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x ρ := by
    intro x θ hx
    refine le_of_tendsto hx ?_
    filter_upwards [Ioo_mem_nhdsGT hρ] with s hs
    exact hmono x hs.1 hρ hs.2.le
  have hk : ∀ k : ℕ, a * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n) ≤
      μ (closedBall y (ρ + 1 / ((k : ℝ) + 1))) := by
    intro k
    have hr : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨z, hz, θ, hzθ, haθ⟩ : ∃ z ∈ ball y (1 / ((k : ℝ) + 1)), ∃ θ : ℝ≥0∞,
        HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ z θ ∧ a ≤ θ := by
      by_contra hcon
      have h0 : μ (ball y (1 / ((k : ℝ) + 1))) = 0 :=
        measure_mono_null (fun z hz hzθ ↦ hcon ⟨z, hz, hzθ⟩) (ae_iff.1 hae)
      exact ((Measure.mem_support_iff_forall y).1 hy _ (ball_mem_nhds y hr)).ne' h0
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct)]
    calc a ≤ θ := haθ
      _ ≤ dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ z ρ := hdens z θ hzθ
      _ ≤ μ (closedBall y (ρ + 1 / ((k : ℝ) + 1))) /
          (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n) :=
        (densityQuotient_eq _ _ _ _).trans_le (ENNReal.div_le_div_right (measure_mono
          (closedBall_subset_closedBall' (add_le_add le_rfl (mem_ball.1 hz).le))) _)
  have hinter : (⋂ k : ℕ, closedBall y (ρ + 1 / ((k : ℝ) + 1))) = closedBall y ρ := by
    ext z
    simp only [mem_iInter, mem_closedBall]
    refine ⟨fun h ↦ ?_, fun h k ↦ h.trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le)⟩
    by_contra hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hlt))
    linarith [h k]
  have htend : Tendsto (fun k : ℕ ↦ μ (closedBall y (ρ + 1 / ((k : ℝ) + 1)))) atTop
      (𝓝 (μ (closedBall y ρ))) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_closedBall.nullMeasurableSet)
      (fun i j hij ↦ closedBall_subset_closedBall
        (add_le_add le_rfl (Nat.one_div_le_one_div hij))) ⟨0, hfin _ _⟩
  rw [densityQuotient_eq]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct)).2 (ge_of_tendsto' htend hk)

private theorem sub_mem_plane_of_normalDefect_eq_zero :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (y : EuclideanSpace ℝ (Fin N)),
      (∀ ρ : ℝ, 0 < ρ → normalDefect V y (closedBall y ρ) = 0) →
      ∀ z ∈ V.toMeasure.support, z.1 - y ∈ z.2.toSubmodule := by
  intro N n U V y h z hz
  have hnp : ∀ (S : Grassmannian n (EuclideanSpace ℝ (Fin N))) (v : EuclideanSpace ℝ (Fin N)),
      S.normalProjection v = v - S.starProjection v := by
    intro S v
    simp [Grassmannian.normalProjection, Grassmannian.starProjection,
      Submodule.starProjection_orthogonal]
  have hw : Continuous (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
      (z.1 - y) - z.2.starProjection (z.1 - y)) := by
    have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
        z.2.starProjection (z.1 - y)) :=
      (Grassmannian.continuous_starProjection.comp continuous_snd).clm_apply
        (continuous_fst.sub continuous_const)
    exact (continuous_fst.sub continuous_const).sub h1
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
      ENNReal.ofReal ((‖z.2.normalProjection (z.1 - y)‖ ^ 2 / ‖z.1 - y‖ ^ 2) / ‖z.1 - y‖ ^ n)) := by
    have hw' : Continuous (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
        z.2.normalProjection (z.1 - y)) := by
      have heq : (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
          z.2.normalProjection (z.1 - y)) =
          fun z ↦ (z.1 - y) - z.2.starProjection (z.1 - y) := funext fun z ↦ hnp z.2 (z.1 - y)
      rw [heq]
      exact hw
    exact ENNReal.measurable_ofReal.comp (((hw'.norm.pow 2).measurable.div
      ((continuous_fst.sub continuous_const).norm.pow 2).measurable).div
        ((continuous_fst.sub continuous_const).norm.pow n).measurable)
  have hball : ∀ k : ℕ, ∀ᵐ z ∂V.toMeasure,
      z ∈ (closedBall y ((k : ℝ) + 1) \ {y}) ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) →
        (z.1 - y) - z.2.starProjection (z.1 - y) = 0 := by
    intro k
    have h1 := h ((k : ℝ) + 1) (by positivity)
    rw [normalDefect] at h1
    have h0 := (lintegral_eq_zero_iff hmeas).mp h1
    filter_upwards [(ae_restrict_iff' ((measurableSet_closedBall.diff
      (measurableSet_singleton y)).prod MeasurableSet.univ)).mp h0] with z hzero hzk
    have hzy : z.1 - y ≠ 0 := sub_ne_zero.2 hzk.1.2
    have hpos2 : 0 < ‖z.1 - y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hzy) _
    have hposn : 0 < ‖z.1 - y‖ ^ n := pow_pos (norm_pos_iff.mpr hzy) _
    have hle := ENNReal.ofReal_eq_zero.mp (hzero hzk)
    rw [div_le_iff₀ hposn, zero_mul, div_le_iff₀ hpos2, zero_mul, hnp] at hle
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm hle (sq_nonneg _)))
  have hae : ∀ᵐ z ∂V.toMeasure, (z.1 - y) - z.2.starProjection (z.1 - y) = 0 := by
    filter_upwards [ae_all_iff.mpr hball] with z hzero
    by_cases hzy : z.1 = y
    · rw [hzy, sub_self, map_zero, sub_zero]
    obtain ⟨k, hk⟩ := exists_nat_ge ‖z.1 - y‖
    refine hzero k ⟨⟨?_, hzy⟩, mem_univ _⟩
    rw [mem_closedBall, dist_eq_norm]
    linarith
  have hz0 : (z.1 - y) - z.2.starProjection (z.1 - y) = 0 :=
    Measure.support_subset_of_isClosed (isClosed_eq hw continuous_const) hae hz
  rw [sub_eq_zero] at hz0
  rw [hz0]
  exact z.2.toSubmodule.starProjection_apply_mem _

private theorem eq_smul_planeVarifoldMeasure_of_stationary_cone :
    ∀ (N n : ℕ) (C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N)))) (θ₀ : ℝ), 0 < θ₀ → C.isStationary → (∀ ρ : ℝ, 0 < ρ → C.weight (closedBall 0 ρ) = ENNReal.ofReal θ₀ * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n) → (∀ᵐ y ∂C.weight, ∃ θ : ℝ≥0∞, HasDimensionalDensityAt C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y θ ∧ ENNReal.ofReal θ₀ ≤ θ) → ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), C.toMeasure = ENNReal.ofReal θ₀ • Varifold.planeVarifoldMeasure T := by
  intro N n C θ₀ hθ₀ hC hball hae
  have hω0 : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 :=
    (realUnitBallVolume_pos _).ne'
  have hωt : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := (realUnitBallVolume_ne_top _ _)
  have ha0 : ENNReal.ofReal θ₀ ≠ 0 := (ENNReal.ofReal_pos.2 hθ₀).ne'
  have hMI := stationary_density_identity_and_monotone N n C hC
  have hmono : ∀ y, MonotoneOn (dimensionalDensityQuotient C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y) (Ioi 0) := fun y ↦ (hMI y).2
  have hle := densityQuotient_le_of_cone_mass N n C.weight (ENNReal.ofReal θ₀) hmono hball
  have hge := le_densityQuotient_of_mem_support N n C.weight (ENNReal.ofReal θ₀)
    (fun y ρ ↦ C.weight_finite_on_compact _ (isCompact_closedBall y ρ) (subset_univ _)) hmono hae
  have hdefect : ∀ y ∈ C.weight.support, ∀ ρ : ℝ, 0 < ρ →
      normalDefect C y (closedBall y ρ) = 0 := by
    intro y hy ρ hρ
    obtain ⟨θ, hθ, hid⟩ := (hMI y).1
    have hR : ∀ r : ℝ, 0 < r → dimensionalDensityQuotient C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y r = ENNReal.ofReal θ₀ := fun r hr ↦
      le_antisymm (hle y r hr) (hge y hy r hr)
    have hθa : θ = ENNReal.ofReal θ₀ := by
      refine tendsto_nhds_unique hθ (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hR r hr).symm
    have h := hid ρ hρ
    rw [hθa, hR ρ hρ, ← add_zero (ENNReal.ofReal θ₀), add_assoc, zero_add,
      ENNReal.add_right_inj ENNReal.ofReal_ne_top] at h
    exact (mul_eq_zero.1 h).resolve_left (ENNReal.inv_ne_zero.2 hωt)
  have h8 : ∀ y ∈ C.weight.support, ∀ z ∈ C.toMeasure.support, z.1 - y ∈ z.2.toSubmodule :=
    fun y hy ↦ sub_mem_plane_of_normalDefect_eq_zero N n univ C y (hdefect y hy)
  have h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ C.weight.support := by
    rw [Measure.mem_support_iff_forall]
    intro s hs
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
    refine lt_of_lt_of_le ?_ (measure_mono ((closedBall_subset_ball (half_lt_self hε)).trans hεs))
    rw [hball _ (half_pos hε)]
    exact pos_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero ha0 hω0)
      (pow_ne_zero _ (ENNReal.ofReal_pos.2 (half_pos hε)).ne'))
  obtain ⟨T, hT⟩ : ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), ((0 : EuclideanSpace ℝ (Fin N)), T) ∈ C.toMeasure.support := by
    have hc : IsClosed (Prod.fst '' C.toMeasure.support) :=
      isClosedMap_fst_of_compactSpace _ C.toMeasure.isClosed_support
    have hsub : C.weight.support ⊆ Prod.fst '' C.toMeasure.support := by
      refine Measure.support_subset_of_isClosed hc ?_
      change ∀ᵐ x ∂C.toMeasure.map Prod.fst, x ∈ Prod.fst '' C.toMeasure.support
      refine (ae_map_iff measurable_fst.aemeasurable hc.measurableSet).2 ?_
      filter_upwards [C.toMeasure.support_mem_ae] with z hz
      exact mem_image_of_mem Prod.fst hz
    obtain ⟨⟨x, S⟩, hS, hx⟩ := hsub h0
    obtain rfl : x = 0 := hx
    exact ⟨S, hS⟩
  have hspt : C.weight.support ⊆ (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) := by
    intro y hy
    have h : (0 : EuclideanSpace ℝ (Fin N)) - y ∈ T.toSubmodule := h8 y hy ((0 : EuclideanSpace ℝ (Fin N)), T) hT
    rw [zero_sub] at h
    simpa using T.toSubmodule.neg_mem h
  have hR : ∀ y ∈ C.weight.support, ∀ r : ℝ, 0 < r → C.weight (closedBall y r) =
      ENNReal.ofReal θ₀ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n) := by
    intro y hy r hr
    have h := le_antisymm (hle y r hr) (hge y hy r hr)
    rw [densityQuotient_eq] at h
    rw [← h, ENNReal.div_mul_cancel (mul_ne_zero hω0 (pow_ne_zero _ (ENNReal.ofReal_pos.2 hr).ne'))
      (ENNReal.mul_ne_top hωt (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
  set c : ℝ≥0 := θ₀.toNNReal with hc
  set HT : Measure (EuclideanSpace ℝ (Fin N)) :=
    (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) with hHT
  have : HT.Regular := regular_euclideanHausdorffMeasure_restrict_submodule T.finrank_eq
  have hcθ : ((c : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal θ₀ := rfl
  have hsmul : ∀ s : Set (EuclideanSpace ℝ (Fin N)), (c • HT) s = (c : ℝ≥0∞) * HT s := fun s ↦ rfl
  have hTm : MeasurableSet (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) :=
    T.toSubmodule.closed_of_finiteDimensional.measurableSet
  have hplaneBall : ∀ y ∈ (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), ∀ r : ℝ, 0 ≤ r →
      HT (closedBall y r) = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n := by
    intro y hy r hr
    have himg : (fun v ↦ y + v) '' ((T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 r) =
        (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall y r := by
      ext w
      constructor
      · rintro ⟨v, ⟨hvT, hvr⟩, rfl⟩
        refine ⟨T.toSubmodule.add_mem hy hvT, ?_⟩
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        rwa [mem_closedBall, dist_zero_right] at hvr
      · rintro ⟨hwT, hwr⟩
        refine ⟨w - y, ⟨T.toSubmodule.sub_mem hwT hy, ?_⟩, add_sub_cancel y w⟩
        rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
        exact hwr
    rw [hHT, Measure.restrict_apply measurableSet_closedBall, inter_comm, ← himg,
      (isometry_add_left y).euclideanHausdorffMeasure_image]
    exact plane_measure_closedBall N n T r hr
  have hball_eq : ∀ y ∈ C.weight.support, ∀ r : ℝ, 0 < r →
      C.weight (closedBall y r) = (c • HT) (closedBall y r) := by
    intro y hy r hr
    rw [hsmul, hcθ, hplaneBall y (hspt hy) r hr.le, hR y hy r hr]
  have : IsLocallyFiniteMeasure C.weight := ⟨fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
    (C.weight_finite_on_compact _ (isCompact_closedBall x 1) (subset_univ _)).lt_top⟩⟩
  have hle1 : ∀ s ⊆ C.weight.support, C.weight s ≤ (c • HT) s := by
    intro s hs
    refine (Besicovitch.vitaliFamily C.weight).measure_le_of_frequently_le (c • HT)
      Measure.AbsolutelyContinuous.rfl s fun x hx ↦ ?_
    refine Eventually.frequently ((Besicovitch.vitaliFamily C.weight).eventually_filterAt_iff.2
      ⟨1, one_pos, fun a ha _ ↦ ?_⟩)
    obtain ⟨r, hr, rfl⟩ := ha
    exact (hball_eq x (hs hx) r hr).le
  have hle2 : ∀ s ⊆ C.weight.support, (c • HT) s ≤ C.weight s := by
    intro s hs
    refine (Besicovitch.vitaliFamily (c • HT)).measure_le_of_frequently_le C.weight
      Measure.AbsolutelyContinuous.rfl s fun x hx ↦ ?_
    refine Eventually.frequently ((Besicovitch.vitaliFamily (c • HT)).eventually_filterAt_iff.2
      ⟨1, one_pos, fun a ha _ ↦ ?_⟩)
    obtain ⟨r, hr, rfl⟩ := ha
    exact (hball_eq x (hs hx) r hr).ge
  have hrep : ∀ A : Set (EuclideanSpace ℝ (Fin N)), C.weight A = (c • HT) (A ∩ C.weight.support) := by
    intro A
    rw [← measure_inter_conull (Measure.measure_compl_support (μ := C.weight))]
    exact le_antisymm (hle1 _ inter_subset_right) (hle2 _ inter_subset_right)
  have hTspt : (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ⊆ C.weight.support := by
    intro w hw
    by_contra hwS
    obtain ⟨δ, hδ, hδS⟩ := Metric.isOpen_iff.1 C.weight.isClosed_support.isOpen_compl w hwS
    have hR0 : 0 < ‖w‖ + δ := by positivity
    have hsub : closedBall w (δ / 2) ⊆ closedBall 0 (‖w‖ + δ) \ C.weight.support := by
      intro v hv
      refine ⟨?_, hδS (closedBall_subset_ball (half_lt_self hδ) hv)⟩
      rw [mem_closedBall, dist_zero_right]
      rw [mem_closedBall, dist_eq_norm] at hv
      linarith [norm_le_norm_add_norm_sub' v w]
    have hfin : (c • HT) (closedBall 0 (‖w‖ + δ)) ≠ ∞ := by
      rw [hsmul, hplaneBall 0 T.toSubmodule.zero_mem _ hR0.le]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.mul_ne_top hωt (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    have hpos : 0 < (c • HT) (closedBall w (δ / 2)) := by
      rw [hsmul, hplaneBall w hw _ (half_pos hδ).le, hcθ]
      exact pos_iff_ne_zero.2 (mul_ne_zero ha0 (mul_ne_zero hω0
        (pow_ne_zero _ (ENNReal.ofReal_pos.2 (half_pos hδ)).ne')))
    have heq : (c • HT) (closedBall 0 (‖w‖ + δ)) =
        (c • HT) (closedBall 0 (‖w‖ + δ) ∩ C.weight.support) := by
      rw [← hball_eq 0 h0 _ hR0, hrep]
    have hadd : (c • HT) (closedBall 0 (‖w‖ + δ) ∩ C.weight.support) +
        (c • HT) (closedBall w (δ / 2)) ≤ (c • HT) (closedBall 0 (‖w‖ + δ)) := by
      rw [← measure_union (Set.disjoint_left.2 fun v hv1 hv2 ↦ (hsub hv2).2 hv1.2)
        measurableSet_closedBall]
      exact measure_mono (union_subset inter_subset_left (hsub.trans sdiff_subset))
    rw [← heq] at hadd
    have hle0 := ENNReal.le_of_add_le_add_left hfin (hadd.trans_eq (add_zero _).symm)
    exact lt_irrefl _ (hpos.trans_le hle0)
  have hspT : C.weight.support = (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) := Subset.antisymm hspt hTspt
  have hweight : C.weight = c • HT := by
    ext A hA
    rw [hrep A, hspT, hsmul, hsmul, hHT, Measure.restrict_apply (hA.inter hTm),
      Measure.restrict_apply hA, inter_assoc, inter_self]
  have hfst : ∀ z ∈ C.toMeasure.support, z.1 ∈ C.weight.support := by
    intro z hz
    rw [Measure.mem_support_iff_forall] at hz ⊢
    intro s hs
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
    refine lt_of_lt_of_le ?_ (measure_mono hεs)
    rw [C.weight_apply isOpen_ball.measurableSet]
    exact hz _ (prod_mem_nhds (ball_mem_nhds _ hε) univ_mem)
  have hplane : ∀ z ∈ C.toMeasure.support, z.2 = T := by
    intro z hz
    have hz1 : z.1 ∈ (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) := hspt (hfst z hz)
    have hTz : T.toSubmodule ≤ z.2.toSubmodule := by
      intro v hv
      have hy : z.1 - v ∈ C.weight.support := hTspt (T.toSubmodule.sub_mem hz1 hv)
      have hmem := h8 (z.1 - v) hy z hz
      rwa [sub_sub_cancel] at hmem
    exact (Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hTz
      (T.finrank_eq.trans z.2.finrank_eq.symm))).symm
  refine ⟨T, Measure.ext fun A hA ↦ ?_⟩
  have hg : Measurable fun x : EuclideanSpace ℝ (Fin N) ↦ (x, T) := measurable_prodMk_right
  have hae2 : ∀ᵐ z ∂C.toMeasure, z.2 = T := by
    filter_upwards [C.toMeasure.support_mem_ae] with z hz
    exact hplane z hz
  have hAe : A =ᵐ[C.toMeasure] (((fun x : EuclideanSpace ℝ (Fin N) ↦ (x, T)) ⁻¹' A) ×ˢ
      (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) := by
    filter_upwards [hae2] with z hz
    obtain ⟨x, S⟩ := z
    dsimp only at hz
    subst hz
    apply propext
    simp
  rw [measure_congr hAe, ← C.weight_apply (hg hA), hweight, Measure.smul_apply, Measure.smul_apply,
    Varifold.planeVarifoldMeasure,
    Measure.map_apply hg hA, smul_eq_mul]
  rfl

private theorem ae_tendsto_measure_inter_div_of_finite_on_compacts :
    ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))), IsOpen U → μ Uᶜ = 0 → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K ≠ ∞) → ∀ A : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet A → ∀ᵐ x ∂μ, Tendsto (fun ρ : ℝ ↦ μ (A ∩ closedBall x ρ) / μ (closedBall x ρ)) (𝓝[>] 0) (𝓝 (A.indicator 1 x)) := by
  intro N U μ hU hUc hK A hA
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin N))
  let I : Set (EuclideanSpace ℝ (Fin N) × ℚ) := {i | i.1 ∈ D ∧ 0 < i.2 ∧ closedBall i.1 (i.2 : ℝ) ⊆ U}
  have hIc : I.Countable :=
    (hDc.prod (countable_univ (α := ℚ))).mono fun i hi ↦ mem_prod.2 ⟨hi.1, mem_univ _⟩
  have hball : ∀ᵐ x ∂μ, ∀ i ∈ I, x ∈ closedBall i.1 (i.2 : ℝ) →
      Tendsto (fun ρ : ℝ ↦ μ.restrict (closedBall i.1 (i.2 : ℝ)) (A ∩ closedBall x ρ) /
          μ.restrict (closedBall i.1 (i.2 : ℝ)) (closedBall x ρ))
        (𝓝[>] 0) (𝓝 (A.indicator 1 x)) := by
    refine (ae_ball_iff hIc).2 fun i hi ↦ ?_
    have : IsFiniteMeasure (μ.restrict (closedBall i.1 (i.2 : ℝ))) :=
      isFiniteMeasure_restrict.2 (hK _ (isCompact_closedBall _ _) hi.2.2)
    exact (ae_restrict_iff' measurableSet_closedBall).1
      (Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet _ hA)
  filter_upwards [hball, mem_ae_iff.2 hUc] with x hx hxU
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hxU
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (half_pos hε)
  obtain ⟨q, hqD, hqx⟩ := hDd.exists_mem_open isOpen_ball ⟨x, mem_ball_self hr0⟩
  have hxq : dist x q < r := by rw [dist_comm]; exact mem_ball.1 hqx
  have hi : (q, r) ∈ I := by
    have h1 : (r : ℝ) + dist q x < ε := by linarith [mem_ball.1 hqx]
    exact ⟨hqD, Rat.cast_pos.1 hr0, (closedBall_subset_ball' h1).trans hεU⟩
  refine (hx (q, r) hi (mem_closedBall.2 hxq.le)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hxq)] with ρ hρ
  have hsub : closedBall x ρ ⊆ closedBall q r := closedBall_subset_closedBall' (by linarith [hρ.2])
  rw [Measure.restrict_apply' measurableSet_closedBall,
    Measure.restrict_apply' measurableSet_closedBall, inter_assoc, inter_eq_left.2 hsub]

private theorem tendsto_measure_inter_div_pow_of_density :
    ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (θ : ℝ≥0∞) (A E : Set (EuclideanSpace ℝ (Fin N))), HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x θ → θ ≠ ∞ → Tendsto (fun ρ : ℝ ↦ μ (A ∩ closedBall x ρ) / μ (closedBall x ρ)) (𝓝[>] 0) (𝓝 0) → (∀ᵐ y ∂μ, y ∈ E → y ∈ A) → Tendsto (fun ρ : ℝ ↦ μ (closedBall x ρ ∩ E) / ENNReal.ofReal ρ ^ n) (𝓝[>] 0) (𝓝 0) := by
  intro N n μ x θ A E hθ hθ_ne hκ hAE
  have hω0 : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 := (realUnitBallVolume_pos _).ne'
  have hωtop : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := (realUnitBallVolume_ne_top _ _)
  have hf_eq : ∀ ρ : ℝ, μ (closedBall x ρ) / ENNReal.ofReal ρ ^ n =
      realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x ρ := fun ρ ↦ by
    rw [densityQuotient_eq, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hω0 hωtop]
  have hf : Tendsto (fun ρ : ℝ ↦ μ (closedBall x ρ) / ENNReal.ofReal ρ ^ n) (𝓝[>] 0)
      (𝓝 (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * θ)) := by
    simp_rw [hf_eq]
    exact ENNReal.Tendsto.const_mul hθ (Or.inr hωtop)
  have hωθ : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * θ ≠ ∞ := ENNReal.mul_ne_top hωtop hθ_ne
  have hprod : Tendsto (fun ρ : ℝ ↦ μ (A ∩ closedBall x ρ) / μ (closedBall x ρ) *
      (μ (closedBall x ρ) / ENNReal.ofReal ρ ^ n)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul hκ (Or.inr hωθ) hf (Or.inr ENNReal.zero_ne_top)
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), μ (closedBall x ρ) / ENNReal.ofReal ρ ^ n < ∞ :=
    hf.eventually (gt_mem_nhds hωθ.lt_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hev] with ρ hρ
  have hP : ENNReal.ofReal ρ ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hB : μ (closedBall x ρ) ≠ ∞ := fun h ↦ by
    rw [h, ENNReal.top_div_of_ne_top hP] at hρ
    exact lt_irrefl _ hρ
  have ha : μ (closedBall x ρ ∩ E) ≤ μ (A ∩ closedBall x ρ) :=
    measure_mono_ae (hAE.mono fun y hy hyBE ↦ ⟨hy hyBE.2, hyBE.1⟩)
  have hb : μ (A ∩ closedBall x ρ) ≤
      μ (A ∩ closedBall x ρ) / μ (closedBall x ρ) * μ (closedBall x ρ) := by
    by_cases h0 : μ (closedBall x ρ) = 0
    · rw [h0, mul_zero]
      exact (measure_mono inter_subset_right).trans h0.le
    · exact (ENNReal.div_mul_cancel h0 hB).ge
  calc μ (closedBall x ρ ∩ E) / ENNReal.ofReal ρ ^ n
      ≤ μ (A ∩ closedBall x ρ) / μ (closedBall x ρ) * μ (closedBall x ρ) /
          ENNReal.ofReal ρ ^ n := ENNReal.div_le_div_right (ha.trans hb) _
    _ = _ := mul_div_assoc _ _ _

private theorem ae_tendsto_low_density_mass :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U), V.hasLocallyBoundedFirstVariation → ∀ᵐ x ∂V.weight, ∀ θ₀ τ : ℝ, HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x (ENNReal.ofReal θ₀) → τ < θ₀ → Tendsto (fun ρ : ℝ ↦ V.weight {y | y ∈ closedBall x ρ ∧ ¬ ∃ θ : ℝ≥0∞, HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y θ ∧ ENNReal.ofReal τ ≤ θ} / ENNReal.ofReal ρ ^ n) (𝓝[>] 0) (𝓝 0) := by
  intro N n U V hV
  obtain ⟨Θ, hΘm, hΘ⟩ := Monotonicity.ae_exists_hasDensity N n U V hV
  have hUc : V.weight Uᶜ = 0 := by
    rw [V.weight_apply V.isOpen_domain.measurableSet.compl]
    exact V.supported
  have hLeb : ∀ᵐ x ∂V.weight, ∀ p : ℚ,
      Tendsto (fun ρ : ℝ ↦ V.weight ({y | Θ y < ENNReal.ofReal p} ∩ closedBall x ρ) /
          V.weight (closedBall x ρ))
        (𝓝[>] 0) (𝓝 ({y | Θ y < ENNReal.ofReal p}.indicator 1 x)) :=
    ae_all_iff.2 fun p ↦ ae_tendsto_measure_inter_div_of_finite_on_compacts N U V.weight V.isOpen_domain
      hUc V.weight_finite_on_compact _ (measurableSet_lt hΘm measurable_const)
  filter_upwards [hΘ, hLeb] with x hx hxL
  intro θ₀ τ hθ₀ hτ
  have heq : Θ x = ENNReal.ofReal θ₀ := tendsto_nhds_unique hx.2 hθ₀
  obtain ⟨p, hτp, hpθ⟩ := exists_rat_btwn hτ
  have hxA : x ∉ {y | Θ y < ENNReal.ofReal p} := by
    rw [Set.mem_ofPred_eq, not_lt, heq]
    exact ENNReal.ofReal_le_ofReal hpθ.le
  have hκ := hxL p
  rw [Set.indicator_of_notMem hxA] at hκ
  refine tendsto_measure_inter_div_pow_of_density N n V.weight x (ENNReal.ofReal θ₀)
    {y | Θ y < ENNReal.ofReal p}
    {y | ¬ ∃ θ : ℝ≥0∞, HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y θ ∧ ENNReal.ofReal τ ≤ θ}
    hθ₀ ENNReal.ofReal_ne_top hκ ?_
  filter_upwards [hΘ] with y hy hyE
  by_contra hyA
  exact hyE ⟨Θ y, hy.2, (ENNReal.ofReal_le_ofReal hτp.le).trans (not_lt.1 hyA)⟩

private theorem plane_cutoff_limits :
    ∀ (N n : ℕ) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))), Tendsto (fun k : ℕ ↦ ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), max 0 (1 - ((k : ℝ) + 1) * max 0 (‖y‖ - 1)) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))) atTop (𝓝 (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal) ∧ Tendsto (fun k : ℕ ↦ ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), min 1 (((k : ℝ) + 1) * max 0 (1 - ‖y‖)) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))) atTop (𝓝 (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal) := by
  intro N n T
  set μ : Measure (EuclideanSpace ℝ (Fin N)) :=
    (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) with hμ
  have hball : ∀ r : ℝ, 0 < r → μ (closedBall 0 r) = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n ∧
      μ (ball 0 r) = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n := by
    intro r hr
    obtain ⟨h₁, h₂⟩ := plane_measure_closedBall_and_ball N n T r hr
    rw [hμ, Measure.restrict_apply measurableSet_closedBall,
      Measure.restrict_apply measurableSet_ball, inter_comm, h₁, inter_comm, h₂]
    exact ⟨rfl, rfl⟩
  have hω : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := (realUnitBallVolume_ne_top _ _)
  have h₂ : μ (closedBall 0 2) ≠ ∞ := by
    rw [(hball 2 two_pos).1]
    exact ENNReal.mul_ne_top hω (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have h₁cl : μ (closedBall 0 1) = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
    rw [(hball 1 one_pos).1, ENNReal.ofReal_one, one_pow, mul_one]
  have h₁op : μ (ball 0 1) = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
    rw [(hball 1 one_pos).2, ENNReal.ofReal_one, one_pow, mul_one]
  have hg : Integrable ((closedBall (0 : EuclideanSpace ℝ (Fin N)) 2).indicator 1) μ :=
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (C := (1 : ℝ)) h₂)
  have hk : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) + 1 := fun k ↦ le_add_of_nonneg_left (Nat.cast_nonneg k)
  constructor
  · have key := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun (k : ℕ) (y : EuclideanSpace ℝ (Fin N)) ↦ max 0 (1 - ((k : ℝ) + 1) * max 0 (‖y‖ - 1)))
      (f := (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).indicator 1)
      ((closedBall (0 : EuclideanSpace ℝ (Fin N)) 2).indicator 1)
      (fun k ↦ by fun_prop) hg ?_ ?_
    · rwa [integral_indicator_one measurableSet_closedBall, Measure.real, h₁cl] at key
    · intro k
      refine Eventually.of_forall fun y ↦ ?_
      rcases le_or_gt ‖y‖ 2 with hy | hy
      · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hy), Pi.one_apply,
          Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one
          (sub_le_self _ (mul_nonneg (zero_le_one.trans (hk k)) (le_max_left _ _)))
      · rw [indicator_of_notMem (fun h ↦ hy.not_ge (mem_closedBall_zero_iff.1 h)),
          max_eq_right (by linarith : (0 : ℝ) ≤ ‖y‖ - 1),
          max_eq_left (by nlinarith [hk k] : 1 - ((k : ℝ) + 1) * (‖y‖ - 1) ≤ 0), norm_zero]
    · refine Eventually.of_forall fun y ↦ ?_
      rcases le_or_gt ‖y‖ 1 with hy | hy
      · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hy), Pi.one_apply]
        have h : ∀ k : ℕ, max 0 (1 - ((k : ℝ) + 1) * max 0 (‖y‖ - 1)) = 1 := fun k ↦ by
          rw [max_eq_left (by linarith : ‖y‖ - 1 ≤ 0), mul_zero, sub_zero,
            max_eq_right zero_le_one]
        exact tendsto_const_nhds.congr fun k ↦ (h k).symm
      · rw [indicator_of_notMem (fun h ↦ hy.not_ge (mem_closedBall_zero_iff.1 h))]
        have h₁ : 0 < ‖y‖ - 1 := sub_pos.2 hy
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / (‖y‖ - 1))
        rw [div_lt_iff₀ h₁] at hk₀
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eventually_ge_atTop k₀] with k hk'
        have h₃ : (k₀ : ℝ) ≤ k := Nat.cast_le.2 hk'
        rw [max_eq_right h₁.le]
        exact max_eq_left (by nlinarith)
  · have key := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun (k : ℕ) (y : EuclideanSpace ℝ (Fin N)) ↦ min 1 (((k : ℝ) + 1) * max 0 (1 - ‖y‖)))
      (f := (ball (0 : EuclideanSpace ℝ (Fin N)) 1).indicator 1)
      ((closedBall (0 : EuclideanSpace ℝ (Fin N)) 2).indicator 1)
      (fun k ↦ by fun_prop) hg ?_ ?_
    · rwa [integral_indicator_one measurableSet_ball, Measure.real, h₁op] at key
    · intro k
      refine Eventually.of_forall fun y ↦ ?_
      rcases le_or_gt ‖y‖ 2 with hy | hy
      · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hy), Pi.one_apply,
          Real.norm_of_nonneg
            (le_min zero_le_one (mul_nonneg (zero_le_one.trans (hk k)) (le_max_left _ _)))]
        exact min_le_left _ _
      · rw [indicator_of_notMem (fun h ↦ hy.not_ge (mem_closedBall_zero_iff.1 h)),
          max_eq_left (by linarith : 1 - ‖y‖ ≤ 0), mul_zero, min_eq_right zero_le_one, norm_zero]
    · refine Eventually.of_forall fun y ↦ ?_
      rcases lt_or_ge ‖y‖ 1 with hy | hy
      · rw [indicator_of_mem (mem_ball_zero_iff.2 hy), Pi.one_apply]
        have h₁ : 0 < 1 - ‖y‖ := sub_pos.2 hy
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / (1 - ‖y‖))
        rw [div_lt_iff₀ h₁] at hk₀
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eventually_ge_atTop k₀] with k hk'
        have h₃ : (k₀ : ℝ) ≤ k := Nat.cast_le.2 hk'
        rw [max_eq_right h₁.le]
        exact min_eq_left (by nlinarith)
      · rw [indicator_of_notMem (fun h ↦ hy.not_gt (mem_ball_zero_iff.1 h))]
        have h : ∀ k : ℕ, min 1 (((k : ℝ) + 1) * max 0 (1 - ‖y‖)) = 0 := fun k ↦ by
          rw [max_eq_left (by linarith : 1 - ‖y‖ ≤ 0), mul_zero, min_eq_right zero_le_one]
        exact tendsto_const_nhds.congr fun k ↦ (h k).symm

private theorem rescaled_cutoff_sandwich :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)) (r : ℝ) (k : ℕ), 0 < r → closedBall x (2 * r) ⊆ U → (∀ S, 0 ≤ β S) → (∫ z, min 1 (((k : ℝ) + 1) * max 0 (1 - ‖z.1‖)) * β z.2 ∂((ENNReal.ofReal (r⁻¹ ^ n) • V.toMeasure.map (rescalePointMap (n := n) x r)))) ≤ (∫ z in closedBall x r ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), β z.2 ∂V.toMeasure) / r ^ n ∧ (∫ z in closedBall x r ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), β z.2 ∂V.toMeasure) / r ^ n ≤ ∫ z, max 0 (1 - ((k : ℝ) + 1) * max 0 (‖z.1‖ - 1)) * β z.2 ∂((ENNReal.ofReal (r⁻¹ ^ n) • V.toMeasure.map (rescalePointMap (n := n) x r))) := by
  intro N n U V x β r k hr hU hβ
  set a : ℝ := (k : ℝ) + 1 with ha_def
  have ha : 1 ≤ a := by rw [ha_def]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  set B : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))) := closedBall x r ×ˢ univ
  set K : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))) := closedBall x (2 * r) ×ˢ univ
  have hKfin : V.toMeasure K ≠ ∞ := V.finite_on_compact _ (isCompact_closedBall x (2 * r)) hU
  have hBm : MeasurableSet B := measurableSet_closedBall.prod MeasurableSet.univ
  have hBK : B ⊆ K := prod_mono (closedBall_subset_closedBall (by linarith)) subset_rfl
  have hβb : ∀ S, ‖β S‖ ≤ ‖β‖ := β.norm_coe_le_norm
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ‖r⁻¹ • (z.1 - x)‖ = dist z.1 x / r := by
    intro z
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, dist_eq_norm, inv_mul_eq_div]
  have hB_iff : ∀ z, z ∈ B ↔ ‖r⁻¹ • (z.1 - x)‖ ≤ 1 := by
    intro z
    rw [hnorm, div_le_one hr]
    simp only [B, mem_prod, mem_closedBall, mem_univ, and_true]
  have hK_out : ∀ z, z ∉ K → 2 < ‖r⁻¹ • (z.1 - x)‖ := by
    intro z hz
    rw [hnorm, lt_div_iff₀ hr]
    simp only [K, mem_prod, mem_closedBall, mem_univ, and_true, not_le] at hz
    exact hz
  have hcv : ∀ g : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) → ℝ, Continuous g →
      ∫ z, g z ∂((ENNReal.ofReal (r⁻¹ ^ n) • V.toMeasure.map (rescalePointMap (n := n) x r))) = r⁻¹ ^ n * ∫ z, g (r⁻¹ • (z.1 - x), z.2) ∂V.toMeasure := by
    intro g hg
    have hΦ : Continuous (rescalePointMap (n := n) x r) := by
      unfold rescalePointMap; fun_prop
    rw [integral_smul_measure,
      integral_map hΦ.measurable.aemeasurable hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.2 hr.le) n), smul_eq_mul]
    rfl
  have hmid : (∫ z in B, β z.2 ∂V.toMeasure) / r ^ n =
      r⁻¹ ^ n * ∫ z, B.indicator (fun z ↦ β z.2) z ∂V.toMeasure := by
    rw [integral_indicator hBm, inv_pow, div_eq_inv_mul]
  have hint : ∀ h : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) → ℝ, AEStronglyMeasurable h V.toMeasure →
      (∀ z, ‖h z‖ ≤ ‖β‖) → (∀ z, z ∉ K → h z = 0) → Integrable h V.toMeasure := fun h hm hb h0 ↦
    (Measure.integrableOn_of_bounded hKfin hm (ae_of_all _ hb)).integrable_of_forall_notMem_eq_zero
      h0
  have hm_int : Integrable
      (fun z ↦ min 1 (a * max 0 (1 - ‖r⁻¹ • (z.1 - x)‖)) * β z.2) V.toMeasure := by
    refine hint _ (Continuous.aestronglyMeasurable (by fun_prop)) (fun z ↦ ?_) (fun z hz ↦ ?_)
    · have h0 : 0 ≤ min 1 (a * max 0 (1 - ‖r⁻¹ • (z.1 - x)‖)) :=
        le_min zero_le_one (mul_nonneg (by linarith) (le_max_left _ _))
      calc ‖min 1 (a * max 0 (1 - ‖r⁻¹ • (z.1 - x)‖)) * β z.2‖
          = min 1 (a * max 0 (1 - ‖r⁻¹ • (z.1 - x)‖)) * ‖β z.2‖ := by
            rw [norm_mul, Real.norm_of_nonneg h0]
        _ ≤ 1 * ‖β‖ := mul_le_mul (min_le_left _ _) (hβb _) (norm_nonneg _) zero_le_one
        _ = ‖β‖ := one_mul _
    · have h2 := hK_out z hz
      have : max 0 (1 - ‖r⁻¹ • (z.1 - x)‖) = 0 := max_eq_left (by linarith)
      simp [this]
  have hp_int : Integrable
      (fun z ↦ max 0 (1 - a * max 0 (‖r⁻¹ • (z.1 - x)‖ - 1)) * β z.2) V.toMeasure := by
    refine hint _ (Continuous.aestronglyMeasurable (by fun_prop)) (fun z ↦ ?_) (fun z hz ↦ ?_)
    · have h0 : 0 ≤ max 0 (1 - a * max 0 (‖r⁻¹ • (z.1 - x)‖ - 1)) := le_max_left _ _
      have h1 : max 0 (1 - a * max 0 (‖r⁻¹ • (z.1 - x)‖ - 1)) ≤ 1 :=
        max_le zero_le_one (by nlinarith [le_max_left (0 : ℝ) (‖r⁻¹ • (z.1 - x)‖ - 1)])
      calc ‖max 0 (1 - a * max 0 (‖r⁻¹ • (z.1 - x)‖ - 1)) * β z.2‖
          = max 0 (1 - a * max 0 (‖r⁻¹ • (z.1 - x)‖ - 1)) * ‖β z.2‖ := by
            rw [norm_mul, Real.norm_of_nonneg h0]
        _ ≤ 1 * ‖β‖ := mul_le_mul h1 (hβb _) (norm_nonneg _) zero_le_one
        _ = ‖β‖ := one_mul _
    · have h2 := hK_out z hz
      have h3 : max 0 (‖r⁻¹ • (z.1 - x)‖ - 1) = ‖r⁻¹ • (z.1 - x)‖ - 1 := max_eq_right (by linarith)
      have : max 0 (1 - a * max 0 (‖r⁻¹ • (z.1 - x)‖ - 1)) = 0 :=
        max_eq_left (by rw [h3]; nlinarith)
      simp [this]
  have hB_int : Integrable (B.indicator (fun z ↦ β z.2)) V.toMeasure := by
    refine hint _ ((Continuous.aestronglyMeasurable (by fun_prop)).indicator hBm)
      (fun z ↦ (norm_indicator_le_norm_self _ _).trans (hβb _)) (fun z hz ↦ ?_)
    exact indicator_of_notMem (fun h ↦ hz (hBK h)) _
  have hlow : ∀ z, min 1 (a * max 0 (1 - ‖r⁻¹ • (z.1 - x)‖)) * β z.2 ≤
      B.indicator (fun z ↦ β z.2) z := by
    intro z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      exact mul_le_of_le_one_left (hβ _) (min_le_left _ _)
    · rw [indicator_of_notMem hz]
      have h1 : 1 < ‖r⁻¹ • (z.1 - x)‖ := lt_of_not_ge fun h ↦ hz ((hB_iff z).2 h)
      have : max 0 (1 - ‖r⁻¹ • (z.1 - x)‖) = 0 := max_eq_left (by linarith)
      simp [this]
  have hup : ∀ z, B.indicator (fun z ↦ β z.2) z ≤
      max 0 (1 - a * max 0 (‖r⁻¹ • (z.1 - x)‖ - 1)) * β z.2 := by
    intro z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      have h1 := (hB_iff z).1 hz
      have : max 0 (‖r⁻¹ • (z.1 - x)‖ - 1) = 0 := max_eq_left (by linarith)
      simp [this]
    · rw [indicator_of_notMem hz]
      exact mul_nonneg (le_max_left _ _) (hβ _)
  have hlow_eq : ∫ z, min 1 (a * max 0 (1 - ‖z.1‖)) * β z.2 ∂((ENNReal.ofReal (r⁻¹ ^ n) • V.toMeasure.map (rescalePointMap (n := n) x r))) =
      r⁻¹ ^ n * ∫ z, min 1 (a * max 0 (1 - ‖r⁻¹ • (z.1 - x)‖)) * β z.2 ∂V.toMeasure :=
    hcv (fun z ↦ min 1 (a * max 0 (1 - ‖z.1‖)) * β z.2) (by fun_prop)
  have hup_eq : ∫ z, max 0 (1 - a * max 0 (‖z.1‖ - 1)) * β z.2 ∂((ENNReal.ofReal (r⁻¹ ^ n) • V.toMeasure.map (rescalePointMap (n := n) x r))) =
      r⁻¹ ^ n * ∫ z, max 0 (1 - a * max 0 (‖r⁻¹ • (z.1 - x)‖ - 1)) * β z.2 ∂V.toMeasure :=
    hcv (fun z ↦ max 0 (1 - a * max 0 (‖z.1‖ - 1)) * β z.2) (by fun_prop)
  have hc : 0 ≤ r⁻¹ ^ n := pow_nonneg (inv_nonneg.2 hr.le) n
  rw [hlow_eq, hup_eq, hmid]
  exact ⟨mul_le_mul_of_nonneg_left (integral_mono hm_int hB_int hlow) hc,
    mul_le_mul_of_nonneg_left (integral_mono hB_int hp_int hup) hc⟩

private theorem tendsto_of_cutoff_squeeze :
    ∀ {ι : Type} (l : Filter ι) (m : ι → ℝ) (a b : ℕ → ι → ℝ) (A B : ℕ → ℝ) (L : ℝ), (∀ k, ∀ᶠ i in l, a k i ≤ m i ∧ m i ≤ b k i) → (∀ k, Tendsto (a k) l (𝓝 (A k))) → (∀ k, Tendsto (b k) l (𝓝 (B k))) → Tendsto A atTop (𝓝 L) → Tendsto B atTop (𝓝 L) → Tendsto m l (𝓝 L) := by
  intro ι l m a b A B L hab ha hb hA hB
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨k, hAk, hBk⟩ :=
    ((Metric.tendsto_nhds.1 hA _ hε2).and (Metric.tendsto_nhds.1 hB _ hε2)).exists
  filter_upwards [hab k, Metric.tendsto_nhds.1 (ha k) _ hε2, Metric.tendsto_nhds.1 (hb k) _ hε2]
    with i hi hai hbi
  rw [Real.dist_eq, abs_lt] at hAk hBk hai hbi ⊢
  constructor <;> linarith [hi.1, hi.2, hAk.1, hAk.2, hBk.1, hBk.2, hai.1, hai.2, hbi.1, hbi.2]

private theorem tendsto_nonneg_rescaled_ball_average :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ) {ι : Type} (l : Filter ι) (t : ι → ℝ), x ∈ U → Tendsto t l (𝓝[>] 0) → (∀ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), Tendsto (fun i ↦ ∫ z, f z ∂((ENNReal.ofReal ((t i)⁻¹ ^ n) • V.toMeasure.map (rescalePointMap (n := n) x (t i))))) l (𝓝 (θ * ∫ z, f z ∂(Varifold.planeVarifoldMeasure T)))) → ∀ β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), (∀ S, 0 ≤ β S) → Tendsto (fun i ↦ (∫ z in closedBall x (t i) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), β z.2 ∂V.toMeasure) / t i ^ n) l (𝓝 (θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * β T)) := by
  intro N n U V x T θ ι l t hx ht hconv β hβ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 V.isOpen_domain x hx
  have hgood : ∀ᶠ i in l, 0 < t i ∧ closedBall x (2 * t i) ⊆ U := by
    filter_upwards [ht.eventually_mem (Ioo_mem_nhdsGT (half_pos hε))] with i hi
    exact ⟨hi.1, (closedBall_subset_ball (by linarith [hi.2])).trans hball⟩
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) :=
    (isCompact_closedBall 0 2).prod isCompact_univ
  have hK_out : ∀ z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)),
      z ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) 2 ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) → 2 < ‖z.1‖ := by
    intro z hz
    simpa using hz
  have hlow : ∀ k : ℕ, Tendsto (fun i ↦ ∫ z, min 1 (((k : ℝ) + 1) * max 0 (1 - ‖z.1‖)) * β z.2
      ∂((ENNReal.ofReal ((t i)⁻¹ ^ n) • V.toMeasure.map (rescalePointMap (n := n) x (t i))))) l
      (𝓝 (θ * ∫ z, min 1 (((k : ℝ) + 1) * max 0 (1 - ‖z.1‖)) * β z.2
        ∂(Varifold.planeVarifoldMeasure T))) := by
    intro k
    have hcs : HasCompactSupport fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
        min 1 (((k : ℝ) + 1) * max 0 (1 - ‖z.1‖)) * β z.2 := by
      refine HasCompactSupport.intro hK fun z hz ↦ ?_
      have : max 0 (1 - ‖z.1‖) = 0 := max_eq_left (by linarith [hK_out z hz])
      simp [this]
    exact hconv ⟨⟨_, by fun_prop⟩, hcs⟩
  have hupp : ∀ k : ℕ, Tendsto (fun i ↦ ∫ z, max 0 (1 - ((k : ℝ) + 1) * max 0 (‖z.1‖ - 1)) * β z.2
      ∂((ENNReal.ofReal ((t i)⁻¹ ^ n) • V.toMeasure.map (rescalePointMap (n := n) x (t i))))) l
      (𝓝 (θ * ∫ z, max 0 (1 - ((k : ℝ) + 1) * max 0 (‖z.1‖ - 1)) * β z.2
        ∂(Varifold.planeVarifoldMeasure T))) := by
    intro k
    have hcs : HasCompactSupport fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
        max 0 (1 - ((k : ℝ) + 1) * max 0 (‖z.1‖ - 1)) * β z.2 := by
      refine HasCompactSupport.intro hK fun z hz ↦ ?_
      have h2 := hK_out z hz
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have h3 : max 0 (‖z.1‖ - 1) = ‖z.1‖ - 1 := max_eq_right (by linarith)
      have : max 0 (1 - ((k : ℝ) + 1) * max 0 (‖z.1‖ - 1)) = 0 :=
        max_eq_left (by rw [h3]; nlinarith)
      simp [this]
    exact hconv ⟨⟨_, by fun_prop⟩, hcs⟩
  have hplane : ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, Continuous φ →
      ∫ z, φ z.1 * β z.2 ∂(Varifold.planeVarifoldMeasure T) =
        (∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), φ y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))) * β T := by
    intro φ hφ
    rw [Varifold.planeVarifoldMeasure,
      integral_map (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin N) ↦ (y, T)).aemeasurable
        (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦
          φ z.1 * β z.2).aestronglyMeasurable]
    exact integral_mul_const (β T) φ
  obtain ⟨hcp, hcm⟩ := plane_cutoff_limits N n T
  refine tendsto_of_cutoff_squeeze l _
    (fun k i ↦ ∫ z, min 1 (((k : ℝ) + 1) * max 0 (1 - ‖z.1‖)) * β z.2 ∂((ENNReal.ofReal ((t i)⁻¹ ^ n) • V.toMeasure.map (rescalePointMap (n := n) x (t i)))))
    (fun k i ↦ ∫ z, max 0 (1 - ((k : ℝ) + 1) * max 0 (‖z.1‖ - 1)) * β z.2
      ∂((ENNReal.ofReal ((t i)⁻¹ ^ n) • V.toMeasure.map (rescalePointMap (n := n) x (t i)))))
    (fun k ↦ θ * ∫ z, min 1 (((k : ℝ) + 1) * max 0 (1 - ‖z.1‖)) * β z.2 ∂(Varifold.planeVarifoldMeasure T))
    (fun k ↦ θ * ∫ z, max 0 (1 - ((k : ℝ) + 1) * max 0 (‖z.1‖ - 1)) * β z.2
      ∂(Varifold.planeVarifoldMeasure T))
    _ (fun k ↦ ?_) hlow hupp ?_ ?_
  · filter_upwards [hgood] with i hi
    exact rescaled_cutoff_sandwich N n U V x β (t i) k hi.1 hi.2 hβ
  · rw [mul_assoc]
    refine ((hcm.mul_const (β T)).const_mul θ).congr fun k ↦ ?_
    rw [hplane (fun y ↦ min 1 (((k : ℝ) + 1) * max 0 (1 - ‖y‖))) (by fun_prop)]
  · rw [mul_assoc]
    refine ((hcp.mul_const (β T)).const_mul θ).congr fun k ↦ ?_
    rw [hplane (fun y ↦ max 0 (1 - ((k : ℝ) + 1) * max 0 (‖y‖ - 1))) (by fun_prop)]

private theorem flat_blowup_ball_limits :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ) {ι : Type} (l : Filter ι) (t : ι → ℝ), x ∈ U → Tendsto t l (𝓝[>] 0) → (∀ f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), Tendsto (fun i ↦ ∫ z, f z ∂((ENNReal.ofReal ((t i)⁻¹ ^ n) • V.toMeasure.map (rescalePointMap (n := n) x (t i))))) l (𝓝 (θ * ∫ z, f z ∂(Varifold.planeVarifoldMeasure T)))) → (∀ β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), Tendsto (fun i ↦ (∫ z in closedBall x (t i) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), β z.2 ∂V.toMeasure) / t i ^ n) l (𝓝 (θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * β T))) ∧ Tendsto (fun i ↦ (V.weight (closedBall x (t i))).toReal / t i ^ n) l (𝓝 (θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal)) := by
  intro N n U V x T θ ι l t hx ht hconv
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 V.isOpen_domain x hx
  have hfin : ∀ᶠ i in l,
      V.toMeasure (closedBall x (t i) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) ≠ ∞ := by
    filter_upwards [ht (Ioo_mem_nhdsGT (half_pos hε))] with i hi
    exact V.finite_on_compact _ (isCompact_closedBall x (t i))
      ((closedBall_subset_ball (by linarith [hi.2])).trans hεU)
  have hnn := tendsto_nonneg_rescaled_ball_average N n U V x T θ l t hx ht hconv
  have hβ : ∀ β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), Tendsto (fun i ↦ (∫ z in closedBall x (t i) ×ˢ
      (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), β z.2 ∂V.toMeasure) / t i ^ n) l
      (𝓝 (θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * β T)) := by
    intro β
    have hpos : ∀ S, 0 ≤ (β + ContinuousMap.const _ ‖β‖ : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)) S := fun S ↦ by
      have hS := β.norm_coe_le_norm S
      rw [Real.norm_eq_abs] at hS
      rw [ContinuousMap.add_apply, ContinuousMap.const_apply]
      linarith [neg_abs_le (β S)]
    have hlim := (hnn _ hpos).sub (hnn (ContinuousMap.const _ ‖β‖) fun _ ↦ norm_nonneg β)
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, mul_add,
      add_sub_cancel_right] at hlim
    refine hlim.congr' ?_
    filter_upwards [hfin] with i hi
    have hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ β z.2)
        (closedBall x (t i) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))) V.toMeasure :=
      Measure.integrableOn_of_bounded hi (β.continuous.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun z ↦ β.norm_coe_le_norm z.2)
    rw [integral_add hint (integrableOn_const hi), add_div, add_sub_cancel_right]
  refine ⟨hβ, ?_⟩
  have h1 := hβ (ContinuousMap.const _ 1)
  simp only [ContinuousMap.const_apply, mul_one] at h1
  refine h1.congr fun i ↦ ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    V.weight_apply measurableSet_closedBall]

private theorem exists_hasTangentPlane_of_unique_varifold_tangent :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (θ₀ : ℝ)
      (ν : Measure (Grassmannian n (EuclideanSpace ℝ (Fin N)))), x ∈ U → 0 < θ₀ →
      (∀ (t : ℕ → ℝ) (ht : ∀ j, 0 < t j), Tendsto t atTop (𝓝 0) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N))),
          vagueConverges (fun j ↦ V.rescaledMeasure x (t (φ j)) (ht (φ j))) C.toMeasure) →
      (∀ C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N))), isVarifoldTangent V x C →
        ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), C.toMeasure = ENNReal.ofReal θ₀ • Varifold.planeVarifoldMeasure T) →
      (∀ β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), Tendsto (fun ρ : ℝ ↦
        (∫ z in closedBall x ρ ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), β z.2 ∂V.toMeasure) /
          (V.weight (closedBall x ρ)).toReal) (𝓝[>] 0) (𝓝 (∫ S, β S ∂ν))) →
      ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), V.hasTangentPlane x T θ₀ := by
  intro N n U V x θ₀ ν hx hθ hsub htan hβ
  have hsmul : ∀ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ)),
      ∫ z, f z ∂(ENNReal.ofReal θ₀ • Varifold.planeVarifoldMeasure T) =
        θ₀ * ∫ z, f z ∂(Varifold.planeVarifoldMeasure T) := fun T f ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hθ.le, smul_eq_mul]
  have hω : 0 < (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal := by
    exact ENNReal.toReal_pos (realUnitBallVolume_pos _).ne' (realUnitBallVolume_ne_top _ _)
  have hident : ∀ C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N))), isVarifoldTangent V x C →
      ∀ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), C.toMeasure = ENNReal.ofReal θ₀ • Varifold.planeVarifoldMeasure T →
      ∀ β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ), ∫ S, β S ∂ν = β T := by
    rintro C ⟨s, hs0, hs, hconv⟩ T hC β
    have hs' : Tendsto s atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hs, Eventually.of_forall hs0⟩
    obtain ⟨hball, hweight⟩ :=
      flat_blowup_ball_limits N n U V x T θ₀ atTop s hx hs' fun f ↦ by
        have h := hconv f
        rwa [hC, hsmul] at h
    have hθω : θ₀ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal ≠ 0 := (mul_pos hθ hω).ne'
    have hlim := (hball β).div hweight hθω
    rw [mul_div_cancel_left₀ (β T) hθω] at hlim
    refine tendsto_nhds_unique ((hβ β).comp hs') (hlim.congr fun j ↦ ?_)
    simp only [Pi.div_apply, Function.comp_apply]
    exact div_div_div_cancel_right₀ (pow_ne_zero n (hs0 j).ne') _ _
  obtain ⟨φ₀, hφ₀, C₀, hC₀⟩ := hsub (fun j ↦ 1 / ((j : ℝ) + 1))
    (fun j ↦ Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat
  have hC₀tan : isVarifoldTangent V x C₀ :=
    ⟨fun j ↦ 1 / ((φ₀ j : ℝ) + 1), fun j ↦ Nat.one_div_pos_of_nat,
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ₀.tendsto_atTop, hC₀⟩
  obtain ⟨T₀, hT₀⟩ := htan C₀ hC₀tan
  have huniq : ∀ C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N))), isVarifoldTangent V x C →
      C.toMeasure = ENNReal.ofReal θ₀ • Varifold.planeVarifoldMeasure T₀ := by
    intro C hC
    obtain ⟨T, hT⟩ := htan C hC
    suffices T = T₀ by rw [hT, this]
    let β : C(Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ) :=
      ⟨fun S ↦ dist S T₀, continuous_id.dist continuous_const⟩
    have hTT : dist T T₀ = dist T₀ T₀ := (hident C hC T hT β).symm.trans (hident C₀ hC₀tan T₀ hT₀ β)
    exact dist_eq_zero.1 (hTT.trans (dist_self T₀))
  refine ⟨T₀, hasTangentPlane_iff.2 ⟨hx, hθ, fun f ↦ tendsto_of_subseq_tendsto fun u hu ↦ ?_⟩⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hu.eventually eventually_mem_nhdsWithin)
  have hu0 : Tendsto (fun j ↦ u (j + J)) atTop (𝓝 0) :=
    (tendsto_nhds_of_tendsto_nhdsWithin hu).comp (tendsto_add_atTop_nat J)
  obtain ⟨φ, hφ, C, hC⟩ := hsub (fun j ↦ u (j + J)) (fun j ↦ hJ (j + J) (Nat.le_add_left J j)) hu0
  have hCtan : isVarifoldTangent V x C :=
    ⟨fun j ↦ u (φ j + J), fun j ↦ hJ (φ j + J) (Nat.le_add_left J (φ j)),
      hu0.comp hφ.tendsto_atTop, hC⟩
  refine ⟨fun j ↦ φ j + J, ?_⟩
  have hf := hC f
  rwa [huniq C hCtan, hsmul] at hf

theorem isRectifiable_and_ae_hasTangentPlane_of_density_pos :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U), n ≤ N →
      V.hasLocallyBoundedFirstVariation →
      (∀ᵐ x ∂V.weight, ∃ θ : ℝ≥0∞,
        HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x θ ∧
          0 < θ) →
      V.isRectifiable ∧ ∀ᵐ x ∂V.weight, ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ),
        V.hasTangentPlane x T θ := by
  intro N n U V hnN hV hpos
  obtain ⟨η, hη, -⟩ := exists_plane_disintegration N n U V
  obtain ⟨Θ, -, hΘ⟩ := Monotonicity.ae_exists_hasDensity N n U V hV
  have hU : ∀ᵐ x ∂V.weight, x ∈ U := by
    rw [ae_iff]
    change V.weight Uᶜ = 0
    rw [V.weight_apply V.isOpen_domain.measurableSet.compl]
    exact V.supported
  have hω0 : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 := by
    exact (realUnitBallVolume_pos _).ne'
  have hωtop : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := (realUnitBallVolume_ne_top _ _)
  have htan : ∀ᵐ x ∂V.weight, ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ := by
    filter_upwards [hη, hΘ, V.firstVariationDensity_ne_top_ae (V.domainTotalVariationMeasure hV),
      V.ae_tendsto_firstVariationDensity (V.domainTotalVariationMeasure hV), hU,
      ae_tendsto_low_density_mass N n U V hV, hpos]
      with x hηx hΘx hFx1 hFx2 hxU hdec hpx
    obtain ⟨θ, hθ, hθpos⟩ := hpx
    have hθtop : θ ≠ ∞ := by
      rw [tendsto_nhds_unique hθ hΘx.2]
      exact hΘx.1
    obtain ⟨θ₀, hθ₀, rfl⟩ : ∃ θ₀ : ℝ, 0 < θ₀ ∧ ENNReal.ofReal θ₀ = θ :=
      ⟨θ.toReal, ENNReal.toReal_pos hθpos.ne' hθtop, ENNReal.ofReal_toReal hθtop⟩
    obtain ⟨Λ, hΛ, hev⟩ : ∃ Λ : ℝ≥0∞, Λ ≠ ∞ ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        V.totalVariationMeasure hV (closedBall x ρ) ≤ Λ * V.weight (closedBall x ρ) := by
      have hΛ : V.firstVariationDensity (V.totalVariationMeasure hV) x + 1 ≠ ∞ :=
        ENNReal.add_ne_top.2 ⟨hFx1, ENNReal.one_ne_top⟩
      refine ⟨_, hΛ, ?_⟩
      filter_upwards [hFx2.eventually (gt_mem_nhds (ENNReal.lt_add_right hFx1 one_ne_zero))]
        with ρ hρ
      exact (ENNReal.div_le_iff_le_mul (Or.inr hΛ) (Or.inr (by positivity))).1 hρ.le
    have h51 : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal ρ * V.totalVariationMeasure hV (closedBall x ρ) /
        ENNReal.ofReal ρ ^ n) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal ρ) (𝓝[>] 0) (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      have hlim := ENNReal.Tendsto.mul h0
        (Or.inr (ENNReal.mul_ne_top hΛ (ENNReal.mul_ne_top hωtop ENNReal.ofReal_ne_top)))
        (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hθ (Or.inr hωtop)) (Or.inr hΛ))
        (Or.inr ENNReal.zero_ne_top)
      rw [zero_mul] at hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [hev] with ρ hρ
      calc ENNReal.ofReal ρ * V.totalVariationMeasure hV (closedBall x ρ) / ENNReal.ofReal ρ ^ n
          ≤ ENNReal.ofReal ρ * (Λ * V.weight (closedBall x ρ)) / ENNReal.ofReal ρ ^ n := by
            gcongr
        _ = ENNReal.ofReal ρ * (Λ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x ρ)) := by
            rw [densityQuotient_eq, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hω0 hωtop,
              mul_div_assoc, mul_div_assoc]
    have hcpt := exists_vagueConverges_rescaledMeasure_of_tendsto_variation N n U V x θ₀ hV hxU hθ₀ hθ h51
    have hflat : ∀ C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N))), isVarifoldTangent V x C →
        ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), C.toMeasure = ENNReal.ofReal θ₀ • Varifold.planeVarifoldMeasure T := by
      intro C hC
      have hstat := stationary_of_isVarifoldTangent N n U V x C hV hxU h51 hC
      have hball := ball_mass_of_isVarifoldTangent N n U V x θ₀ C hθ hC
      refine eq_smul_planeVarifoldMeasure_of_stationary_cone N n C θ₀ hθ₀ hstat hball ?_
      have hk : ∀ k : ℕ, ∀ᵐ y ∂C.weight, ∃ θ : ℝ≥0∞, HasDimensionalDensityAt C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y θ ∧
          ENNReal.ofReal (θ₀ - θ₀ / ((k : ℝ) + 2)) ≤ θ := by
        intro k
        have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith
        have hsmall : 0 < θ₀ / ((k : ℝ) + 2) := div_pos hθ₀ (by linarith)
        have hlt : θ₀ / ((k : ℝ) + 2) < θ₀ := div_lt_self hθ₀ hk2
        exact density_lower_bound_of_isVarifoldTangent N n U V x (θ₀ - θ₀ / ((k : ℝ) + 2)) hV hxU
          (by linarith) h51
          (hdec θ₀ (θ₀ - θ₀ / ((k : ℝ) + 2)) hθ (by linarith)) C hC
      have hτ : Tendsto (fun k : ℕ ↦ θ₀ - θ₀ / ((k : ℝ) + 2)) atTop (𝓝 θ₀) := by
        have h2 : Tendsto (fun k : ℕ ↦ θ₀ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        have h3 : Tendsto (fun k : ℕ ↦ θ₀ - θ₀ / ((k : ℝ) + 2)) atTop (𝓝 (θ₀ - 0)) :=
          tendsto_const_nhds.sub h2
        rwa [sub_zero] at h3
      filter_upwards [ae_all_iff.2 hk] with y hy
      obtain ⟨θy, hθy, -⟩ := hy 0
      refine ⟨θy, hθy, le_of_tendsto' (ENNReal.tendsto_ofReal hτ) fun k ↦ ?_⟩
      obtain ⟨θ, hθ', hle⟩ := hy k
      rwa [tendsto_nhds_unique hθ' hθy] at hle
    obtain ⟨T, hT⟩ := exists_hasTangentPlane_of_unique_varifold_tangent N n U V x θ₀ (η x) hxU hθ₀
      hcpt hflat hηx.2
    exact ⟨T, θ₀, hT⟩
  obtain ⟨θ, -, hM⟩ := isRectifiable_of_ae_hasTangentPlane N n U V hnN htan
  exact ⟨⟨_, θ, hM⟩, htan⟩

private theorem tangent_plane_dilation :
    ∀ (N n : ℕ) (C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N)))) (s : ℝ) (y : EuclideanSpace ℝ (Fin N)) (T T' : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ θ' : ℝ), 0 < s → (∀ A : Set (EuclideanSpace ℝ (Fin N)), C.weight (s • A) = ENNReal.ofReal s ^ n * C.weight A) → C.hasTangentPlane y T θ → C.hasTangentPlane (s • y) T' θ' → T' = T ∧ θ' = θ := by
  intro N n C s y T T' θ θ' hs hhom hT hT'
  have hs0 : s ≠ 0 := hs.ne'
  have hscale : Tendsto (fun t : ℝ ↦ s * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((by fun_prop : Continuous fun t : ℝ ↦ s * t).tendsto' 0 0 (mul_zero s)).mono_left
        nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hs ht)
  have hratio : ∀ r : ℝ, 0 < r →
      dimensionalDensityQuotient C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ (s • y) (s * r) = dimensionalDensityQuotient C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y r := by
    intro r hr
    have hball : closedBall (s • y) (s * r) = s • closedBall y r := by
      rw [smul_closedBall s y hr.le, Real.norm_of_nonneg hs.le]
    simp only [densityQuotient_eq]
    rw [hball, hhom, ENNReal.ofReal_mul hs.le, mul_pow, mul_left_comm (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)),
      ENNReal.mul_div_mul_left _ _ (pow_ne_zero n (ENNReal.ofReal_pos.2 hs).ne')
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  have hθ : θ' = θ := by
    have hy : Tendsto (dimensionalDensityQuotient C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y) (𝓝[>] 0) (𝓝 (ENNReal.ofReal θ)) :=
      hasDensity_of_hasTangentPlane N n univ C y T θ hT
    have hsy : Tendsto (dimensionalDensityQuotient C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ (s • y)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal θ')) :=
      hasDensity_of_hasTangentPlane N n univ C (s • y) T' θ' hT'
    have hy' : Tendsto (dimensionalDensityQuotient C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y) (𝓝[>] 0) (𝓝 (ENNReal.ofReal θ')) :=
      (hsy.comp hscale).congr'
        (by filter_upwards [self_mem_nhdsWithin] with r hr using hratio r hr)
    exact (ENNReal.ofReal_eq_ofReal_iff hT'.2.1.le hT.2.1.le).1 (tendsto_nhds_unique hy' hy)
  have hmap : C.weight.map (fun z : EuclideanSpace ℝ (Fin N) ↦ s⁻¹ • z) = ENNReal.ofReal s ^ n • C.weight := by
    ext A hA
    rw [Measure.map_apply (measurable_const_smul s⁻¹) hA, Set.preimage_smul_inv₀ hs0, hhom,
      Measure.smul_apply, smul_eq_mul]
  have hblow : ∀ (g : C_c(EuclideanSpace ℝ (Fin N), ℝ)) (t : ℝ),
      (s * t)⁻¹ ^ n * ∫ z, g ((s * t)⁻¹ • (z - s • y)) ∂C.weight =
        t⁻¹ ^ n * ∫ z, g (t⁻¹ • (z - y)) ∂C.weight := by
    intro g t
    have hG : Continuous fun w : EuclideanSpace ℝ (Fin N) ↦ g (t⁻¹ • (w - y)) := by fun_prop
    have hpt : ∀ z : EuclideanSpace ℝ (Fin N), (s * t)⁻¹ • (z - s • y) = t⁻¹ • (s⁻¹ • z - y) := fun z ↦ by
      rw [mul_inv, mul_comm s⁻¹, mul_smul, smul_sub, inv_smul_smul₀ hs0]
    have hint : ∫ z, g (t⁻¹ • (s⁻¹ • z - y)) ∂C.weight =
        s ^ n * ∫ z, g (t⁻¹ • (z - y)) ∂C.weight := by
      have h := integral_map (μ := C.weight) (φ := fun z : EuclideanSpace ℝ (Fin N) ↦ s⁻¹ • z)
        (measurable_const_smul s⁻¹).aemeasurable hG.aestronglyMeasurable
      rw [hmap, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs.le,
        smul_eq_mul] at h
      exact h.symm
    have hc : (s * t)⁻¹ ^ n * s ^ n = t⁻¹ ^ n := by
      rw [mul_inv, mul_pow, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
    simp_rw [hpt]
    rw [hint, ← mul_assoc, hc]
  have hplane : ∀ g : C_c(EuclideanSpace ℝ (Fin N), ℝ),
      ∫ x in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g x ∂μHE[n] =
        ∫ x in (T'.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g x ∂μHE[n] := by
    intro g
    have hy := tendsto_weight_blowup_of_hasTangentPlane N n univ C y T θ hT g
    have hy' : Tendsto (fun t : ℝ ↦ t⁻¹ ^ n * ∫ z, g (t⁻¹ • (z - y)) ∂C.weight) (𝓝[>] 0)
        (𝓝 (θ' * ∫ x in (T'.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g x ∂μHE[n])) :=
      ((tendsto_weight_blowup_of_hasTangentPlane N n univ C (s • y) T' θ' hT' g).comp hscale).congr'
        (Eventually.of_forall fun t ↦ hblow g t)
    have h := tendsto_nhds_unique hy' hy
    rw [hθ] at h
    exact (mul_left_cancel₀ hT.2.1.ne' h).symm
  exact ⟨plane_eq_of_setIntegral_eq N n T T' hplane, hθ⟩

private theorem tangent_point_representation :
    ∀ (N n : ℕ) (C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N)))),
      (∀ᵐ x ∂C.weight, ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), C.hasTangentPlane x T θ) →
      ∃ (M : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ), (M ⊆ univ ∧ NullMeasurableSet M μHE[n] ∧ CountablyRectifiable n M ∧ (∀ x ∈ M, 0 < θ x) ∧
          (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ univ → IntegrableOn θ (M ∩ K) μHE[n]) ∧
          ∀ A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))), MeasurableSet A →
            C.toMeasure A = ∫⁻ x in {x | x ∈ M ∧ ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin N)),
              HasWeightedApproximateTangentSpaceAt n M θ x S.toSubmodule ∧ (x, S) ∈ A},
              ENNReal.ofReal (θ x) ∂μHE[n]) ∧
        (∀ x ∈ M, ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), C.hasTangentPlane x T (θ x)) ∧
        ∀ A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))), MeasurableSet A →
          C.toMeasure A = ∫⁻ x in {x | x ∈ M ∧ ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)),
            C.hasTangentPlane x T (θ x) ∧ (x, T) ∈ A}, ENNReal.ofReal (θ x) ∂μHE[n] := by
  intro N n C hC
  obtain ⟨θ, hT, hV⟩ := measure_eq_lintegral_of_ae_hasTangentPlane N n univ C hC
  generalize {x | x ∈ C.weight.support ∧ ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ' : ℝ),
    C.hasTangentPlane x T θ'} = M at hT hV
  obtain ⟨-, hMmeas, hMrect, hθpos, hθint, hrep⟩ := id hV
  refine ⟨M, θ, hV, hT, ?_⟩
  obtain ⟨E, hEM, hE⟩ : ∃ E ⊆ M, ∀ B : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet B →
      C.weight B = ∫⁻ x in E ∩ B, ENNReal.ofReal (θ x) ∂μHE[n] := by
    refine ⟨{x | x ∈ M ∧ ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin N)),
      HasWeightedApproximateTangentSpaceAt n M θ x S.toSubmodule}, fun x hx ↦ hx.1, ?_⟩
    intro B hB
    rw [C.weight_apply hB, hrep _ (hB.prod MeasurableSet.univ)]
    congr 2
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨hx, S, hS, hxB⟩
      exact ⟨⟨hx, S, hS⟩, hxB⟩
    · rintro ⟨⟨hx, S, hS⟩, hxB⟩
      exact ⟨hx, S, hS, hxB⟩
  have hW : ∀ B : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet B →
      C.weight B = ∫⁻ x in M ∩ B, ENNReal.ofReal (θ x) ∂μHE[n] := by
    have := sigmaFinite_restrict_of_countablyRectifiable N n M hMrect
    refine weight_eq_setLIntegral_of_density N n C.weight M E θ
      (fun K hK ↦ C.weight_finite_on_compact K hK (subset_univ K)) inferInstance hEM
      (fun x hx ↦ ⟨hθpos x hx, ?_⟩) hE
    obtain ⟨T, hTx⟩ := hT x hx
    exact hasDensity_of_hasTangentPlane N n univ C x T (θ x) hTx
  have hiff : ∀ x : EuclideanSpace ℝ (Fin N), ∀ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), C.hasTangentPlane x T (θ x) →
      ∀ S : Grassmannian n (EuclideanSpace ℝ (Fin N)),
        HasWeightedApproximateTangentSpaceAt n M θ x S.toSubmodule ↔ S = T :=
    fun x T hTx ↦ hasWeightedApproximateTangentSpaceAt_iff_of_hasTangentPlane N n univ C M θ x T
      hMmeas hθpos hθint (fun B hB ↦ (hW B hB).trans (by rw [inter_comm])) hTx
  intro A hA
  rw [hrep A hA]
  congr 2
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hx, S, hS, hxS⟩
    obtain ⟨T, hTx⟩ := hT x hx
    refine ⟨hx, S, ?_, hxS⟩
    rw [(hiff x T hTx S).1 hS]
    exact hTx
  · rintro ⟨hx, T, hTx, hxT⟩
    exact ⟨hx, T, (hiff x T hTx T).2 rfl, hxT⟩

private theorem cone_rescaling_invariance :
    ∀ (N n : ℕ) (C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N)))) (M : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ), (M ⊆ univ ∧ NullMeasurableSet M μHE[n] ∧ CountablyRectifiable n M ∧ (∀ x ∈ M, 0 < θ x) ∧
          (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ univ → IntegrableOn θ (M ∩ K) μHE[n]) ∧
          ∀ A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))), MeasurableSet A →
            C.toMeasure A = ∫⁻ x in {x | x ∈ M ∧ ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin N)),
              HasWeightedApproximateTangentSpaceAt n M θ x S.toSubmodule ∧ (x, S) ∈ A},
              ENNReal.ofReal (θ x) ∂μHE[n]) → (∀ x ∈ M, ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), C.hasTangentPlane x T (θ x)) → (∀ A : Set (EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))), MeasurableSet A → C.toMeasure A = ∫⁻ x in {x | x ∈ M ∧ ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), C.hasTangentPlane x T (θ x) ∧ (x, T) ∈ A}, ENNReal.ofReal (θ x) ∂μHE[n]) → (∀ (s : ℝ) (A : Set (EuclideanSpace ℝ (Fin N))), 0 < s → C.weight (s • A) = ENNReal.ofReal s ^ n * C.weight A) → ∀ s : ℝ, 0 < s → (ENNReal.ofReal (s⁻¹ ^ n) • C.toMeasure.map (rescalePointMap (n := n) 0 s)) = C.toMeasure := by
  intro N n C M θ hC htan hrep hhom s hs
  obtain ⟨-, hM, -, hθ, hint, -⟩ := hC
  have hweight : ∀ B : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet B →
      C.weight B = ∫⁻ x in M ∩ B, ENNReal.ofReal (θ x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
    intro B hB
    rw [C.weight_apply hB, hrep _ (hB.prod MeasurableSet.univ)]
    congr 2
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true]
    exact ⟨fun ⟨hxM, _, _, hxB⟩ ↦ ⟨hxM, hxB⟩,
      fun ⟨hxM, hxB⟩ ↦ ⟨hxM, (htan x hxM).choose, (htan x hxM).choose_spec, hxB⟩⟩
  obtain ⟨hnull₁, hnull₂⟩ := carrier_dilation_null N n C.weight M θ hM
    hθ (fun K hK ↦ hint K hK (subset_univ K)) hweight hhom s hs
  have hdil : ∀ w ∈ M, s • w ∈ M → θ (s • w) = θ w ∧ ∀ S : Grassmannian n (EuclideanSpace ℝ (Fin N)),
      (C.hasTangentPlane (s • w) S (θ (s • w)) ↔ C.hasTangentPlane w S (θ w)) := by
    intro w hwM hswM
    obtain ⟨Tw, hTw⟩ := htan w hwM
    obtain ⟨Tsw, hTsw⟩ := htan (s • w) hswM
    refine ⟨(tangent_plane_dilation N n C s w Tw Tsw (θ w) (θ (s • w)) hs
      (hhom s · hs) hTw hTsw).2, fun S ↦ ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩⟩
    · obtain ⟨rfl, -⟩ := tangent_plane_dilation N n C s w Tw S (θ w)
        (θ (s • w)) hs (hhom s · hs) hTw hS
      exact hTw
    · obtain ⟨rfl, -⟩ := tangent_plane_dilation N n C s w S Tsw (θ w)
        (θ (s • w)) hs (hhom s · hs) hS hTsw
      exact hTsw
  ext A hA
  rw [rescaled_measure_eq_lintegral N n C M
      (fun x T ↦ C.hasTangentPlane x T (θ x)) (fun x ↦ ENNReal.ofReal (θ x)) hrep s hs A hA,
    hrep A hA]
  refine setLIntegral_congr_off_null N (μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))
    {w | w ∈ M ∧ s • w ∈ M} _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · refine hM.congr (ae_eq_set.2 ⟨measure_mono_null ?_ hnull₁, measure_mono_null ?_ measure_empty⟩)
    · exact fun w ⟨hwM, hwG⟩ ↦ ⟨hwM, fun hswM ↦ hwG ⟨hwM, hswM⟩⟩
    · exact fun w ⟨hwG, hwM⟩ ↦ hwM hwG.1
  · refine measure_mono_null ?_ hnull₂
    exact fun w ⟨⟨hswM, _⟩, hwG⟩ ↦ ⟨hswM, fun hwM ↦ hwG ⟨hwM, hswM⟩⟩
  · refine measure_mono_null ?_ hnull₁
    exact fun w ⟨⟨hwM, _⟩, hwG⟩ ↦ ⟨hwM, fun hswM ↦ hwG ⟨hwM, hswM⟩⟩
  · rintro w ⟨hwM, hswM⟩
    have hiff := (hdil w hwM hswM).2
    exact ⟨fun ⟨_, S, hS, hwS⟩ ↦ ⟨hwM, S, (hiff S).1 hS, hwS⟩,
      fun ⟨_, S, hS, hwS⟩ ↦ ⟨hswM, S, (hiff S).2 hS, hwS⟩⟩
  · rintro w ⟨hwM, hswM⟩
    rw [(hdil w hwM hswM).1]

theorem isRectifiable_and_rescaling_invariant_of_isVarifoldTangent :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N))
      (θ₀ : ℝ) (hV : V.hasLocallyBoundedFirstVariation), n ≤ N → x ∈ U → 0 < θ₀ →
      HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x
        (ENNReal.ofReal θ₀) →
      Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal ρ * V.totalVariationMeasure hV (closedBall x ρ) /
        ENNReal.ofReal ρ ^ n) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun ρ : ℝ ↦ V.weight {y | y ∈ closedBall x ρ ∧ ¬ ∃ θ : ℝ≥0∞,
          HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y θ ∧
            1 ≤ θ} / ENNReal.ofReal ρ ^ n) (𝓝[>] 0) (𝓝 0) →
      ∀ C : Varifold n (univ : Set (EuclideanSpace ℝ (Fin N))), isVarifoldTangent V x C →
        C.isRectifiable ∧ ∀ (s : ℝ) (hs : 0 < s), C.rescaledMeasure 0 s hs = C.toMeasure := by
  intro N n U V x θ₀ hV hnN hx hθ₀ hdens h51 hdecay C hC
  have hdecay1 : Tendsto (fun ρ : ℝ ↦ V.weight {y | y ∈ closedBall x ρ ∧
      ¬ ∃ θ : ℝ≥0∞, HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y θ ∧ ENNReal.ofReal 1 ≤ θ} / ENNReal.ofReal ρ ^ n)
      (𝓝[>] 0) (𝓝 0) := by
    rw [ENNReal.ofReal_one]
    exact hdecay
  have hge : ∀ᵐ y ∂C.weight, ∃ θ : ℝ≥0∞, HasDimensionalDensityAt C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y θ ∧ ENNReal.ofReal 1 ≤ θ :=
    density_lower_bound_of_isVarifoldTangent N n U V x 1 hV hx one_pos h51 hdecay1 C hC
  have hstat := stationary_of_isVarifoldTangent N n U V x C hV hx h51 hC
  have hmass := ball_mass_of_isVarifoldTangent N n U V x θ₀ C hdens hC
  have hrad : ∀ᵐ z ∂C.toMeasure, z.2.starProjection z.1 = z.1 := by
    have h0 := stationary.ae_normalProjection_eq_zero_of_constant_mass_ratio hstat
      (c := ENNReal.ofReal θ₀ * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)) fun R hR ↦ by
        rw [normalizedBallMass, hmass R hR, ENNReal.ofReal_pow hR.le]
        exact ENNReal.mul_div_cancel_right (pow_ne_zero _ (ENNReal.ofReal_pos.2 hR).ne')
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    filter_upwards [h0] with z hz
    rw [Grassmannian.normalProjection, Submodule.starProjection_orthogonal,
      sub_apply, ContinuousLinearMap.id_apply] at hz
    exact (sub_eq_zero.1 hz).symm
  have hhom : ∀ (s : ℝ) (A : Set (EuclideanSpace ℝ (Fin N))), 0 < s →
      C.weight (s • A) = ENNReal.ofReal s ^ n * C.weight A :=
    fun s A hs ↦ homogeneous_of_stationary N n C hstat hrad s A hs
  have hpos : ∀ᵐ y ∂C.weight, ∃ θ : ℝ≥0∞, HasDimensionalDensityAt C.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y θ ∧ 0 < θ := by
    filter_upwards [hge] with y ⟨θ, hθ, h1θ⟩
    exact ⟨θ, hθ, (ENNReal.ofReal_pos.2 one_pos).trans_le h1θ⟩
  obtain ⟨hrect, htan⟩ := isRectifiable_and_ae_hasTangentPlane_of_density_pos N n univ C hnN
    hstat.hasLocallyBoundedFirstVariation hpos
  refine ⟨hrect, ?_⟩
  obtain ⟨M, θ, hMθ, hTM, hrep⟩ :=
    tangent_point_representation N n C htan
  exact cone_rescaling_invariance N n C M θ hMθ hTM hrep hhom

end DifferentialGeometry.Analysis.GeometricMeasure.Allard
