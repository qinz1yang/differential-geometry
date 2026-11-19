/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.TiltExcessHeightEstimate
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.ApproximateTangent

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Allard

open Varifold Geometry.Riemannian.VolumeComparison

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem sqrt_hilbertSchmidtInner_add_le (X Y : E →L[ℝ] E) :
    Real.sqrt ((X + Y).hilbertSchmidtInner (X + Y)) ≤
      Real.sqrt (X.hilbertSchmidtInner X) + Real.sqrt (Y.hilbertSchmidtInner Y) := by
  simp only [ContinuousLinearMap.hilbertSchmidtInner_eq_inner (stdOrthonormalBasis ℝ E),
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), map_add]
  exact norm_add_le _ _

private theorem exists_tendsto_plane {S : ℕ → Grassmannian n E} {b lam : ℝ} (hb : 0 ≤ b)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hstep : ∀ j, ((S (j + 1)).starProjection - (S j).starProjection).hilbertSchmidtInner
        ((S (j + 1)).starProjection - (S j).starProjection) ≤ b * lam ^ j) :
    ∃ T : Grassmannian n E, ∀ k, (T.starProjection - (S k).starProjection).hilbertSchmidtInner
        (T.starProjection - (S k).starProjection) * (1 - Real.sqrt lam) ^ 2 ≤ b * lam ^ k := by
  have hq0 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
  have hq1 : Real.sqrt lam < 1 := (Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact hlam1)
  have hq1' : 0 < 1 - Real.sqrt lam := sub_pos.mpr hq1
  have hstep' : ∀ j, Real.sqrt (((S (j + 1)).starProjection - (S j).starProjection).hilbertSchmidtInner
      ((S (j + 1)).starProjection - (S j).starProjection)) ≤ Real.sqrt b * Real.sqrt lam ^ j := by
    intro j
    have h : ((S (j + 1)).starProjection - (S j).starProjection).hilbertSchmidtInner
        ((S (j + 1)).starProjection - (S j).starProjection) ≤
          (Real.sqrt b * Real.sqrt lam ^ j) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt hlam0, Real.sq_sqrt hb]
      exact hstep j
    exact (Real.sqrt_le_sqrt h).trans_eq
      (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq0 j)))
  have hdist : ∀ j, dist (S j) (S (j + 1)) ≤ Real.sqrt b * Real.sqrt lam ^ j := by
    intro j
    change dist (S j).starProjection (S (j + 1)).starProjection ≤ _
    rw [dist_eq_norm, norm_sub_rev]
    exact (Real.le_sqrt_of_sq_le (sq_norm_le_hilbertSchmidtInner_self _)).trans (hstep' j)
  obtain ⟨T, hlim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (Real.sqrt lam) (Real.sqrt b) hq1 hdist)
  have hlimP : Tendsto (fun j => (S j).starProjection) atTop (𝓝 T.starProjection) :=
    (Grassmannian.continuous_starProjection.tendsto T).comp hlim
  refine ⟨T, fun k => ?_⟩
  have hsum : ∀ N, k ≤ N → (1 - Real.sqrt lam) *
      Real.sqrt (((S N).starProjection - (S k).starProjection).hilbertSchmidtInner
        ((S N).starProjection - (S k).starProjection)) ≤
        Real.sqrt b * (Real.sqrt lam ^ k - Real.sqrt lam ^ N) := by
    intro N hkN
    induction N, hkN using Nat.le_induction with
    | base => simp [ContinuousLinearMap.hilbertSchmidtInner]
    | succ N hkN ih =>
      have htri := sqrt_hilbertSchmidtInner_add_le
        ((S (N + 1)).starProjection - (S N).starProjection)
        ((S N).starProjection - (S k).starProjection)
      rw [sub_add_sub_cancel] at htri
      calc (1 - Real.sqrt lam) * Real.sqrt (((S (N + 1)).starProjection -
            (S k).starProjection).hilbertSchmidtInner
              ((S (N + 1)).starProjection - (S k).starProjection))
          ≤ (1 - Real.sqrt lam) * (Real.sqrt (((S (N + 1)).starProjection -
              (S N).starProjection).hilbertSchmidtInner
                ((S (N + 1)).starProjection - (S N).starProjection)) +
              Real.sqrt (((S N).starProjection - (S k).starProjection).hilbertSchmidtInner
                ((S N).starProjection - (S k).starProjection))) :=
            mul_le_mul_of_nonneg_left htri hq1'.le
        _ ≤ (1 - Real.sqrt lam) * (Real.sqrt b * Real.sqrt lam ^ N) +
              Real.sqrt b * (Real.sqrt lam ^ k - Real.sqrt lam ^ N) := by
            rw [mul_add]
            exact add_le_add (mul_le_mul_of_nonneg_left (hstep' N) hq1'.le) ih
        _ = Real.sqrt b * (Real.sqrt lam ^ k - Real.sqrt lam ^ (N + 1)) := by ring
  have hcont : Continuous fun X : E →L[ℝ] E => Real.sqrt (X.hilbertSchmidtInner X) :=
    Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_hilbertSchmidtInner.comp
      (continuous_id.prodMk continuous_id))
  have hbound : (1 - Real.sqrt lam) *
      Real.sqrt ((T.starProjection - (S k).starProjection).hilbertSchmidtInner
        (T.starProjection - (S k).starProjection)) ≤ Real.sqrt b * Real.sqrt lam ^ k :=
    le_of_tendsto (((hcont.tendsto _).comp (hlimP.sub_const (S k).starProjection)).const_mul _)
      (Filter.eventually_atTop.2 ⟨k, fun N hN => (hsum N hN).trans
        (mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg hq0 N)) (Real.sqrt_nonneg _))⟩)
  have hsq := Real.sq_sqrt (hilbertSchmidtInner_self_nonneg
    (T.starProjection - (S k).starProjection))
  calc (T.starProjection - (S k).starProjection).hilbertSchmidtInner
        (T.starProjection - (S k).starProjection) * (1 - Real.sqrt lam) ^ 2
      = ((1 - Real.sqrt lam) * Real.sqrt ((T.starProjection - (S k).starProjection).hilbertSchmidtInner
          (T.starProjection - (S k).starProjection))) ^ 2 := by
        rw [mul_pow, hsq, mul_comm]
    _ ≤ (Real.sqrt b * Real.sqrt lam ^ k) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hq1'.le (Real.sqrt_nonneg _)) hbound 2
    _ = b * lam ^ k := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hlam0, Real.sq_sqrt hb]

variable [MeasurableSpace E] [BorelSpace E] {U : Set E}

private theorem integral_tilt_compare (V : Varifold n U) {ξ : E} {r : ℝ}
    (hrU : closedBall ξ r ⊆ U) (T₁ T₂ : Grassmannian n E) :
    (V.weight (closedBall ξ r)).toReal * (T₁.starProjection - T₂.starProjection).hilbertSchmidtInner
        (T₁.starProjection - T₂.starProjection) ≤
      2 * ∫ z in closedBall ξ r ×ˢ (univ : Set (Grassmannian n E)),
          (z.2.starProjection - T₂.starProjection).hilbertSchmidtInner
            (z.2.starProjection - T₂.starProjection) ∂V.toMeasure +
        2 * ∫ z in closedBall ξ r ×ˢ (univ : Set (Grassmannian n E)),
          (z.2.starProjection - T₁.starProjection).hilbertSchmidtInner
            (z.2.starProjection - T₁.starProjection) ∂V.toMeasure ∧
    ∫ z in closedBall ξ r ×ˢ (univ : Set (Grassmannian n E)),
        (z.2.starProjection - T₁.starProjection).hilbertSchmidtInner
          (z.2.starProjection - T₁.starProjection) ∂V.toMeasure ≤
      2 * ∫ z in closedBall ξ r ×ˢ (univ : Set (Grassmannian n E)),
          (z.2.starProjection - T₂.starProjection).hilbertSchmidtInner
            (z.2.starProjection - T₂.starProjection) ∂V.toMeasure +
        2 * ((V.weight (closedBall ξ r)).toReal *
          (T₁.starProjection - T₂.starProjection).hilbertSchmidtInner
            (T₁.starProjection - T₂.starProjection)) := by
  have hint : ∀ T : Grassmannian n E, IntegrableOn (fun z : E × Grassmannian n E =>
      (z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection)) (closedBall ξ r ×ˢ univ) V.toMeasure := fun T =>
    integrableOn_hilbertSchmidtInner_tilt V (isCompact_closedBall ξ r) hrU T.toSubmodule
  have hfin : V.toMeasure (closedBall ξ r ×ˢ (univ : Set (Grassmannian n E))) ≠ ⊤ :=
    V.finite_on_compact _ (isCompact_closedBall ξ r) hrU
  have hw : (V.weight (closedBall ξ r)).toReal =
      V.toMeasure.real (closedBall ξ r ×ˢ (univ : Set (Grassmannian n E))) := by
    rw [measureReal_def, V.weight_apply measurableSet_closedBall]
  have key : ∀ f g h : E × Grassmannian n E → ℝ,
      IntegrableOn f (closedBall ξ r ×ˢ univ) V.toMeasure →
      IntegrableOn g (closedBall ξ r ×ˢ univ) V.toMeasure →
      IntegrableOn h (closedBall ξ r ×ˢ univ) V.toMeasure →
      (∀ z, f z ≤ 2 * g z + 2 * h z) →
      ∫ z in closedBall ξ r ×ˢ (univ : Set (Grassmannian n E)), f z ∂V.toMeasure ≤
        2 * ∫ z in closedBall ξ r ×ˢ (univ : Set (Grassmannian n E)), g z ∂V.toMeasure +
          2 * ∫ z in closedBall ξ r ×ˢ (univ : Set (Grassmannian n E)), h z ∂V.toMeasure := by
    intro f g h hf hg hh hfgh
    calc _ ≤ ∫ z in closedBall ξ r ×ˢ (univ : Set (Grassmannian n E)),
          (2 * g z + 2 * h z) ∂V.toMeasure :=
          setIntegral_mono hf ((hg.const_mul 2).add (hh.const_mul 2)) hfgh
      _ = _ := by
          rw [integral_add (hg.const_mul 2) (hh.const_mul 2), integral_const_mul,
            integral_const_mul]
  refine ⟨?_, ?_⟩
  · have h := key (fun _ => (T₁.starProjection - T₂.starProjection).hilbertSchmidtInner
        (T₁.starProjection - T₂.starProjection))
      _ _ (integrableOn_const hfin) (hint T₂) (hint T₁) (fun z => by
        have h := hilbertSchmidtInner_sub_self_le (z.2.starProjection - T₂.starProjection)
          (z.2.starProjection - T₁.starProjection)
        rwa [sub_sub_sub_cancel_left] at h)
    rwa [setIntegral_const, smul_eq_mul, ← hw] at h
  · have h := key _ _ (fun _ => (T₁.starProjection - T₂.starProjection).hilbertSchmidtInner
        (T₁.starProjection - T₂.starProjection)) (hint T₁) (hint T₂) (integrableOn_const hfin)
      (fun z => by
        have h := hilbertSchmidtInner_sub_self_le (z.2.starProjection - T₂.starProjection)
          (T₁.starProjection - T₂.starProjection)
        rwa [sub_sub_sub_cancel_right] at h)
    rwa [setIntegral_const, smul_eq_mul, ← hw] at h

private theorem integral_tilt_mono (V : Varifold n U) {ξ : E} {r r' : ℝ}
    (hrU : closedBall ξ r ⊆ U) (h : r' ≤ r) (T : Grassmannian n E) :
    ∫ z in closedBall ξ r' ×ˢ (univ : Set (Grassmannian n E)),
        (z.2.starProjection - T.starProjection).hilbertSchmidtInner
          (z.2.starProjection - T.starProjection) ∂V.toMeasure ≤
      ∫ z in closedBall ξ r ×ˢ (univ : Set (Grassmannian n E)),
        (z.2.starProjection - T.starProjection).hilbertSchmidtInner
          (z.2.starProjection - T.starProjection) ∂V.toMeasure :=
  setIntegral_mono_set (integrableOn_hilbertSchmidtInner_tilt V (isCompact_closedBall ξ r) hrU
      T.toSubmodule) (ae_of_all _ fun _ => hilbertSchmidtInner_self_nonneg _)
    (prod_mono (closedBall_subset_closedBall h) subset_rfl).eventuallyLE

private theorem planes_step_le (V : Varifold n U) {ξ : E} {σ η c lam A : ℝ}
    {S : ℕ → Grassmannian n E} (hσ0 : 0 < σ) (hσU : closedBall ξ σ ⊆ U) (hη0 : 0 < η)
    (hη1 : η ≤ 1) (hc0 : 0 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hA0 : 0 ≤ A)
    (hlow : ∀ j : ℕ, c * (η ^ (j + 1) * σ) ^ n ≤
      (V.weight (closedBall ξ (η ^ (j + 1) * σ))).toReal)
    (hE : ∀ j : ℕ, ((η ^ j * σ) ^ n)⁻¹ *
      ∫ z in closedBall ξ (η ^ j * σ) ×ˢ (univ : Set (Grassmannian n E)),
        (z.2.starProjection - (S j).starProjection).hilbertSchmidtInner
          (z.2.starProjection - (S j).starProjection) ∂V.toMeasure ≤ lam ^ j * A) (j : ℕ) :
    ((S (j + 1)).starProjection - (S j).starProjection).hilbertSchmidtInner
        ((S (j + 1)).starProjection - (S j).starProjection) ≤
      4 * c⁻¹ * (η ^ n)⁻¹ * A * lam ^ j := by
  have hr₀ : 0 < η ^ j * σ := mul_pos (pow_pos hη0 j) hσ0
  have hr₁ : 0 < η ^ (j + 1) * σ := mul_pos (pow_pos hη0 (j + 1)) hσ0
  have hr₀σ : η ^ j * σ ≤ σ := mul_le_of_le_one_left hσ0.le (pow_le_one₀ hη0.le hη1)
  have hr₁r₀ : η ^ (j + 1) * σ ≤ η ^ j * σ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hη0.le hη1 (Nat.le_succ j)) hσ0.le
  obtain ⟨hcmp, -⟩ := integral_tilt_compare V
    ((closedBall_subset_closedBall (hr₁r₀.trans hr₀σ)).trans hσU) (S (j + 1)) (S j)
  have hmono₀ := integral_tilt_mono V ((closedBall_subset_closedBall hr₀σ).trans hσU) hr₁r₀ (S j)
  have hI₁ := hE (j + 1)
  have hI₀ := hE j
  rw [inv_mul_le_iff₀ (pow_pos hr₁ n)] at hI₁
  rw [inv_mul_le_iff₀ (pow_pos hr₀ n)] at hI₀
  have hX0 := hilbertSchmidtInner_self_nonneg ((S (j + 1)).starProjection - (S j).starProjection)
  have e1 : c * η ^ n * (η ^ j * σ) ^ n *
      ((S (j + 1)).starProjection - (S j).starProjection).hilbertSchmidtInner
        ((S (j + 1)).starProjection - (S j).starProjection) ≤
      (V.weight (closedBall ξ (η ^ (j + 1) * σ))).toReal *
        ((S (j + 1)).starProjection - (S j).starProjection).hilbertSchmidtInner
          ((S (j + 1)).starProjection - (S j).starProjection) := by
    refine mul_le_mul_of_nonneg_right ?_ hX0
    rw [mul_assoc, ← mul_pow, ← mul_assoc, ← pow_succ']
    exact hlow j
  have e2 := hmono₀.trans hI₀
  have e3 := hI₁.trans (mul_le_mul (pow_le_pow_left₀ hr₁.le hr₁r₀ n)
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hlam0 hlam1 (Nat.le_succ j)) hA0)
    (by positivity) (by positivity))
  have hkey : c * η ^ n * ((S (j + 1)).starProjection - (S j).starProjection).hilbertSchmidtInner
      ((S (j + 1)).starProjection - (S j).starProjection) * (η ^ j * σ) ^ n ≤
      4 * (lam ^ j * A) * (η ^ j * σ) ^ n := by
    linarith only [e1, e2, e3, hcmp]
  calc ((S (j + 1)).starProjection - (S j).starProjection).hilbertSchmidtInner
        ((S (j + 1)).starProjection - (S j).starProjection)
      ≤ 4 * (lam ^ j * A) / (c * η ^ n) :=
        (le_div_iff₀' (mul_pos hc0 (pow_pos hη0 n))).mpr
          (le_of_mul_le_mul_right hkey (pow_pos hr₀ n))
    _ = 4 * c⁻¹ * (η ^ n)⁻¹ * A * lam ^ j := by rw [div_eq_mul_inv, mul_inv]; ring

private theorem tilt_all_scales_le (V : Varifold n U) {ξ : E} {σ η β D B A : ℝ}
    {S : ℕ → Grassmannian n E} (T : Grassmannian n E) (hσ0 : 0 < σ) (hσU : closedBall ξ σ ⊆ U)
    (hη0 : 0 < η) (hη1 : η < 1) (hβ0 : 0 ≤ β) (hB0 : 0 ≤ B) (hA0 : 0 ≤ A)
    (hup : ∀ s : ℝ, 0 < s → s ≤ σ → (V.weight (closedBall ξ s)).toReal ≤ D * s ^ n)
    (hE : ∀ j : ℕ, ((η ^ j * σ) ^ n)⁻¹ *
      ∫ z in closedBall ξ (η ^ j * σ) ×ˢ (univ : Set (Grassmannian n E)),
        (z.2.starProjection - (S j).starProjection).hilbertSchmidtInner
          (z.2.starProjection - (S j).starProjection) ∂V.toMeasure ≤ (η ^ β) ^ j * A)
    (hT : ∀ j : ℕ, (T.starProjection - (S j).starProjection).hilbertSchmidtInner
      (T.starProjection - (S j).starProjection) ≤ B * (η ^ β) ^ j * A)
    {s : ℝ} (hs0 : 0 < s) (hsσ : s ≤ σ) :
    (s ^ n)⁻¹ * ∫ z in closedBall ξ s ×ˢ (univ : Set (Grassmannian n E)),
        (z.2.starProjection - T.starProjection).hilbertSchmidtInner
          (z.2.starProjection - T.starProjection) ∂V.toMeasure ≤
      (2 * (η ^ n)⁻¹ + 2 * D * B) * (η ^ β)⁻¹ * (s / σ) ^ β * A := by
  have hex : ∃ k : ℕ, η ^ k * σ < s := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hs0 hσ0) hη1
    exact ⟨k, (lt_div_iff₀ hσ0).mp hk⟩
  classical
  have hk0 : Nat.find hex ≠ 0 := by
    intro h
    have hk := Nat.find_spec hex
    rw [h, pow_zero, one_mul] at hk
    exact absurd hsσ (not_le.mpr hk)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hjup : s ≤ η ^ j * σ := not_lt.mp (Nat.find_min hex (by omega))
  have hjlow : η ^ (j + 1) * σ < s := by
    have hk := Nat.find_spec hex
    rwa [hj] at hk
  have hr0 : 0 < η ^ j * σ := mul_pos (pow_pos hη0 j) hσ0
  have hrσ : η ^ j * σ ≤ σ := mul_le_of_le_one_left hσ0.le (pow_le_one₀ hη0.le hη1.le)
  obtain ⟨-, hchg⟩ := integral_tilt_compare V ((closedBall_subset_closedBall hsσ).trans hσU) T (S j)
  have hmonor := integral_tilt_mono V ((closedBall_subset_closedBall hrσ).trans hσU) hjup (S j)
  have hIr := hE j
  rw [inv_mul_le_iff₀ (pow_pos hr0 n)] at hIr
  have hmass := hup s hs0 hsσ
  have hm0 : 0 ≤ D * s ^ n := ENNReal.toReal_nonneg.trans hmass
  have hK0 := hilbertSchmidtInner_self_nonneg (T.starProjection - (S j).starProjection)
  have hlamj : (η ^ β) ^ j ≤ (η ^ β)⁻¹ * (s / σ) ^ β := by
    rw [le_inv_mul_iff₀ (Real.rpow_pos_of_pos hη0 β), ← pow_succ', Real.rpow_pow_comm hη0.le]
    exact Real.rpow_le_rpow (pow_nonneg hη0.le _) ((le_div_iff₀ hσ0).mpr hjlow.le) hβ0
  have hrn : (η ^ j * σ) ^ n ≤ (η ^ n)⁻¹ * s ^ n := by
    rw [← inv_pow, ← mul_pow]
    refine pow_le_pow_left₀ hr0.le ?_ n
    rw [le_inv_mul_iff₀ hη0, ← mul_assoc, ← pow_succ']
    exact hjlow.le
  have hint : ∫ z in closedBall ξ s ×ˢ (univ : Set (Grassmannian n E)),
      (z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection) ∂V.toMeasure ≤
      s ^ n * ((2 * (η ^ n)⁻¹ + 2 * D * B) * (η ^ β)⁻¹ * (s / σ) ^ β * A) := by
    calc _ ≤ _ := hchg
      _ ≤ 2 * ((η ^ n)⁻¹ * s ^ n * ((η ^ β)⁻¹ * (s / σ) ^ β * A)) +
            2 * (D * s ^ n * (B * ((η ^ β)⁻¹ * (s / σ) ^ β) * A)) :=
          add_le_add (mul_le_mul_of_nonneg_left (((hmonor).trans hIr).trans
            (mul_le_mul hrn (mul_le_mul_of_nonneg_right hlamj hA0) (by positivity)
              (by positivity))) zero_le_two)
            (mul_le_mul_of_nonneg_left ((mul_le_mul hmass (hT j) hK0 hm0).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlamj hB0) hA0) hm0)) zero_le_two)
      _ = s ^ n * ((2 * (η ^ n)⁻¹ + 2 * D * B) * (η ^ β)⁻¹ * (s / σ) ^ β * A) := by ring
  rw [inv_mul_le_iff₀ (pow_pos hs0 n)]
  exact hint

theorem exists_tiltExcess_le_rpow_of_tiltExcessStar_decay (n : ℕ) {p η cl cu : ℝ} (hp : (n : ℝ) < p)
    (hη0 : 0 < η) (hη1 : η < 1) (hcl : 0 < cl) :
    ∃ CII CIII : ℝ, 0 < CII ∧ 0 < CIII ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] {U : Set E} (V : Varifold n U) (H : E → E)
        (δ σ : ℝ), 0 < σ → closedBall (0 : E) σ ⊆ U →
        (∀ s : ℝ, 0 < s → s ≤ σ →
          ENNReal.ofReal (cl * euclideanUnitBallVolume n * s ^ n) ≤ V.weight (closedBall 0 s) ∧
            V.weight (closedBall 0 s) ≤ ENNReal.ofReal (cu * euclideanUnitBallVolume n * s ^ n)) →
        (∀ s : ℝ, 0 < s → s ≤ σ → ∀ T : Grassmannian n E, ∃ S : Grassmannian n E,
          V.tiltExcessStar H p δ 0 (η * s) S ≤
            ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) * V.tiltExcessStar H p δ 0 s T) →
        ∀ S₀ : Grassmannian n E, ∃ S : Grassmannian n E,
          ENNReal.ofReal ((S.starProjection - S₀.starProjection).hilbertSchmidtInner
              (S.starProjection - S₀.starProjection)) ≤
            ENNReal.ofReal CII * V.tiltExcessStar H p δ 0 σ S₀ ∧
          ∀ s : ℝ, 0 < s → s ≤ σ →
            V.tiltExcess 0 s S ≤ ENNReal.ofReal (CIII * (s / σ) ^ (2 * (1 - (n : ℝ) / p))) *
              V.tiltExcessStar H p δ 0 σ S₀ := by
  set β : ℝ := 2 * (1 - (n : ℝ) / p) with hβ_def
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  have hβ0 : 0 < β := mul_pos two_pos (sub_pos.mpr ((div_lt_one hp0).mpr hp))
  set lam : ℝ := η ^ β with hlam_def
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos hη0 _
  have hlam1 : lam < 1 := Real.rpow_lt_one hη0.le hη1 hβ0
  set ω : ℝ := euclideanUnitBallVolume n with hω_def
  have hω : 0 < ω := euclideanUnitBallVolume_pos n
  have hc0 : 0 < cl * ω := mul_pos hcl hω
  have hd : 0 < (1 - Real.sqrt lam) ^ 2 :=
    pow_pos (sub_pos.mpr ((Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact hlam1))) 2
  set CII : ℝ := 4 * (cl * ω)⁻¹ * (η ^ n)⁻¹ / (1 - Real.sqrt lam) ^ 2 with hCII_def
  have hCII0 : 0 < CII := by positivity
  set D : ℝ := max cu 0 * ω with hD_def
  have hD0 : 0 ≤ D := mul_nonneg (le_max_right _ _) hω.le
  refine ⟨CII, (2 * (η ^ n)⁻¹ + 2 * D * CII) * lam⁻¹, hCII0, by positivity, ?_⟩
  intro E _ _ _ _ _ U V H δ σ hσ0 hσU hdens hdecay S₀
  set A : ℝ≥0∞ := V.tiltExcessStar H p δ 0 σ S₀ with hA_def
  by_cases hAtop : A = ⊤
  · refine ⟨S₀, ?_, fun s hs0 _ => ?_⟩
    · have h0 : (S₀.starProjection - S₀.starProjection).hilbertSchmidtInner
          (S₀.starProjection - S₀.starProjection) = 0 := by
        simp [ContinuousLinearMap.hilbertSchmidtInner]
      rw [h0, ENNReal.ofReal_zero]
      exact bot_le
    · have hpos : 0 < (2 * (η ^ n)⁻¹ + 2 * D * CII) * lam⁻¹ * (s / σ) ^ β :=
        mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos hs0 hσ0) _)
      rw [hAtop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
      exact le_top
  set a : ℝ := A.toReal with ha_def
  have hA : A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hAtop).symm
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hrσ : ∀ j : ℕ, η ^ j * σ ≤ σ := fun j =>
    mul_le_of_le_one_left hσ0.le (pow_le_one₀ hη0.le hη1.le)
  have hrpos : ∀ j : ℕ, 0 < η ^ j * σ := fun j => mul_pos (pow_pos hη0 j) hσ0
  have hex : ∀ j : ℕ, ∃ T : Grassmannian n E,
      V.tiltExcessStar H p δ 0 (η ^ j * σ) T ≤ ENNReal.ofReal (lam ^ j) * A ∧ (j = 0 → T = S₀) := by
    intro j
    induction j with
    | zero => exact ⟨S₀, le_of_eq (by rw [pow_zero, one_mul, pow_zero, ENNReal.ofReal_one,
        one_mul]), fun _ => rfl⟩
    | succ j ih =>
      obtain ⟨T, hTb, -⟩ := ih
      obtain ⟨T', hT'b⟩ := hdecay (η ^ j * σ) (hrpos j) (hrσ j) T
      refine ⟨T', ?_, fun h => absurd h (Nat.succ_ne_zero j)⟩
      rw [show η ^ (j + 1) * σ = η * (η ^ j * σ) by ring, pow_succ', ENNReal.ofReal_mul hlam0.le,
        mul_assoc]
      exact hT'b.trans (mul_le_mul' le_rfl hTb)
  choose S hSb hS0 using hex
  have hE : ∀ j : ℕ, ((η ^ j * σ) ^ n)⁻¹ *
      ∫ z in closedBall (0 : E) (η ^ j * σ) ×ˢ (univ : Set (Grassmannian n E)),
        (z.2.starProjection - (S j).starProjection).hilbertSchmidtInner
          (z.2.starProjection - (S j).starProjection) ∂V.toMeasure ≤ lam ^ j * a := by
    intro j
    have h' : V.tiltExcess 0 (η ^ j * σ) (S j) ≤ ENNReal.ofReal (lam ^ j) * A :=
      (le_max_left _ _).trans (hSb j)
    rw [tiltExcess_eq_ofReal_integral V (hrpos j)
      ((closedBall_subset_closedBall (hrσ j)).trans hσU), hA,
      ← ENNReal.ofReal_mul (pow_nonneg hlam0.le j)] at h'
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hlam0.le j) ha0)).1 h'
  have hfinB : ∀ s : ℝ, s ≤ σ → V.weight (closedBall (0 : E) s) ≠ ⊤ := fun s hs =>
    V.weight_finite_on_compact _ (isCompact_closedBall 0 s)
      ((closedBall_subset_closedBall hs).trans hσU)
  have hlow : ∀ j : ℕ, cl * ω * (η ^ (j + 1) * σ) ^ n ≤
      (V.weight (closedBall (0 : E) (η ^ (j + 1) * σ))).toReal := fun j =>
    (ENNReal.ofReal_le_iff_le_toReal (hfinB _ (hrσ (j + 1)))).1
      (hdens _ (hrpos (j + 1)) (hrσ (j + 1))).1
  have hup : ∀ s : ℝ, 0 < s → s ≤ σ → (V.weight (closedBall (0 : E) s)).toReal ≤ D * s ^ n := by
    intro s hs0 hsσ
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hdens s hs0 hsσ).2.trans
      (ENNReal.ofReal_le_ofReal ?_))
    rw [hD_def]
    gcongr
    exact le_max_left _ _
  have hcons := planes_step_le V hσ0 hσU hη0 hη1.le hc0 hlam0.le hlam1.le ha0 hlow hE
  obtain ⟨Tlim, hTtail⟩ := exists_tendsto_plane (S := S) (b := 4 * (cl * ω)⁻¹ * (η ^ n)⁻¹ * a)
    (by positivity) hlam0.le hlam1 hcons
  have hTk : ∀ k : ℕ, (Tlim.starProjection - (S k).starProjection).hilbertSchmidtInner
      (Tlim.starProjection - (S k).starProjection) ≤ CII * lam ^ k * a := by
    intro k
    rw [hCII_def, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd]
    exact (hTtail k).trans_eq (by ring)
  refine ⟨Tlim, ?_, fun s hs0 hsσ => ?_⟩
  · have h0 := hTk 0
    rw [hS0 0 rfl, pow_zero, mul_one] at h0
    rw [hA, ← ENNReal.ofReal_mul hCII0.le]
    exact ENNReal.ofReal_le_ofReal h0
  · have hall := tilt_all_scales_le V Tlim hσ0 hσU hη0 hη1 hβ0.le hCII0.le ha0 hup hE
      (fun j => (hTk j).trans_eq (by ring)) hs0 hsσ
    rw [tiltExcess_eq_ofReal_integral V hs0 ((closedBall_subset_closedBall hsσ).trans hσU), hA,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hall.trans_eq (by ring))

theorem ae_hasDimensionalDensityAt_weight_of_isVarifoldOf {ℓ : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {V : Varifold n U}
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hV : V.isVarifoldOf M θ) :
    ∀ᵐ x ∂V.weight, HasDimensionalDensityAt V.weight.toOuterMeasure n (Nat.cast_nonneg n) univ x
      (ENNReal.ofReal (θ x)) := by
  rw [weight_eq_withDensity_of_isVarifoldOf hV]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (Varifold.ae_hasDimensionalDensityAt_withDensity hn V.isOpen_domain hV.1 hV.2.1)

end DifferentialGeometry.Analysis.GeometricMeasure.Allard

end
