module

public import DifferentialGeometry.Analysis.Integration.Measure.Affine
public import DifferentialGeometry.Analysis.Integration.PlaneScaling
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Affine
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integral_sq_mul_comp_add_smul (f : E → ℝ) (b : E) {a : ℝ} (ha : a ≠ 0) (s : Set E) :
    (∫ x in (fun y => b + a • y) ⁻¹' s, a ^ 2 * f (b + a • x)) =
      |a| ^ (2 - (Module.finrank ℝ E : ℝ)) * ∫ x in s, f x := by
  let e : E ≃ᵐ E := (MeasurableEquiv.smul₀ a ha).trans (MeasurableEquiv.addLeft b)
  have hmap : (volume.restrict (e ⁻¹' s)).map e =
      ENNReal.ofReal |(a ^ Module.finrank ℝ E)⁻¹| • volume.restrict s := by
    have he : (e : E → E) = fun x => b + a • x := rfl
    rw [he]
    exact Measure.map_add_smul_restrict_addHaar volume b ha s
  change (∫ x in e ⁻¹' s, a ^ 2 * f (e x)) =
    |a| ^ (2 - (Module.finrank ℝ E : ℝ)) * ∫ x in s, f x
  rw [integral_const_mul, ← integral_map_equiv e, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  have hpow : |a| ^ (2 - (Module.finrank ℝ E : ℝ)) =
      a ^ 2 * |(a ^ Module.finrank ℝ E)⁻¹| := by
    rw [Real.rpow_sub (abs_pos.mpr ha), Real.rpow_two, Real.rpow_natCast,
      abs_inv, abs_pow, sq_abs, div_eq_mul_inv]
  rw [hpow]
  ring

variable {F : Type*} [AddCommMonoid F] [Module ℝ F]

theorem integral_dirichletEnergy_comp_add_smul
    (A : E → F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (G : E → F) (b : E) {a : ℝ} (ha : a ≠ 0) (s : Set E) :
    (∫ x in (fun y => b + a • y) ⁻¹' s,
      A (b + a • x) (a • G (b + a • x)) (a • G (b + a • x))) =
      |a| ^ (2 - (Module.finrank ℝ E : ℝ)) * ∫ x in s, A x (G x) (G x) := by
  have h := integral_sq_mul_comp_add_smul (fun x => A x (G x) (G x)) b ha s
  rw [← h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem sum_integral_weak_metric_compAddSmul
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι}
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) Ω)
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) {a : ℝ} (ha : a ≠ 0)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    (∑ j : Fin 2, ∫ x in (fun y => b + a • y) ⁻¹' S,
      A (w (b + a • x))
        (WithLp.toLp 2 (fun i => ((hw i).compAddSmul b ha).weakGrad x j))
        (WithLp.toLp 2 (fun i => ((hw i).compAddSmul b ha).weakGrad x j))) =
    ∑ j : Fin 2, ∫ x in S, A (w x)
      (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) := by
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [DeGiorgi.weakGrad_column_compAddSmul]
  let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
    fun x => LinearMap.mk₂ ℝ (fun u v => A (w x) u v) (by simp) (by simp) (by simp) (by simp)
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι :=
    fun x => WithLp.toLp 2 (fun i => (hw i).weakGrad x j)
  have h_exp : (2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) = 0 := by
    simp [finrank_euclideanSpace, Fintype.card_fin]
  simpa only [h_exp, Real.rpow_zero, one_mul, B, G, LinearMap.mk₂_apply] using
    integral_dirichletEnergy_comp_add_smul (A := B) (G := G) b ha S

omit [Fintype ι] in
theorem integral_sum_weak_metric_compAddSmul
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι}
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) Ω)
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) {a : ℝ} (ha : a ≠ 0)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    (∫ x in (fun y => b + a • y) ⁻¹' S,
      ∑ j : Fin 2, A (w (b + a • x))
        (WithLp.toLp 2 (fun i => ((hw i).compAddSmul b ha).weakGrad x j))
        (WithLp.toLp 2 (fun i => ((hw i).compAddSmul b ha).weakGrad x j))) =
    ∫ x in S, ∑ j : Fin 2, A (w x)
      (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) := by
  simp_rw [DeGiorgi.weakGrad_column_compAddSmul]
  have h_exp : (2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) = 0 := by
    simp [finrank_euclideanSpace, Fintype.card_fin]
  have h := integral_sq_mul_comp_add_smul (f := fun x => ∑ j : Fin 2, A (w x)
    (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
    (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) b ha S
  rw [h_exp, Real.rpow_zero, one_mul] at h
  rw [← h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring

end DifferentialGeometry.Analysis

end

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

omit [Fintype ι] in
theorem weak_replacement_minimality_comp_add_smul_center
    {Ω : Set V} {w : V → F}
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) Ω)
    {K : Set F} (A : F → F →L[ℝ] F →L[ℝ] ℝ)
    (b : V) {R c : ℝ} (hc : 0 < c)
    (hmin : ∀ (q : V → F)
      (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (Metric.ball b c)),
      (∀ᵐ x ∂volume.restrict (Metric.ball b c), q x ∈ K) →
      (q =ᵐ[volume.restrict (Metric.ball b c \ Metric.closedBall b R)] w) →
      (∑ j : Fin 2, ∫ x in Metric.closedBall b R, A (w x)
        (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
      ∑ j : Fin 2, ∫ x in Metric.closedBall b R, A (q x)
        (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)))
    (q : V → F)
    (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (Metric.ball 0 1))
    (hqK : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), q x ∈ K)
    (hqw : q =ᵐ[volume.restrict (Metric.ball (0 : V) 1 \ Metric.closedBall 0 (R / c))]
      (fun x => w (b + c • x))) :
    (∑ j : Fin 2, ∫ x in Metric.closedBall (0 : V) (R / c), A (w (b + c • x))
      (WithLp.toLp 2 (fun i => ((hw i).compAddSmul b hc.ne').weakGrad x j))
      (WithLp.toLp 2 (fun i => ((hw i).compAddSmul b hc.ne').weakGrad x j))) ≤
    ∑ j : Fin 2, ∫ x in Metric.closedBall (0 : V) (R / c), A (q x)
      (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)) := by
  have hcne : c ≠ 0 := hc.ne'
  let qb : V → F := fun x => q (-c⁻¹ • b + c⁻¹ • x)
  have hcenter : -c⁻¹ • b + c⁻¹ • b = (0 : V) := by simp only [neg_smul, neg_add_cancel]
  have hpre : (fun x : V => -c⁻¹ • b + c⁻¹ • x) ⁻¹' Metric.ball 0 1 = Metric.ball b c := by
    rw [← hcenter, preimage_add_smul_ball_plane _ b (inv_pos.mpr hc)]
    simp only [div_inv_eq_mul, one_mul]
  have hsub : Metric.ball b c ⊆
      (fun x : V => -c⁻¹ • b + c⁻¹ • x) ⁻¹' Metric.ball 0 1 := by rw [hpre]
  let hqb (i : ι) : DeGiorgi.MemW1pWitness 2 (fun x => qb x i) (Metric.ball b c) :=
    DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hsub
      ((hq i).compAddSmul (-c⁻¹ • b) (inv_ne_zero hcne))
  have hqbK : ∀ᵐ x ∂volume.restrict (Metric.ball b c), qb x ∈ K := by
    have ht := (quasiMeasurePreserving_add_smul_restrict volume (-c⁻¹ • b)
      (inv_ne_zero hcne) (Metric.ball (0 : V) 1)).ae hqK
    rwa [hpre] at ht
  have hpreC : (fun x : V => -c⁻¹ • b + c⁻¹ • x) ⁻¹'
      (Metric.ball 0 1 \ Metric.closedBall 0 (R / c)) =
      Metric.ball b c \ Metric.closedBall b R := by
    rw [preimage_sdiff, hpre, ← hcenter,
      preimage_add_smul_closedBall_plane _ b (inv_pos.mpr hc)]
    rw [div_inv_eq_mul, div_mul_cancel₀ R hcne]
  have hqbw : qb =ᵐ[volume.restrict (Metric.ball b c \ Metric.closedBall b R)] w := by
    have ht := (quasiMeasurePreserving_add_smul_restrict volume (-c⁻¹ • b)
      (inv_ne_zero hcne) (Metric.ball (0 : V) 1 \ Metric.closedBall 0 (R / c))).ae hqw
    rw [hpreC] at ht
    filter_upwards [ht] with x hx
    have hcanc : b + c • (-c⁻¹ • b + c⁻¹ • x) = x := by
      simp only [neg_smul, smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hcne, one_smul]
      abel
    simpa only [qb, hcanc] using hx
  have hcomp := hmin
    qb hqb hqbK hqbw
  have hew := sum_integral_weak_metric_compAddSmul hw A b hcne (Metric.closedBall b R)
  have heq := sum_integral_weak_metric_compAddSmul hq A (-c⁻¹ • b) (inv_ne_zero hcne)
    (Metric.closedBall (0 : V) (R / c))
  have hpreW : (fun x : V => b + c • x) ⁻¹' Metric.closedBall b R =
      Metric.closedBall (0 : V) (R / c) := by
    simpa only [smul_zero, add_zero] using preimage_add_smul_closedBall_plane b 0 hc R
  rw [hpreW] at hew
  have hpreQ : (fun x : V => -c⁻¹ • b + c⁻¹ • x) ⁻¹'
      Metric.closedBall (0 : V) (R / c) = Metric.closedBall b R := by
    rw [← hcenter, preimage_add_smul_closedBall_plane _ b (inv_pos.mpr hc),
      div_inv_eq_mul, div_mul_cancel₀ R hcne]
  rw [hpreQ] at heq
  have heq' : (∑ j : Fin 2, ∫ x in Metric.closedBall b R, A (qb x)
      (WithLp.toLp 2 (fun i => (hqb i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hqb i).weakGrad x j))) =
      ∑ j : Fin 2, ∫ x in Metric.closedBall (0 : V) (R / c), A (q x)
        (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)) := by
    simpa only [hqb, DeGiorgi.MemW1pWitness.restrict, qb, zero_add] using heq
  exact hew.trans_le (hcomp.trans_eq heq')

end DifferentialGeometry.Analysis

end

end

section

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Metric
open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem preimage_affine_ball_self
    (b : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    (fun x : EuclideanSpace ℝ (Fin 2) => b + r • x) ⁻¹' ball b r = ball 0 1 := by
  ext x
  simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos hr, sub_zero]
  rw [mul_lt_iff_lt_one_right hr]

theorem integral_quadratic_weakGrad_compAddSmul_ball
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m)}
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) Ω)
    (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (j : Fin 2) :
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      A (b + r • x)
        (WithLp.toLp 2 (fun i => ((hw i).compAddSmul b hr.ne').weakGrad x j))
        (WithLp.toLp 2 (fun i => ((hw i).compAddSmul b hr.ne').weakGrad x j))) =
      ∫ x in ball b r,
        A x (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) := by
  let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
    fun x => LinearMap.mk₂ ℝ (fun u v => A x u v) (by simp) (by simp) (by simp) (by simp)
  have h := integral_dirichletEnergy_comp_add_smul B
    (fun x => WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) b hr.ne' (ball b r)
  rw [preimage_affine_ball_self b hr] at h
  rw [show (2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) = 0 by
    simp [finrank_euclideanSpace, Fintype.card_fin], Real.rpow_zero, one_mul] at h
  simpa only [B, LinearMap.mk₂_apply, DeGiorgi.weakGrad_column_compAddSmul] using h

end DifferentialGeometry.Analysis

end

end
