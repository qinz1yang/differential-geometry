module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem surjective_orthogonalProjection_comp_of_close {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hBs : ∀ v w, B v w = B w v) (hBp : ∀ v, 0 ≤ B v v)
    (T : ℝ →L[ℝ] H) (hT : ∀ z, ‖z‖ ≤ ‖T z‖) {C e : ℝ} (hTC : ‖T‖ ≤ C)
    (dη : V →L[ℝ] ℝ) (hlow : ∃ w, B w w = 1 ∧ 9 / 10 < dη w)
    (hup : ∀ v, |dη v| ≤ 2 * Real.sqrt (B v v)) (D : V →L[ℝ] H)
    (hD : ∀ v, ‖D v - T (dη v)‖ ≤ e * Real.sqrt (B v v)) (he : e < 2 / 5) (heC : e ≤ C) :
    let P := T.range.orthogonalProjectionOnto.comp D
    Function.Surjective P ∧ (∀ v, ‖D v - (P v : H)‖ ≤ e * Real.sqrt (B v v)) ∧
      (∀ v, (∀ k, P k = 0 → B v k = 0) → 1 / 2 * Real.sqrt (B v v) ≤ ‖P v‖) ∧
      ∀ v, ‖P v‖ ≤ 3 * C * Real.sqrt (B v v) := by
  intro P
  have : T.range.HasOrthogonalProjection := inferInstance
  obtain ⟨w, hw1, hw⟩ := hlow
  have hνw : Real.sqrt (B w w) = 1 := by rw [hw1, Real.sqrt_one]
  have hPv : ∀ v, (P v : H) = T.range.starProjection (D v) := fun v => rfl
  have hprojT : ∀ z, T.range.starProjection (T z) = T z := fun z =>
    T.range.starProjection_mem_subspace_eq_self ⟨T z, ⟨z, rfl⟩⟩
  have hPerr : ∀ v, ‖(P v : H) - T (dη v)‖ ≤ e * Real.sqrt (B v v) := by
    intro v
    rw [hPv, ← hprojT (dη v), ← map_sub]
    exact (T.range.norm_starProjection_apply_le _).trans (hD v)
  have he0 : 0 ≤ e := by
    have h1 := hD w
    rw [hνw, mul_one] at h1
    exact (norm_nonneg _).trans h1
  have hPw : 9 / 10 - e ≤ ‖P w‖ := by
    have h1 := hPerr w
    rw [hνw, mul_one] at h1
    have h2 : 9 / 10 < ‖T (dη w)‖ := by
      have := hT (dη w)
      rw [Real.norm_eq_abs, abs_of_pos (by linarith only [hw])] at this
      exact hw.trans_le this
    have h3 := norm_sub_norm_le (T (dη w)) (T (dη w) - (P w : H))
    rw [sub_sub_cancel, norm_sub_rev] at h3
    change 9 / 10 - e ≤ ‖(P w : H)‖
    linarith only [h1, h2, h3]
  have hPw0 : (P w : H) ≠ 0 := by
    intro h
    have : ‖P w‖ = 0 := by
      change ‖(P w : H)‖ = 0
      rw [h, norm_zero]
    linarith only [this, hPw, he]
  obtain ⟨zw, hzw⟩ := (P w).2
  have hzw0 : zw ≠ 0 := by
    intro h
    apply hPw0
    rw [← hzw, h, map_zero]
  have hmult : ∀ v, ∃ t : ℝ, P v = t • P w := by
    intro v
    obtain ⟨zv, hzv⟩ := (P v).2
    refine ⟨zv / zw, Subtype.ext ?_⟩
    change (P v : H) = (zv / zw) • (P w : H)
    rw [← hzv, ← hzw, ← map_smul, smul_eq_mul, div_mul_cancel₀ _ hzw0]
  refine ⟨?_, fun v => ?_, fun v hv => ?_, fun v => ?_⟩
  · rintro ⟨y, z, rfl⟩
    refine ⟨(z / zw) • w, Subtype.ext ?_⟩
    change ((P ((z / zw) • w) : T.range) : H) = T z
    rw [map_smul]
    change (z / zw) • (P w : H) = T z
    rw [← hzw, ← map_smul, smul_eq_mul, div_mul_cancel₀ _ hzw0]
    rfl
  · rw [hPv]
    have h := Metric.infDist_le_dist_of_mem (show T (dη v) ∈ T.range from ⟨dη v, rfl⟩)
      (x := D v)
    rw [← T.range.dist_starProjection_eq_infDist, dist_eq_norm, dist_eq_norm] at h
    exact h.trans (hD v)
  · obtain ⟨t, ht⟩ := hmult v
    have hk : P (v - t • w) = 0 := by rw [map_sub, map_smul, ht, sub_self]
    have hBk := hv _ hk
    have hBvw : B v v = t * B v w := by
      rw [map_sub, map_smul, smul_eq_mul] at hBk
      exact sub_eq_zero.mp hBk
    have hBkk := hBp (v - t • w)
    have hexp : B (v - t • w) (v - t • w) = B v v - 2 * t * B v w + t ^ 2 * B w w := by
      simp only [map_sub, map_smul, sub_apply, smul_apply,
        smul_eq_mul]
      rw [hBs w v]
      ring
    rw [hexp, hw1] at hBkk
    have hsq : B v v ≤ t ^ 2 := by nlinarith only [hBkk, hBvw]
    have hν : Real.sqrt (B v v) ≤ |t| := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hnorm : ‖P v‖ = |t| * ‖P w‖ := by
      rw [ht, norm_smul, Real.norm_eq_abs]
    rw [hnorm]
    have h12 : 1 / 2 ≤ ‖P w‖ := by linarith only [hPw, he]
    calc 1 / 2 * Real.sqrt (B v v) ≤ 1 / 2 * |t| :=
          mul_le_mul_of_nonneg_left hν (by norm_num)
      _ ≤ ‖P w‖ * |t| := mul_le_mul_of_nonneg_right h12 (abs_nonneg t)
      _ = |t| * ‖P w‖ := mul_comm _ _
  · have h1 : ‖P v‖ ≤ ‖D v‖ := by
      change ‖(P v : H)‖ ≤ ‖D v‖
      rw [hPv]
      exact T.range.norm_starProjection_apply_le _
    have h2 : ‖D v‖ ≤ ‖T (dη v)‖ + e * Real.sqrt (B v v) := by
      linarith only [hD v, norm_sub_norm_le (D v) (T (dη v))]
    have h3 : ‖T (dη v)‖ ≤ C * (2 * Real.sqrt (B v v)) := by
      refine (T.le_opNorm _).trans ?_
      rw [Real.norm_eq_abs]
      exact mul_le_mul hTC (hup v) (abs_nonneg _) ((norm_nonneg _).trans hTC)
    have hν0 := Real.sqrt_nonneg (B v v)
    calc
      ‖P v‖ ≤ ‖D v‖ := h1
      _ ≤ ‖T (dη v)‖ + e * Real.sqrt (B v v) := h2
      _ ≤ C * (2 * Real.sqrt (B v v)) + C * Real.sqrt (B v v) :=
        add_le_add h3 (mul_le_mul_of_nonneg_right heC hν0)
      _ = 3 * C * Real.sqrt (B v v) := by ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem starProjection_range_bounds_of_rank_one (T : ℝ →L[ℝ] H) {C : ℝ} (hT : ∀ z : ℝ, |z| ≤ ‖T z‖)
    (hTC : ‖T‖ ≤ C) [(LinearMap.range (T : ℝ →ₗ[ℝ] H)).HasOrthogonalProjection]
    {d : H} {a e : ℝ} (hd : ‖d - T a‖ < e) :
    ‖d - (LinearMap.range (T : ℝ →ₗ[ℝ] H)).starProjection d‖ < e ∧
      ‖(LinearMap.range (T : ℝ →ₗ[ℝ] H)).starProjection d - T a‖ < e ∧
      |a| - e < ‖(LinearMap.range (T : ℝ →ₗ[ℝ] H)).starProjection d‖ ∧
      ‖(LinearMap.range (T : ℝ →ₗ[ℝ] H)).starProjection d‖ < C * |a| + e := by
  set K := LinearMap.range (T : ℝ →ₗ[ℝ] H) with hK
  have hTa : T a ∈ K := LinearMap.mem_range_self (T : ℝ →ₗ[ℝ] H) a
  have hPTa : K.starProjection (T a) = T a := (K.starProjection_eq_self_iff).mpr hTa
  have hP : K.starProjection d - T a = K.starProjection (d - T a) := by
    rw [map_sub, hPTa]
  have h2 : ‖K.starProjection d - T a‖ < e := by
    rw [hP]
    exact (K.norm_starProjection_apply_le _).trans_lt hd
  have h1 : ‖d - K.starProjection d‖ < e := by
    have hdist := K.dist_starProjection_eq_infDist d
    have hinf : Metric.infDist d (K : Set H) ≤ dist d (T a) :=
      Metric.infDist_le_dist_of_mem hTa
    rw [← dist_eq_norm, hdist]
    exact hinf.trans_lt (by rw [dist_eq_norm]; exact hd)
  have hTa_le : ‖T a‖ ≤ C * |a| := by
    have := T.le_opNorm a
    rw [Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_right hTC (abs_nonneg a))
  have hlow := hT a
  have htri1 : ‖T a‖ ≤ ‖K.starProjection d‖ + ‖K.starProjection d - T a‖ := by
    have := norm_sub_norm_le (T a) (K.starProjection d)
    rw [norm_sub_rev (T a)] at this
    linarith
  have htri2 : ‖K.starProjection d‖ ≤ ‖T a‖ + ‖K.starProjection d - T a‖ := by
    have := norm_sub_norm_le (K.starProjection d) (T a)
    linarith
  exact ⟨h1, h2, by linarith, by linarith⟩

theorem rank_one_starProjection_surjective (T : ℝ →L[ℝ] H)
    [(LinearMap.range (T : ℝ →ₗ[ℝ] H)).HasOrthogonalProjection] {V : Type*} [SMul ℝ V]
    (D : V → H) (hD : ∀ (c : ℝ) (w : V), D (c • w) = c • D w) {w₀ : V}
    (hw₀ : (LinearMap.range (T : ℝ →ₗ[ℝ] H)).starProjection (D w₀) ≠ 0) :
    ∀ k ∈ LinearMap.range (T : ℝ →ₗ[ℝ] H),
      ∃ w, (LinearMap.range (T : ℝ →ₗ[ℝ] H)).starProjection (D w) = k := by
  set K := LinearMap.range (T : ℝ →ₗ[ℝ] H) with hK
  obtain ⟨z₀, hz₀⟩ := K.starProjection_apply_mem (D w₀)
  have hz₀0 : z₀ ≠ 0 := by
    rintro rfl
    apply hw₀
    rw [← hz₀]
    exact map_zero _
  rintro k ⟨z, rfl⟩
  refine ⟨(z / z₀) • w₀, ?_⟩
  rw [hD, map_smul]
  change (z / z₀) • K.starProjection (D w₀) = T z
  rw [← hz₀]
  change (z / z₀) • T z₀ = T z
  rw [← map_smul, smul_eq_mul, div_mul_cancel₀ z hz₀0]

end DifferentialGeometry.Analysis
