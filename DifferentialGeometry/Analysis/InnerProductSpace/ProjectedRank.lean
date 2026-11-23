module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem exists_coeff_of_near_orthonormal_basis {z₁ z₂ : ℝ²} {δ : ℝ} (hδ : δ ≤ 1 / 5)
    (h₁ : ‖z₁ - EuclideanSpace.single 0 1‖ ≤ δ) (h₂ : ‖z₂ - EuclideanSpace.single 1 1‖ ≤ δ)
    (z : ℝ²) : ∃ a b : ℝ, a • z₁ + b • z₂ = z ∧ |a| + |b| ≤ 2 * ‖z‖ := by
  have hlow : ∀ a b : ℝ, |a| + |b| ≤ 2 * ‖a • z₁ + b • z₂‖ := by
    intro a b
    have hab : ‖a • (EuclideanSpace.single 0 1 : ℝ²) + b • EuclideanSpace.single 1 1‖ =
        Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
    have hsq : 7 / 10 * (|a| + |b|) ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|), abs_nonneg a, abs_nonneg b]
    have herr : ‖a • (z₁ - EuclideanSpace.single 0 1) + b • (z₂ - EuclideanSpace.single 1 1)‖ ≤
        δ * (|a| + |b|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg a, abs_nonneg b, norm_nonneg (z₁ - EuclideanSpace.single 0 1),
        norm_nonneg (z₂ - EuclideanSpace.single 1 1)]
    have hsplit : a • z₁ + b • z₂ =
        (a • (EuclideanSpace.single 0 1 : ℝ²) + b • EuclideanSpace.single 1 1) +
          (a • (z₁ - EuclideanSpace.single 0 1) + b • (z₂ - EuclideanSpace.single 1 1)) := by
      simp only [smul_sub]
      abel
    have htri := norm_sub_norm_le
      (a • (EuclideanSpace.single 0 1 : ℝ²) + b • EuclideanSpace.single 1 1)
      (-(a • (z₁ - EuclideanSpace.single 0 1) + b • (z₂ - EuclideanSpace.single 1 1)))
    rw [sub_neg_eq_add, ← hsplit, norm_neg, hab] at htri
    have hs0 : 0 ≤ |a| + |b| := by positivity
    nlinarith
  let Lm : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun c => c 0 • z₁ + c 1 • z₂
      map_add' := fun c d => by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun r c => by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  have hLm : ∀ c, Lm c = c 0 • z₁ + c 1 • z₂ := fun c => rfl
  have hinj : Function.Injective Lm := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h := hlow (c 0) (c 1)
    rw [← hLm, hc, norm_zero, mul_zero] at h
    have h0 : c 0 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (c 1)])
      (abs_nonneg _))
    have h1 : c 1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (c 0)])
      (abs_nonneg _))
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp hinj) z
  refine ⟨c 0, c 1, by rw [← hLm, hc], ?_⟩
  have h := hlow (c 0) (c 1)
  rwa [← hLm, hc] at h

theorem abs_form_le_of_unit {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hBs : ∀ v w, B v w = B w v) (hBp : ∀ v, 0 ≤ B v v) {w : V}
    (hw : B w w = 1) (v : V) : |B v w| ≤ Real.sqrt (B v v) := by
  have h := hBp (v - B v w • w)
  have hexp : B (v - B v w • w) (v - B v w • w) = B v v - (B v w) ^ 2 := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [hBs w v, hw]
    ring
  rw [hexp] at h
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

theorem surjective_orthogonal_projection_comp_of_c1_close {V H : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hBs : ∀ v w, B v w = B w v) (hBp : ∀ v, 0 ≤ B v v)
    (T : ℝ² →L[ℝ] H) (hT : ∀ z, ‖z‖ ≤ ‖T z‖) {C d e : ℝ} (hTC : ‖T‖ ≤ C)
    (dη : V →L[ℝ] ℝ²) (hlow : ∀ ξ : ℝ², ‖ξ‖ = 1 → ∃ w, B w w = 1 ∧ ‖dη w - ξ‖ ≤ d)
    (hup : ∀ v, ‖dη v‖ ≤ 2 * Real.sqrt (B v v)) (D : V →L[ℝ] H)
    (hD : ∀ v, ‖D v - T (dη v)‖ ≤ e * Real.sqrt (B v v)) (hde : d + e ≤ 1 / 5) (heC : e ≤ C) :
    let P := T.range.orthogonalProjectionOnto.comp D
    Function.Surjective P ∧ (∀ v, ‖D v - (P v : H)‖ ≤ e * Real.sqrt (B v v)) ∧
      (∀ v, (∀ k, P k = 0 → B v k = 0) → 1 / 2 * Real.sqrt (B v v) ≤ ‖P v‖) ∧
      ∀ v, ‖P v‖ ≤ 3 * C * Real.sqrt (B v v) := by
  intro P
  have hPv : ∀ v, (P v : H) = T.range.starProjection (D v) := fun v => rfl
  have hprojT : ∀ z, T.range.starProjection (T z) = T z := fun z =>
    T.range.starProjection_mem_subspace_eq_self ⟨T z, ⟨z, rfl⟩⟩
  have hPerr : ∀ v, ‖(P v : H) - T (dη v)‖ ≤ e * Real.sqrt (B v v) := by
    intro v
    rw [hPv, ← hprojT (dη v), ← map_sub]
    exact (T.range.norm_starProjection_apply_le _).trans (hD v)
  have hS : ∀ v, ∃ z : ℝ², T z = (P v : H) ∧ ‖z - dη v‖ ≤ e * Real.sqrt (B v v) := by
    intro v
    obtain ⟨z, hz⟩ := (P v).2
    have hz' : T z = (P v : H) := hz
    refine ⟨z, hz', (hT _).trans ?_⟩
    rw [map_sub, hz']
    exact hPerr v
  have he1 : ‖(EuclideanSpace.single 0 1 : ℝ²)‖ = 1 := by simp
  have he2 : ‖(EuclideanSpace.single 1 1 : ℝ²)‖ = 1 := by simp
  obtain ⟨w₁, hw₁, hdw₁⟩ := hlow _ he1
  obtain ⟨w₂, hw₂, hdw₂⟩ := hlow _ he2
  obtain ⟨z₁, hTz₁, hz₁⟩ := hS w₁
  obtain ⟨z₂, hTz₂, hz₂⟩ := hS w₂
  rw [hw₁, Real.sqrt_one, mul_one] at hz₁
  rw [hw₂, Real.sqrt_one, mul_one] at hz₂
  have hn₁ : ‖z₁ - EuclideanSpace.single 0 1‖ ≤ d + e := by
    have h := norm_sub_le_norm_sub_add_norm_sub z₁ (dη w₁) (EuclideanSpace.single 0 1)
    linarith
  have hn₂ : ‖z₂ - EuclideanSpace.single 1 1‖ ≤ d + e := by
    have h := norm_sub_le_norm_sub_add_norm_sub z₂ (dη w₂) (EuclideanSpace.single 1 1)
    linarith
  have hcoef := exists_coeff_of_near_orthonormal_basis hde hn₁ hn₂
  have hpre : ∀ z : ℝ², ∃ a b : ℝ, (P (a • w₁ + b • w₂) : H) = T z ∧ |a| + |b| ≤ 2 * ‖z‖ := by
    intro z
    obtain ⟨a, b, hab, hs⟩ := hcoef z
    refine ⟨a, b, ?_, hs⟩
    rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
      ← hTz₁, ← hTz₂, ← map_smul, ← map_smul, ← map_add, hab]
  refine ⟨?_, fun v => ?_, fun v hv => ?_, fun v => ?_⟩
  · rintro ⟨y, z, rfl⟩
    obtain ⟨a, b, hab, -⟩ := hpre z
    exact ⟨a • w₁ + b • w₂, Subtype.ext hab⟩
  · rw [hPv]
    have h := Metric.infDist_le_dist_of_mem (show T (dη v) ∈ T.range from ⟨dη v, rfl⟩)
      (x := D v)
    rw [← T.range.dist_starProjection_eq_infDist, dist_eq_norm, dist_eq_norm] at h
    exact h.trans (hD v)
  · obtain ⟨z, hz, -⟩ := hS v
    obtain ⟨a, b, hab, hs⟩ := hpre z
    have hk : P (v - (a • w₁ + b • w₂)) = 0 := by
      apply Subtype.ext
      rw [map_sub, Submodule.coe_sub, hab, hz, sub_self]
      rfl
    have hBk := hv _ hk
    have hBvv : B v v = a * B v w₁ + b * B v w₂ := by
      rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hBk
      linarith
    have hc₁ := abs_form_le_of_unit B hBs hBp hw₁ v
    have hc₂ := abs_form_le_of_unit B hBs hBp hw₂ v
    set ν := Real.sqrt (B v v) with hν
    have hν0 : 0 ≤ ν := Real.sqrt_nonneg _
    have hνsq : ν ^ 2 = B v v := Real.sq_sqrt (hBp v)
    have hPz : ‖z‖ ≤ ‖P v‖ := by
      have h := hT z
      rw [hz] at h
      exact h
    have hbound : ν ^ 2 ≤ (|a| + |b|) * ν := by
      rw [hνsq, hBvv]
      have h1 : a * B v w₁ ≤ |a| * ν := by
        calc a * B v w₁ ≤ |a * B v w₁| := le_abs_self _
          _ = |a| * |B v w₁| := abs_mul _ _
          _ ≤ |a| * ν := mul_le_mul_of_nonneg_left hc₁ (abs_nonneg _)
      have h2 : b * B v w₂ ≤ |b| * ν := by
        calc b * B v w₂ ≤ |b * B v w₂| := le_abs_self _
          _ = |b| * |B v w₂| := abs_mul _ _
          _ ≤ |b| * ν := mul_le_mul_of_nonneg_left hc₂ (abs_nonneg _)
      linarith
    rcases hν0.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact norm_nonneg _
    · have hle : ν ≤ |a| + |b| := by
        by_contra hcon
        have hcon := lt_of_not_ge hcon
        have := mul_lt_mul_of_pos_right hcon hpos
        nlinarith
      linarith
  · have h1 : ‖P v‖ ≤ ‖D v‖ := by
      change ‖(P v : H)‖ ≤ ‖D v‖
      rw [hPv]
      exact T.range.norm_starProjection_apply_le _
    have h2 : ‖D v‖ ≤ ‖T (dη v)‖ + e * Real.sqrt (B v v) := by
      linarith [hD v, norm_sub_norm_le (D v) (T (dη v))]
    have h3 : ‖T (dη v)‖ ≤ C * (2 * Real.sqrt (B v v)) :=
      (T.le_opNorm _).trans (mul_le_mul hTC (hup v) (norm_nonneg _) ((norm_nonneg _).trans hTC))
    have hν0 := Real.sqrt_nonneg (B v v)
    nlinarith

theorem norm_orthogonal_projection_le_of_scaled {H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [AddCommGroup T] [Module ℝ T] [TopologicalSpace T] (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] (D : T →L[ℝ] H) {c : ℝ} (hc : 0 < c) (v : T) {eg n : ℝ}
    (h : ‖c • D v - ((W.orthogonalProjectionOnto.comp (c • D)) v : H)‖ ≤
      eg * Real.sqrt (c ^ 2 * n)) :
    ‖(ContinuousLinearMap.id ℝ H - W.starProjection) (D v)‖ ≤ eg * Real.sqrt n := by
  have hs : Real.sqrt (c ^ 2 * n) = c * Real.sqrt n := by
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have heq : (ContinuousLinearMap.id ℝ H - W.starProjection) (D v) =
      c⁻¹ • (c • D v - ((W.orthogonalProjectionOnto.comp (c • D)) v : H)) := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.comp_apply, map_smul, Submodule.coe_smul]
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, one_smul]
    rfl
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
  calc c⁻¹ * ‖c • D v - ((W.orthogonalProjectionOnto.comp (c • D)) v : H)‖ ≤
      c⁻¹ * (eg * Real.sqrt (c ^ 2 * n)) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)
    _ = eg * Real.sqrt n := by
      rw [hs]
      field_simp

end DifferentialGeometry.Analysis
