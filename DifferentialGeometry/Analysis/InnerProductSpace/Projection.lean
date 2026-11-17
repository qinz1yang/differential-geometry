module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import DifferentialGeometry.Analysis.Calculus.Derivative.VanishingInner

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Submodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_starProjection_comp_sub_le (Q W : Submodule ℝ H) [Q.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (a : H → H) {x z : H} (hx : x ∈ Q) (hW : W ≤ Q) {B : ℝ}
    (h : ‖a z - (x + W.starProjection (z - x))‖ ≤ B) :
    ‖Q.starProjection (a z) - (x + W.starProjection (z - x))‖ ≤ B := by
  have hmem : x + W.starProjection (z - x) ∈ Q :=
    Q.add_mem hx (hW (W.starProjection_apply_mem _))
  have hfix : Q.starProjection (x + W.starProjection (z - x)) =
      x + W.starProjection (z - x) :=
    Q.starProjection_eq_self_iff.mpr hmem
  rw [← hfix, ← map_sub]
  exact (Q.norm_starProjection_apply_le _).trans h

theorem norm_id_sub_starProjection_le (W : Submodule ℝ H) [W.HasOrthogonalProjection] :
    ‖ContinuousLinearMap.id ℝ H - W.starProjection‖ ≤ 1 := by
  rw [← Submodule.starProjection_orthogonal]
  exact Wᗮ.starProjection_norm_le

theorem norm_fderiv_starProjection_comp_sub_le (Q W : Submodule ℝ H) [Q.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] {a : H → H} {z : H} (ha : DifferentiableAt ℝ a z)
    (hW : W ≤ Q) {B : ℝ} (h : ‖fderiv ℝ a z - W.starProjection‖ ≤ B) :
    DifferentiableAt ℝ (fun y => Q.starProjection (a y)) z ∧
      ‖fderiv ℝ (fun y => Q.starProjection (a y)) z - W.starProjection‖ ≤ B := by
  have hd : HasFDerivAt (fun y => Q.starProjection (a y))
      (Q.starProjection.comp (fderiv ℝ a z)) z :=
    Q.starProjection.hasFDerivAt.comp z ha.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  have hQW : Q.starProjection.comp W.starProjection = W.starProjection := by
    ext v
    simp only [ContinuousLinearMap.comp_apply]
    exact Q.starProjection_eq_self_iff.mpr (hW (W.starProjection_apply_mem v))
  have heq : Q.starProjection.comp (fderiv ℝ a z) - W.starProjection =
      Q.starProjection.comp (fderiv ℝ a z - W.starProjection) := by
    rw [ContinuousLinearMap.comp_sub, hQW]
  rw [heq]
  calc _ ≤ ‖Q.starProjection‖ * ‖fderiv ℝ a z - W.starProjection‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * B := mul_le_mul Q.starProjection_norm_le h (norm_nonneg _) zero_le_one
    _ = B := one_mul B

theorem starProjection_comp_starProjection (Q₂ : Submodule ℝ H) [Q₂.HasOrthogonalProjection]
    (ψ' : H → ℝ) (z : H) :
    (ψ' ∘ Q₂.starProjection) (Q₂.starProjection z) = (ψ' ∘ Q₂.starProjection) z := by
  simp only [Function.comp_apply, Submodule.starProjection_eq_self_iff.mpr (Q₂.starProjection_apply_mem z)]

theorem apply_starProjection_orthogonal_ker [FiniteDimensional ℝ H] (v : H →L[ℝ] ℝ) (w : H) :
    v ((LinearMap.ker (v : H →ₗ[ℝ] ℝ))ᗮ.starProjection w) = v w := by
  have h : w - (LinearMap.ker (v : H →ₗ[ℝ] ℝ))ᗮ.starProjection w ∈
      (LinearMap.ker (v : H →ₗ[ℝ] ℝ))ᗮᗮ :=
    Submodule.sub_starProjection_mem_orthogonal w
  rw [Submodule.orthogonal_orthogonal, LinearMap.mem_ker, map_sub] at h
  have h' : v w - v ((LinearMap.ker (v : H →ₗ[ℝ] ℝ))ᗮ.starProjection w) = 0 := h
  linarith

theorem starProjection_orthogonal_ker_eq_zero_and_le_of_le [FiniteDimensional ℝ H]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (J : H →L[ℝ] W) (P : Submodule ℝ H)
    {y : H} (hy : J y = 0) (hP : P ≤ LinearMap.ker (J : H →ₗ[ℝ] W)) :
    (LinearMap.ker (J : H →ₗ[ℝ] W))ᗮ.starProjection y = 0 ∧
      P ≤ (LinearMap.ker (J : H →ₗ[ℝ] W))ᗮᗮ := by
  rw [Submodule.orthogonal_orthogonal]
  refine ⟨?_, hP⟩
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal,
    LinearMap.mem_ker]
  exact hy

theorem starProjection_orthogonal_ker_eq_and_le_of_eq_of_le [FiniteDimensional ℝ H]
    (v : H →L[ℝ] ℝ) (P : Submodule ℝ H) {x y : H} (hv : v y = v x)
    (hP : P ≤ LinearMap.ker (v : H →ₗ[ℝ] ℝ)) :
    (LinearMap.ker (v : H →ₗ[ℝ] ℝ))ᗮ.starProjection y =
        (LinearMap.ker (v : H →ₗ[ℝ] ℝ))ᗮ.starProjection x ∧
      P ≤ (LinearMap.ker (v : H →ₗ[ℝ] ℝ))ᗮᗮ := by
  have hv' : v (y - x) = 0 := by rw [map_sub, hv, sub_self]
  obtain ⟨h0, hle⟩ := starProjection_orthogonal_ker_eq_zero_and_le_of_le v P hv' hP
  refine ⟨?_, hle⟩
  rw [map_sub, sub_eq_zero] at h0
  exact h0

end Submodule

namespace InnerProductSpace.Core

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem inner_sub_left_explicit (cd : InnerProductSpace.Core ℝ V) (x y z : V) :
    cd.inner (x - y) z = cd.inner x z - cd.inner y z := by
  have hneg : cd.inner (-y) z = -cd.inner y z := by
    simpa using cd.smul_left y z (-1)
  rw [sub_eq_add_neg, cd.add_left, hneg]
  ring

private theorem inner_sub_right_explicit (cd : InnerProductSpace.Core ℝ V) (x y z : V) :
    cd.inner x (y - z) = cd.inner x y - cd.inner x z := by
  rw [DifferentialGeometry.Analysis.inner_comm cd x (y - z), inner_sub_left_explicit cd y z x,
    DifferentialGeometry.Analysis.inner_comm cd y x, DifferentialGeometry.Analysis.inner_comm cd z x]

private theorem inner_smul_left_explicit (cd : InnerProductSpace.Core ℝ V) (x y : V) (r : ℝ) :
    cd.inner (r • x) y = r * cd.inner x y := by
  simpa using cd.smul_left x y r

private theorem inner_smul_right_explicit (cd : InnerProductSpace.Core ℝ V) (x y : V) (r : ℝ) :
    cd.inner x (r • y) = r * cd.inner x y := by
  rw [DifferentialGeometry.Analysis.inner_comm cd x (r • y), cd.smul_left y x r, DifferentialGeometry.Analysis.inner_comm cd y x]
  simp

theorem inner_sub_smul_self_projection_le (cd : InnerProductSpace.Core ℝ V) (W T : V)
    (hT : 0 < cd.inner T T) :
    cd.inner (W - (cd.inner W T / cd.inner T T) • T)
        (W - (cd.inner W T / cd.inner T T) • T) ≤
      cd.inner (W - cd.inner W T • T) (W - cd.inner W T • T) := by
  let a : ℝ := cd.inner W T
  let b : ℝ := cd.inner T T
  have hb : 0 < b := by simpa [b] using hT
  have hinner (c : ℝ) : cd.inner (W - c • T) (W - c • T) =
      cd.inner W W - 2 * c * cd.inner W T + c ^ 2 * cd.inner T T := by
    simp only [inner_sub_left_explicit, inner_sub_right_explicit, inner_smul_left_explicit,
      inner_smul_right_explicit]
    rw [DifferentialGeometry.Analysis.inner_comm cd T W]
    ring
  have hdiff : cd.inner (W - a • T) (W - a • T) -
      cd.inner (W - (a / b) • T) (W - (a / b) • T) = a ^ 2 * (b - 1) ^ 2 / b := by
    rw [hinner a, hinner (a / b)]
    field_simp [ne_of_gt hb]
    ring
  have hnonneg : 0 ≤ a ^ 2 * (b - 1) ^ 2 / b := by positivity
  change cd.inner (W - (a / b) • T) (W - (a / b) • T) ≤
    cd.inner (W - a • T) (W - a • T)
  nlinarith

theorem sub_smul_self_div_eq_sub_smul_self_sqrt_inv_smul (cd : InnerProductSpace.Core ℝ V)
    (W T : V) :
    W - (cd.inner W T / cd.inner T T) • T =
      W - cd.inner W ((Real.sqrt (cd.inner T T))⁻¹ • T) •
        ((Real.sqrt (cd.inner T T))⁻¹ • T) := by
  by_cases hb : cd.inner T T = 0
  · have hT : T = 0 := cd.definite T hb
    simp [hT]
  · have hbn : 0 ≤ cd.inner T T := by simpa using cd.re_inner_nonneg T
    have hbpos : 0 < cd.inner T T := lt_of_le_of_ne hbn (Ne.symm hb)
    let s : ℝ := Real.sqrt (cd.inner T T)
    have hs : s ≠ 0 := (Real.sqrt_pos.mpr hbpos).ne'
    have hs2 : s ^ 2 = cd.inner T T := Real.sq_sqrt hbpos.le
    have hcoef : cd.inner W (s⁻¹ • T) = s⁻¹ * cd.inner W T :=
      inner_smul_right_explicit cd W T s⁻¹
    rw [hcoef, smul_smul]
    congr 1
    field_simp [hs]
    rw [show Real.sqrt (cd.inner T T) = s from rfl, ← sq, hs2]

theorem sub_smul_self_div_eq_sub_smul_self_sqrt_inv_smul_of_smul
    (cd : InnerProductSpace.Core ℝ V) (W T : V) {a : ℝ} (ha : a ≠ 0) :
    W - (cd.inner W (a • T) / cd.inner (a • T) (a • T)) • (a • T) =
      W - cd.inner W ((Real.sqrt (cd.inner T T))⁻¹ • T) •
        ((Real.sqrt (cd.inner T T))⁻¹ • T) := by
  by_cases hb : cd.inner T T = 0
  · have hT : T = 0 := cd.definite T hb
    simp [hT]
  · have hbn : 0 ≤ cd.inner T T := by simpa using cd.re_inner_nonneg T
    have hbpos : 0 < cd.inner T T := lt_of_le_of_ne hbn (Ne.symm hb)
    have hcoef : W - (cd.inner W (a • T) / cd.inner (a • T) (a • T)) • (a • T) =
        W - (cd.inner W T / cd.inner T T) • T := by
      simp only [smul_smul]
      congr 1
      rw [inner_smul_right_explicit cd W T a,
        inner_smul_left_explicit cd T (a • T) a,
        inner_smul_right_explicit cd T T a]
      field_simp [ha, ne_of_gt hbpos]
    rw [hcoef, sub_smul_self_div_eq_sub_smul_self_sqrt_inv_smul cd W T]

end InnerProductSpace.Core

namespace DifferentialGeometry.Analysis

theorem norm_sub_smul_self_projection_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W T : V) (hT : 0 < ⟪T, T⟫_ℝ) :
    ‖W - (⟪W, T⟫_ℝ / ⟪T, T⟫_ℝ) • T‖ ^ 2 ≤ ‖W - ⟪W, T⟫_ℝ • T‖ ^ 2 := by
  let cd : InnerProductSpace.Core ℝ V := InnerProductSpace.toCore
  have h := InnerProductSpace.Core.inner_sub_smul_self_projection_le cd W T
    (by simpa [cd] using hT)
  have hsq : ∀ x : V, (inner ℝ x x) = ‖x‖ ^ 2 := fun x => real_inner_self_eq_norm_sq x
  simpa only [cd, hsq] using h

theorem sub_smul_self_div_eq_sub_smul_self_sqrt_inv_smul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W T : V) :
    W - (⟪W, T⟫_ℝ / ⟪T, T⟫_ℝ) • T =
      W - ⟪W, (Real.sqrt ⟪T, T⟫_ℝ)⁻¹ • T⟫_ℝ •
        ((Real.sqrt ⟪T, T⟫_ℝ)⁻¹ • T) := by
  let cd : InnerProductSpace.Core ℝ V := InnerProductSpace.toCore
  have h := InnerProductSpace.Core.sub_smul_self_div_eq_sub_smul_self_sqrt_inv_smul cd W T
  simpa only [cd] using h

end DifferentialGeometry.Analysis
