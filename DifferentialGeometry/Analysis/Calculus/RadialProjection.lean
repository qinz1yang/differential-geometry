module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

def sectorMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) (z : E) : E := (ℓ z / ‖z‖) • z

def sectorInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) (w : E) : E := (‖w‖ / ℓ w) • w

theorem contDiffAt_sectorMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ℓ : E →L[ℝ] ℝ) {z : E} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (sectorMap ℓ) z := by
  unfold sectorMap
  exact ((ℓ.contDiff.contDiffAt).div (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.mpr hz)).smul
    contDiffAt_id

theorem contDiffOn_sectorMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ℓ : E →L[ℝ] ℝ) :
    ContDiffOn ℝ ∞ (sectorMap ℓ) {z : E | z ≠ 0} :=
  fun _ hz => (contDiffAt_sectorMap ℓ hz).contDiffWithinAt

theorem contDiffAt_sectorInv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ℓ : E →L[ℝ] ℝ) {w : E} (hw : w ≠ 0) (hℓ : ℓ w ≠ 0) :
    ContDiffAt ℝ ∞ (sectorInv ℓ) w := by
  unfold sectorInv
  exact ((contDiffAt_norm ℝ hw).div ℓ.contDiff.contDiffAt hℓ).smul contDiffAt_id

theorem sectorInv_sectorMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ℓ : E →L[ℝ] ℝ) {z : E} (hz : 0 < ℓ z) :
    sectorInv ℓ (sectorMap ℓ z) = z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hℓψ : ℓ (sectorMap ℓ z) = ℓ z / ‖z‖ * ℓ z := by
    rw [sectorMap, map_smul, smul_eq_mul]
  have hnψ : ‖sectorMap ℓ z‖ = ℓ z := by
    rw [sectorMap, norm_smul, Real.norm_of_nonneg (div_nonneg hz.le hzn.le)]
    field_simp
  unfold sectorInv
  rw [hnψ, hℓψ, sectorMap, smul_smul]
  rw [show ℓ z / (ℓ z / ‖z‖ * ℓ z) * (ℓ z / ‖z‖) = 1 by field_simp, one_smul]

theorem injective_fderiv_sectorMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ℓ : E →L[ℝ] ℝ) {z : E} (hz : 0 < ℓ z) :
    Function.Injective (fderiv ℝ (sectorMap ℓ) z) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hψ := contDiffAt_sectorMap ℓ hz0
  have hℓψ : 0 < ℓ (sectorMap ℓ z) := by
    have : ℓ (sectorMap ℓ z) = ℓ z / ‖z‖ * ℓ z := by
      rw [sectorMap, map_smul, smul_eq_mul]
    rw [this]; positivity
  have hψ0 : sectorMap ℓ z ≠ 0 := by intro h; rw [h] at hℓψ; simp at hℓψ
  have hχ := contDiffAt_sectorInv ℓ hψ0 hℓψ.ne'
  have hev : (sectorInv ℓ ∘ sectorMap ℓ) =ᶠ[𝓝 z] id := by
    have hopen : IsOpen {z' : E | 0 < ℓ z'} := isOpen_lt continuous_const ℓ.continuous
    filter_upwards [hopen.mem_nhds hz] with z' hz'
    exact sectorInv_sectorMap ℓ hz'
  have hcomp := fderiv_comp z (hχ.differentiableAt (by simp)) (hψ.differentiableAt (by simp))
  rw [hev.fderiv_eq, fderiv_id] at hcomp
  intro v₁ v₂ h
  have e1 : (ContinuousLinearMap.id ℝ E) v₁ =
      (fderiv ℝ (sectorInv ℓ) (sectorMap ℓ z)) (fderiv ℝ (sectorMap ℓ) z v₁) := by
    rw [hcomp]; rfl
  have e2 : (ContinuousLinearMap.id ℝ E) v₂ =
      (fderiv ℝ (sectorInv ℓ) (sectorMap ℓ z)) (fderiv ℝ (sectorMap ℓ) z v₂) := by
    rw [hcomp]; rfl
  rw [← h] at e2
  exact e1.trans e2.symm

end DifferentialGeometry.Analysis
