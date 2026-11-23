module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldEuclidCorners
public import DifferentialGeometry.Geometry.Euclidean.EuclideanTriangleGroup
public import DifferentialGeometry.Geometry.Euclidean.EuclidShapeFold
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Complex.Trigonometric
public import DifferentialGeometry.Analysis.Real.TrigBounds
public import DifferentialGeometry.Analysis.Real.SqrtBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Geometry.Euclidean.EuclidShape

open DifferentialGeometry.Geometry.Euclidean

variable (σ : Geometry.Euclidean.EuclidShape)

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.sinSum : ℝ := Real.sin σ.θ₁ + Real.sin σ.θ₂ + Real.sin σ.θ₃

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.inradius : ℝ := Real.sin σ.θ₁ * Real.sin σ.θ₂ * Real.sin σ.θ₃ / σ.sinSum

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.incenter : ℂ :=
  ((Real.sin σ.θ₁ / σ.sinSum : ℝ) : ℂ) * σ.vertexOne +
    ((Real.sin σ.θ₂ / σ.sinSum : ℝ) : ℂ) * σ.vertexTwo

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.sinSum_pos : 0 < σ.sinSum := by
  have := σ.sin_θ₁_pos
  have := σ.sin_θ₂_pos
  have := σ.sin_θ₃_pos
  unfold Geometry.Euclidean.EuclidShape.sinSum
  positivity

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.inradius_pos : 0 < σ.inradius := by
  have := σ.sin_θ₁_pos
  have := σ.sin_θ₂_pos
  have := σ.sin_θ₃_pos
  have := σ.sinSum_pos
  unfold Geometry.Euclidean.EuclidShape.inradius
  positivity

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.inradius_le_radOne : σ.inradius ≤ σ.radOne := by
  have hS := σ.sinSum_pos
  have hL := σ.lawOfCosines_one
  have h1 := _root_.Real.sin_le_one σ.θ₁
  have hc := σ.cos_θ₁_nonneg
  have h2 := σ.sin_θ₂_pos
  have h3 := σ.sin_θ₃_pos
  have key : 2 * (Real.sin σ.θ₁ * Real.sin σ.θ₂ * Real.sin σ.θ₃) ≤
      (Real.sin σ.θ₂ + Real.sin σ.θ₃ - Real.sin σ.θ₁) * σ.sinSum := by
    unfold Geometry.Euclidean.EuclidShape.sinSum
    nlinarith [mul_pos h2 h3]
  rw [Geometry.Euclidean.EuclidShape.inradius, Geometry.Euclidean.EuclidShape.radOne, div_le_iff₀ hS]
  linarith

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.inradius_le_radTwo : σ.inradius ≤ σ.radTwo := by
  have hS := σ.sinSum_pos
  have hL := σ.lawOfCosines_two
  have h2 := _root_.Real.sin_le_one σ.θ₂
  have hc := σ.cos_θ₂_nonneg
  have h1 := σ.sin_θ₁_pos
  have h3 := σ.sin_θ₃_pos
  have key : 2 * (Real.sin σ.θ₁ * Real.sin σ.θ₂ * Real.sin σ.θ₃) ≤
      (Real.sin σ.θ₃ + Real.sin σ.θ₁ - Real.sin σ.θ₂) * σ.sinSum := by
    unfold Geometry.Euclidean.EuclidShape.sinSum
    nlinarith [mul_pos h1 h3]
  rw [Geometry.Euclidean.EuclidShape.inradius, Geometry.Euclidean.EuclidShape.radTwo, div_le_iff₀ hS]
  linarith

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.inradius_le_radThree : σ.inradius ≤ σ.radThree := by
  have hS := σ.sinSum_pos
  have hL := σ.lawOfCosines_three
  have h3 := _root_.Real.sin_le_one σ.θ₃
  have hc := σ.cos_θ₃_nonneg
  have h1 := σ.sin_θ₁_pos
  have h2 := σ.sin_θ₂_pos
  have key : 2 * (Real.sin σ.θ₁ * Real.sin σ.θ₂ * Real.sin σ.θ₃) ≤
      (Real.sin σ.θ₁ + Real.sin σ.θ₂ - Real.sin σ.θ₃) * σ.sinSum := by
    unfold Geometry.Euclidean.EuclidShape.sinSum
    nlinarith [mul_pos h1 h2]
  rw [Geometry.Euclidean.EuclidShape.inradius, Geometry.Euclidean.EuclidShape.radThree, div_le_iff₀ hS]
  linarith

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.two_inradius_lt_altitudeThree : 2 * σ.inradius < Real.sin σ.θ₁ * Real.sin σ.θ₂ := by
  have hS := σ.sinSum_pos
  have he := σ.sin_θ₃_eq
  have h1 := σ.sin_θ₁_pos
  have h2 := σ.sin_θ₂_pos
  have hc1 := Geometry.Euclidean.EuclidShape.cos_lt_one_aux σ.θ₁_pos σ.θ₁_le
  have hc2 := Real.cos_le_one σ.θ₂
  have hlt : Real.sin σ.θ₃ < Real.sin σ.θ₁ + Real.sin σ.θ₂ := by
    rw [he]
    nlinarith [mul_pos h2 (by linarith : 0 < 1 - Real.cos σ.θ₁), mul_nonneg h1.le
      (by linarith : 0 ≤ 1 - Real.cos σ.θ₂)]
  rw [Geometry.Euclidean.EuclidShape.inradius, mul_div_assoc', div_lt_iff₀ hS]
  unfold Geometry.Euclidean.EuclidShape.sinSum
  nlinarith [mul_pos h1 h2]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.inradius_lt_half : σ.inradius < 1 / 2 := by
  have h := σ.two_inradius_lt_altitudeThree
  have := _root_.Real.sin_le_one σ.θ₁
  have := _root_.Real.sin_le_one σ.θ₂
  have := σ.sin_θ₁_pos
  have := σ.sin_θ₂_pos
  nlinarith

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.incenter_re : σ.incenter.re = (Real.sin σ.θ₁ * (Real.sin σ.θ₂ * Real.cos σ.θ₃) +
    Real.sin σ.θ₂ * Real.sin σ.θ₁) / σ.sinSum := by
  simp only [incenter, add_re, re_ofReal_mul, σ.vertexOne_re, show σ.vertexTwo.re = Real.sin σ.θ₁ from Complex.ofReal_re _]
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.incenter_im : σ.incenter.im =
    Real.sin σ.θ₁ * (Real.sin σ.θ₂ * Real.sin σ.θ₃) / σ.sinSum := by
  simp only [incenter, add_im, im_ofReal_mul, σ.vertexOne_im, σ.vertexTwo_im, mul_zero,
    add_zero]
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.wallSide_zero_incenter : σ.wallSide 0 σ.incenter = σ.inradius := by
  rw [Geometry.Euclidean.EuclidShape.wallSide_zero_apply, Geometry.Euclidean.EuclidShape.incenter_im, Geometry.Euclidean.EuclidShape.inradius]
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.wallSide_one_incenter : σ.wallSide 1 σ.incenter = σ.inradius := by
  have hS := σ.sinSum_pos.ne'
  rw [Geometry.Euclidean.EuclidShape.wallSide_one_apply, Geometry.Euclidean.EuclidShape.incenter_re, Geometry.Euclidean.EuclidShape.incenter_im, Geometry.Euclidean.EuclidShape.inradius]
  field_simp
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.wallSide_two_incenter : σ.wallSide 2 σ.incenter = σ.inradius := by
  have hS := σ.sinSum_pos.ne'
  have he := σ.sin_θ₁_eq
  rw [Geometry.Euclidean.EuclidShape.wallSide_two_apply, Geometry.Euclidean.EuclidShape.incenter_re, Geometry.Euclidean.EuclidShape.incenter_im, Geometry.Euclidean.EuclidShape.inradius]
  field_simp
  unfold Geometry.Euclidean.EuclidShape.sinSum
  rw [he]
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.rotTwo_incenter_re : (σ.rotTwo σ.incenter).re = σ.radTwo := by
  have hS := σ.sinSum_pos.ne'
  have h2 := Real.sin_sq_add_cos_sq σ.θ₂
  have h3 := Real.sin_sq_add_cos_sq σ.θ₃
  have key : 2 * (-(Real.cos σ.θ₂) * (Real.sin σ.θ₁ * Real.sin σ.θ₂ * Real.cos σ.θ₃ +
      Real.sin σ.θ₂ * Real.sin σ.θ₁) + Real.cos σ.θ₂ * Real.sin σ.θ₁ * σ.sinSum +
      Real.sin σ.θ₂ * (Real.sin σ.θ₁ * Real.sin σ.θ₂ * Real.sin σ.θ₃)) =
      (Real.sin σ.θ₃ + Real.sin σ.θ₁ - Real.sin σ.θ₂) * σ.sinSum := by
    unfold Geometry.Euclidean.EuclidShape.sinSum
    rw [σ.sin_θ₁_eq]
    linear_combination (2 * Real.cos σ.θ₂ * Real.sin σ.θ₃ ^ 2 - Real.cos σ.θ₃ ^ 2 +
      2 * Real.cos σ.θ₃ * Real.sin σ.θ₂ * Real.sin σ.θ₃ + 1) * h2 +
      (Real.cos σ.θ₂ ^ 2 - 1) * h3
  rw [Geometry.Euclidean.EuclidShape.rotTwo_re_eq, Geometry.Euclidean.EuclidShape.incenter_re, Geometry.Euclidean.EuclidShape.incenter_im, Geometry.Euclidean.EuclidShape.radTwo]
  field_simp
  linear_combination key

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.rotTwo_incenter : σ.rotTwo σ.incenter = (σ.radTwo : ℂ) + (σ.inradius : ℂ) * I := by
  apply Complex.ext
  · rw [Geometry.Euclidean.EuclidShape.rotTwo_incenter_re]
    simp
  · change σ.wallSide 2 σ.incenter = _
    rw [Geometry.Euclidean.EuclidShape.wallSide_two_incenter]
    simp

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.lensWidth : ℝ := σ.inradius / 16

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.switchTop : ℝ := σ.inradius / 8

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.cornerShrink : ℝ := σ.inradius / 64

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.coreRadius : ℝ := σ.inradius - σ.inradius / 32

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.coreMargin : ℝ := σ.inradius / 128

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.norm_sq_sub_incenter (z : ℂ) : ‖z - σ.incenter‖ ^ 2 =
    ((σ.rotTwo z).re - σ.radTwo) ^ 2 + (σ.wallSide 2 z - σ.inradius) ^ 2 := by
  rw [σ.norm_sub_eq_rotTwo, Geometry.Euclidean.EuclidShape.rotTwo_incenter, _root_.DifferentialGeometry.Geometry.sq_norm_complex]
  simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, sub_im, add_im, mul_im]
  change _ = _ + ((σ.rotTwo z).im - σ.inradius) ^ 2
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.tangential_bound {z : ℂ} (hz : z ∈ σ.triangle) {y : ℝ} (hy : σ.wallSide 2 z = y)
    (h1 : σ.radOne - σ.cornerShrink ≤ ‖z - σ.vertexOne‖)
    (h2 : σ.radTwo - σ.cornerShrink ≤ ‖z - σ.vertexTwo‖) :
    ((σ.rotTwo z).re - σ.radTwo) ^ 2 ≤
      (σ.cornerShrink + y ^ 2 / (σ.inradius - σ.cornerShrink)) ^ 2 := by
  have hρ := σ.inradius_pos
  have hr1 := σ.inradius_le_radOne
  have hr2 := σ.inradius_le_radTwo
  have hδρ : σ.cornerShrink < σ.inradius := by unfold Geometry.Euclidean.EuclidShape.cornerShrink; linarith
  have hδ0 : 0 ≤ σ.cornerShrink := by unfold Geometry.Euclidean.EuclidShape.cornerShrink; positivity
  obtain ⟨hX0, hX1⟩ := σ.re_rotTwo_mem hz
  have hs := σ.radOne_add_radTwo
  have hB : 0 ≤ σ.cornerShrink + y ^ 2 / (σ.inradius - σ.cornerShrink) := by
    have : 0 ≤ y ^ 2 / (σ.inradius - σ.cornerShrink) := div_nonneg (sq_nonneg _) (by linarith)
    linarith
  rcases le_total (σ.rotTwo z).re σ.radTwo with hu | hu
  · have hd : (σ.radTwo - σ.cornerShrink) ^ 2 ≤
        (σ.radTwo - (σ.radTwo - (σ.rotTwo z).re)) ^ 2 + y ^ 2 := by
      have := σ.norm_sq_sub_vertexTwo z
      rw [hy] at this
      have hnn : 0 ≤ σ.radTwo - σ.cornerShrink := by linarith
      have := pow_le_pow_left₀ hnn h2 2
      nlinarith
    have hv := DifferentialGeometry.Analysis.Real.le_add_sq_div_of_sub_sq_le hr2 hδρ
      (by linarith) hd
    have hv0 : 0 ≤ σ.radTwo - (σ.rotTwo z).re := by linarith
    nlinarith
  · have hd : (σ.radOne - σ.cornerShrink) ^ 2 ≤
        (σ.radOne - ((σ.rotTwo z).re - σ.radTwo)) ^ 2 + y ^ 2 := by
      have := σ.norm_sq_sub_vertexOne z
      rw [hy] at this
      have hnn : 0 ≤ σ.radOne - σ.cornerShrink := by linarith
      have := pow_le_pow_left₀ hnn h1 2
      have e : σ.radOne - ((σ.rotTwo z).re - σ.radTwo) = Real.sin σ.θ₃ - (σ.rotTwo z).re := by
        linarith
      rw [e]
      nlinarith
    have hv := DifferentialGeometry.Analysis.Real.le_add_sq_div_of_sub_sq_le hr1 hδρ
      (by linarith) hd
    have hv0 : 0 ≤ (σ.rotTwo z).re - σ.radTwo := by linarith
    nlinarith

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.lensArc_mem_core {z : ℂ} (hz : z ∈ σ.triangle) (hw : σ.wallSide 2 z = σ.lensWidth)
    (h1 : σ.radOne - σ.cornerShrink ≤ ‖z - σ.vertexOne‖)
    (h2 : σ.radTwo - σ.cornerShrink ≤ ‖z - σ.vertexTwo‖) :
    ‖z - σ.incenter‖ < σ.coreRadius - σ.coreMargin := by
  have hρ := σ.inradius_pos
  have ht := σ.tangential_bound hz hw h1 h2
  have hsq := σ.norm_sq_sub_incenter z
  rw [hw] at hsq
  have hc : 0 < σ.coreRadius - σ.coreMargin := by unfold Geometry.Euclidean.EuclidShape.coreRadius Geometry.Euclidean.EuclidShape.coreMargin; linarith
  have e : σ.cornerShrink + σ.lensWidth ^ 2 / (σ.inradius - σ.cornerShrink) =
      σ.inradius * (1 / 64 + 1 / 252) := by
    unfold Geometry.Euclidean.EuclidShape.cornerShrink Geometry.Euclidean.EuclidShape.lensWidth
    field_simp
    ring
  rw [e] at ht
  have key : ‖z - σ.incenter‖ ^ 2 < (σ.coreRadius - σ.coreMargin) ^ 2 := by
    rw [hsq]
    unfold Geometry.Euclidean.EuclidShape.lensWidth Geometry.Euclidean.EuclidShape.coreRadius Geometry.Euclidean.EuclidShape.coreMargin
    nlinarith [mul_pos hρ hρ]
  exact lt_of_pow_lt_pow_left₀ 2 hc.le key

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.switchWindow_mem_core {z : ℂ} (hz : z ∈ σ.triangle)
    (hlo : σ.lensWidth ≤ σ.wallSide 2 z) (hhi : σ.wallSide 2 z ≤ σ.switchTop)
    (h1 : σ.radOne - σ.cornerShrink ≤ ‖z - σ.vertexOne‖)
    (h2 : σ.radTwo - σ.cornerShrink ≤ ‖z - σ.vertexTwo‖) :
    ‖z - σ.incenter‖ < σ.coreRadius - σ.coreMargin := by
  have hρ := σ.inradius_pos
  have ht := σ.tangential_bound hz rfl h1 h2
  have hsq := σ.norm_sq_sub_incenter z
  have hc : 0 < σ.coreRadius - σ.coreMargin := by unfold Geometry.Euclidean.EuclidShape.coreRadius Geometry.Euclidean.EuclidShape.coreMargin; linarith
  have hy0 : 0 ≤ σ.wallSide 2 z := le_trans (by unfold Geometry.Euclidean.EuclidShape.lensWidth; positivity) hlo
  have hyb : σ.wallSide 2 z ^ 2 ≤ σ.switchTop ^ 2 := pow_le_pow_left₀ hy0 hhi 2
  have hδρ : 0 < σ.inradius - σ.cornerShrink := by unfold Geometry.Euclidean.EuclidShape.cornerShrink; linarith
  have hB : σ.cornerShrink + σ.wallSide 2 z ^ 2 / (σ.inradius - σ.cornerShrink) ≤
      σ.inradius * (1 / 64 + 1 / 63) := by
    have : σ.wallSide 2 z ^ 2 / (σ.inradius - σ.cornerShrink) ≤
        σ.switchTop ^ 2 / (σ.inradius - σ.cornerShrink) :=
      div_le_div_of_nonneg_right hyb hδρ.le
    have e : σ.cornerShrink + σ.switchTop ^ 2 / (σ.inradius - σ.cornerShrink) =
        σ.inradius * (1 / 64 + 1 / 63) := by
      unfold Geometry.Euclidean.EuclidShape.cornerShrink Geometry.Euclidean.EuclidShape.switchTop
      field_simp
      ring
    linarith
  have hB0 : 0 ≤ σ.cornerShrink + σ.wallSide 2 z ^ 2 / (σ.inradius - σ.cornerShrink) :=
    add_nonneg (by unfold Geometry.Euclidean.EuclidShape.cornerShrink; positivity) (div_nonneg (sq_nonneg _) hδρ.le)
  have ht' : ((σ.rotTwo z).re - σ.radTwo) ^ 2 ≤ (σ.inradius * (1 / 64 + 1 / 63)) ^ 2 :=
    le_trans ht (pow_le_pow_left₀ hB0 hB 2)
  have hy1 : (σ.wallSide 2 z - σ.inradius) ^ 2 ≤ (σ.inradius - σ.lensWidth) ^ 2 := by
    have : σ.wallSide 2 z ≤ σ.inradius := le_trans hhi (by unfold Geometry.Euclidean.EuclidShape.switchTop; linarith)
    nlinarith
  have key : ‖z - σ.incenter‖ ^ 2 < (σ.coreRadius - σ.coreMargin) ^ 2 := by
    rw [hsq]
    unfold Geometry.Euclidean.EuclidShape.lensWidth Geometry.Euclidean.EuclidShape.coreRadius Geometry.Euclidean.EuclidShape.coreMargin at *
    nlinarith [mul_pos hρ hρ]
  exact lt_of_pow_lt_pow_left₀ 2 hc.le key

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.shape236_radThree_div_inradius :
    Geometry.Euclidean.EuclidShape.shape236.radThree / Geometry.Euclidean.EuclidShape.shape236.inradius = 2 + Real.sqrt 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  simp only [Geometry.Euclidean.EuclidShape.radThree, Geometry.Euclidean.EuclidShape.inradius, Geometry.Euclidean.EuclidShape.sinSum, Geometry.Euclidean.EuclidShape.shape236_θ₁, Geometry.Euclidean.EuclidShape.shape236_θ₂, Geometry.Euclidean.EuclidShape.shape236_θ₃,
    Real.sin_pi_div_two, Real.sin_pi_div_three, Real.sin_pi_div_six]
  field_simp
  nlinarith [h3]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.shape236_design_profile_violation :
    1 < Geometry.Euclidean.EuclidShape.shape236.radThree / Geometry.Euclidean.EuclidShape.shape236.inradius / 2 := by
  rw [Geometry.Euclidean.EuclidShape.shape236_radThree_div_inradius]
  have : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end DifferentialGeometry.Geometry.Euclidean.EuclidShape

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

end DifferentialGeometry.Topology.ThreeManifold.Seifert
