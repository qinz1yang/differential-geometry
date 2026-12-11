module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypValid
public import DifferentialGeometry.Geometry.Hyperbolic.TriangleTrig
public import DifferentialGeometry.Geometry.Hyperbolic.CanonicalCoordinates
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic
public import DifferentialGeometry.Analysis.Complex.Circle

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypRadii

public section

set_option autoImplicit false

noncomputable section

open Complex Set Filter
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert



theorem discAngle_mem_sector {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 2) {w : ℂ} (hw : w ≠ 0)
    (h1 : 0 ≤ w.im) (h2 : (exp (-((θ : ℂ) * I)) * w).im ≤ 0) :
    0 ≤ discAngle w ∧ discAngle w ≤ θ := by
  have hre : 0 ≤ w.re := Complex.re_nonneg_of_im_exp_neg_mul_nonpos hθ hθ' h1 h2
  have hpos : 0 < ‖w‖ + w.re := Complex.pos_norm_add_re_of_re_nonneg hw hre
  have hm := Analysis.Complex.halfArg_mem ‖w‖ w.re w.im
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hp := halfArg_polar_self hw hpos
  set φ := discAngle w with hφ
  have hwim : w.im = ‖w‖ * Real.sin φ := by
    conv_lhs => rw [hp]
    rw [im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hwre : w.re = ‖w‖ * Real.cos φ := by
    conv_lhs => rw [hp]
    rw [re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hm' : φ ∈ Set.Ioo (-Real.pi) Real.pi := hm
  have hsin : 0 ≤ Real.sin φ := by
    rw [hwim] at h1
    by_contra hc
    push Not at hc
    have := mul_neg_of_pos_of_neg hn hc
    linarith
  have hφ0 : 0 ≤ φ := by
    by_contra hc
    push Not at hc
    have := Real.sin_neg_of_neg_of_neg_pi_lt hc hm'.1
    linarith
  refine ⟨hφ0, ?_⟩
  have h2' : (exp (-((θ : ℂ) * I)) * w).im = ‖w‖ * Real.sin (φ - θ) := by
    rw [DifferentialGeometry.Geometry.Hyperbolic.exp_neg_ofReal_mul_I_eq]
    simp only [mul_im, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, I_re, I_im]
    rw [hwim, hwre, Real.sin_sub]
    ring
  rw [h2'] at h2
  have hs : Real.sin (φ - θ) ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hn hc
    linarith
  by_contra hc
  push Not at hc
  have hlt : φ - θ < Real.pi := by linarith [hm'.2]
  have := Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt
  linarith

variable {σ : CompactShape}

section Hyp

variable (h : σ.curv = .hyperbolic)
include h

theorem canon_one_zero : canon σ 1 0 = tauThree σ := by
  change Geometry.Hyperbolic.canonForm (tauTwo σ) ‖Complex.diskMoebius σ.vertexTwo 0‖ = _
  rw [Complex.diskMoebius_zero_apply, norm_neg, CompactFoldHypShape.norm_vertexTwo h, ← oplus_tauTwo_tauThree h]
  exact _root_.DifferentialGeometry.Geometry.Hyperbolic.canonForm_oplus tauTwo_lt_one (by linarith [tauTwo_pos h])
    (by nlinarith [tauTwo_pos h, tauThree_pos h])

omit h in
theorem canon_two_zero : canon σ 2 0 = -tauThree σ := by
  change Geometry.Hyperbolic.canonForm (tauThree σ) ‖(0 : ℂ)‖ = _
  rw [norm_zero, Geometry.Hyperbolic.canonForm]
  simp

theorem canon_zero_zero : canon σ 0 0 = tauThree σ := by
  change Geometry.Hyperbolic.canonForm (tauOne σ) ‖Complex.diskMoebius σ.vertexOne 0‖ = _
  rw [Complex.diskMoebius_zero_apply, norm_neg, CompactFoldHypShape.norm_vertexOne h, ← oplus_tauOne_tauThree h]
  exact _root_.DifferentialGeometry.Geometry.Hyperbolic.canonForm_oplus tauOne_lt_one (by linarith [tauOne_pos h])
    (by nlinarith [tauOne_pos h, tauThree_pos h])

theorem canon_two_vertexTwo : canon σ 2 σ.vertexTwo = tauTwo σ := by
  change Geometry.Hyperbolic.canonForm (tauThree σ) ‖σ.vertexTwo‖ = _
  rw [CompactFoldHypShape.norm_vertexTwo h, ← oplus_tauTwo_tauThree h, Geometry.Hyperbolic.oplus_comm]
  exact _root_.DifferentialGeometry.Geometry.Hyperbolic.canonForm_oplus tauThree_lt_one (by linarith [tauThree_pos h])
    (by nlinarith [tauTwo_pos h, tauThree_pos h])

omit h in
theorem canon_one_vertexTwo : canon σ 1 σ.vertexTwo = -tauTwo σ := by
  change Geometry.Hyperbolic.canonForm (tauTwo σ) ‖Complex.diskMoebius σ.vertexTwo σ.vertexTwo‖ = _
  rw [Complex.diskMoebius_self, norm_zero, Geometry.Hyperbolic.canonForm]
  simp

theorem canon_two_vertexOne : canon σ 2 σ.vertexOne = tauOne σ := by
  change Geometry.Hyperbolic.canonForm (tauThree σ) ‖σ.vertexOne‖ = _
  rw [CompactFoldHypShape.norm_vertexOne h, ← oplus_tauOne_tauThree h, Geometry.Hyperbolic.oplus_comm]
  exact _root_.DifferentialGeometry.Geometry.Hyperbolic.canonForm_oplus tauThree_lt_one (by linarith [tauThree_pos h])
    (by nlinarith [tauOne_pos h, tauThree_pos h])

omit h in
theorem canon_zero_vertexOne : canon σ 0 σ.vertexOne = -tauOne σ := by
  change Geometry.Hyperbolic.canonForm (tauOne σ) ‖Complex.diskMoebius σ.vertexOne σ.vertexOne‖ = _
  rw [Complex.diskMoebius_self, norm_zero, Geometry.Hyperbolic.canonForm]
  simp

theorem canon_one_vertexOne : canon σ 1 σ.vertexOne = tauOne σ := by
  change Geometry.Hyperbolic.canonForm (tauTwo σ) ‖Complex.diskMoebius σ.vertexTwo σ.vertexOne‖ = _
  have hn : ‖Complex.diskMoebius σ.vertexTwo σ.vertexOne‖ = CompactShape.sphTOneTwo σ := by
    rw [← CompactFoldHypShape.norm_rotTwo h, CompactFoldHypShape.rotTwo_vertexOne h, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (CompactFoldHypShape.sideOneTwo_pos h)]
  rw [hn, ← oplus_tauOne_tauTwo h, Geometry.Hyperbolic.oplus_comm]
  exact _root_.DifferentialGeometry.Geometry.Hyperbolic.canonForm_oplus tauTwo_lt_one (by linarith [tauTwo_pos h])
    (by nlinarith [tauOne_pos h, tauTwo_pos h])

theorem canon_zero_vertexTwo : canon σ 0 σ.vertexTwo = tauTwo σ := by
  change Geometry.Hyperbolic.canonForm (tauOne σ) ‖Complex.diskMoebius σ.vertexOne σ.vertexTwo‖ = _
  have hn : ‖Complex.diskMoebius σ.vertexOne σ.vertexTwo‖ = CompactShape.sphTOneTwo σ := by
    rw [← CompactFoldHypShape.norm_rotOne h, CompactFoldHypShape.rotOne_vertexTwo h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (CompactFoldHypShape.sideOneTwo_pos h), _root_.Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hn, ← oplus_tauOne_tauTwo h]
  exact _root_.DifferentialGeometry.Geometry.Hyperbolic.canonForm_oplus tauOne_lt_one (by linarith [tauOne_pos h])
    (by nlinarith [tauOne_pos h, tauTwo_pos h])

theorem canon_one_add_two_nonneg {z : ℂ} (hz : z ∈ σ.triangle) :
    0 ≤ canon σ 1 z + canon σ 2 z := by
  by_cases h0 : z = 0
  · subst h0
    rw [canon_one_zero h, canon_two_zero]
    simp
  by_cases h2 : z = σ.vertexTwo
  · subst h2
    rw [canon_one_vertexTwo, canon_two_vertexTwo h]
    simp
  have hd := mem_domZeroThree h hz h0 h2
  rw [canon_add_canon_zero_three h hd]
  exact mul_nonneg (sq_nonneg _) (cofZeroThree_pos h hd).le

theorem canon_zero_add_two_nonneg {z : ℂ} (hz : z ∈ σ.triangle) :
    0 ≤ canon σ 0 z + canon σ 2 z := by
  by_cases h0 : z = 0
  · subst h0
    rw [canon_zero_zero h, canon_two_zero]
    simp
  by_cases h1 : z = σ.vertexOne
  · subst h1
    rw [canon_zero_vertexOne, canon_two_vertexOne h]
    simp
  have hd := mem_domOneThree h hz h0 h1
  rw [canon_add_canon_one_three h hd]
  exact mul_nonneg (sq_nonneg _) (cofOneThree_pos h hd).le

theorem canon_zero_add_one_nonneg {z : ℂ} (hz : z ∈ σ.triangle) :
    0 ≤ canon σ 0 z + canon σ 1 z := by
  by_cases h1 : z = σ.vertexOne
  · subst h1
    rw [canon_zero_vertexOne, canon_one_vertexOne h]
    simp
  by_cases h2 : z = σ.vertexTwo
  · subst h2
    rw [canon_zero_vertexTwo h, canon_one_vertexTwo]
    simp
  have hd := mem_domOneTwo h hz h1 h2
  rw [CompactFoldHypBridges.canon_add_canon_side_two h hd]
  exact mul_nonneg (sq_nonneg _) (CompactFoldHypBridges.cofTwo_pos h hd).le

omit h in
theorem discAngle_mem {z : ℂ} (hz : z ∈ σ.triangle) (h0 : z ≠ 0) :
    0 ≤ discAngle z ∧ discAngle z ≤ σ.θ₃ :=
  discAngle_mem_sector (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape.θ₃_le σ) h0 (CompactFoldHypShape.sector_three hz).1 (CompactFoldHypShape.sector_three hz).2

theorem blendThree_ge_of_cornerOne {w δ e : ℝ} (hw : 0 < w) (hδ : 0 < δ) (he : δ ≤ e)
    {z : ℂ} (hz : z ∈ σ.triangle) (h0 : z ≠ 0) (hc : canon σ 0 z ≤ -e) :
    w ≤ blendThree σ w δ z := by
  have hs := canon_zero_add_one_nonneg h hz
  have hd := discAngle_mem hz h0
  have hθ := CompactShape.θ₃_pos σ
  have h1 : -1 ≤ 2 * discAngle z / σ.θ₃ - 1 := by
    have : 0 ≤ 2 * discAngle z / σ.θ₃ := div_nonneg (by linarith [hd.1]) hθ.le
    linarith
  have h2 : 2 * w ≤ w / δ * (canon σ 1 z - canon σ 0 z) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith
  unfold blendThree
  nlinarith

theorem blendThree_le_of_cornerTwo {w δ e : ℝ} (hw : 0 < w) (hδ : 0 < δ) (he : δ ≤ e)
    {z : ℂ} (hz : z ∈ σ.triangle) (h0 : z ≠ 0) (hc : canon σ 1 z ≤ -e) :
    blendThree σ w δ z ≤ -w := by
  have hs := canon_zero_add_one_nonneg h hz
  have hd := discAngle_mem hz h0
  have hθ := CompactShape.θ₃_pos σ
  have h1 : 2 * discAngle z / σ.θ₃ - 1 ≤ 1 := by
    have : 2 * discAngle z / σ.θ₃ ≤ 2 := by
      rw [div_le_iff₀ hθ]
      linarith
    linarith
  have h2 : w / δ * (canon σ 1 z - canon σ 0 z) ≤ -(2 * w) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
    nlinarith
  unfold blendThree
  nlinarith

end Hyp



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
