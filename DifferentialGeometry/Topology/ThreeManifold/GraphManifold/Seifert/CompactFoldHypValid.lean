module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypCornerWalls
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic
public import DifferentialGeometry.Analysis.Complex.PolarJacobian
public import DifferentialGeometry.Analysis.Complex.CircleRotation
public import DifferentialGeometry.Geometry.Hyperbolic.CanonicalCoordinates
public import DifferentialGeometry.Geometry.Hyperbolic.TriangleTrig
public import DifferentialGeometry.Analysis.Calculus.Derivative
public import DifferentialGeometry.Analysis.Complex.Circle

public section

set_option autoImplicit false

noncomputable section

open Complex Set Filter
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypValid



variable {σ : CompactShape}

section Hyp

variable (h : σ.curv = .hyperbolic)
include h

theorem modOne_polar {z : ℂ} (hz : z ∈ CompactFoldHypRadii.domOneTwo σ)
    (hpos2 : 0 < CompactFoldHypBridges.modOne σ z - ((CompactFoldHypBridges.bridgeTwo σ z).re - 3 / 2)) :
    CompactFoldHypBridges.bridgeTwo σ z = ((3 / 2 : ℝ) : ℂ) + (CompactFoldHypBridges.modOne σ z : ℂ) *
      exp ((angleTwoAtOne σ z : ℂ) * I) := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domOneTwo hz
  have hS : 0 < CompactFoldHypBridges.modOne σ z := by linarith [(CompactFoldHypBridges.modOne_mem h hz1).1]
  have hn : ‖CompactFoldHypBridges.bridgeTwo σ z - ((3 / 2 : ℝ) : ℂ)‖ = CompactFoldHypBridges.modOne σ z := by
    rw [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by push_cast; ring]
    exact (CompactFoldHypBridges.norm_bridgeTwo h hz).1
  exact DifferentialGeometry.Analysis.Complex.polar_of_norm_sub_negHalfArg hS hn hpos2

theorem hpos_two_at_one {z : ℂ} (hz : z ∈ CompactFoldHypRadii.domOneTwo σ) :
    0 < CompactFoldHypBridges.modOne σ z - ((CompactFoldHypBridges.bridgeTwo σ z).re - 3 / 2) := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domOneTwo hz
  have := abs_lt.1 (abs_re_bridgeTwo_lt h hz)
  linarith [(CompactFoldHypBridges.modOne_mem h hz1).1]

theorem hpos_two_at_two {z : ℂ} (hz : z ∈ CompactFoldHypRadii.domOneTwo σ) :
    0 < CompactFoldHypBridges.modTwo σ z + ((CompactFoldHypBridges.bridgeTwo σ z).re + 3 / 2) := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domOneTwo hz
  have := abs_lt.1 (abs_re_bridgeTwo_lt h hz)
  linarith [(CompactFoldHypBridges.modTwo_mem h hz1).1]

theorem hpos_one_at_one {z : ℂ} (hz : ‖z‖ < 1) :
    0 < CompactFoldHypBridges.modOne σ z + ((CompactFoldHypBridges.bridgeOne σ z).re - 3 / 2) := by
  have := three_halves_lt_re_bridgeOne h hz
  linarith [(CompactFoldHypBridges.modOne_mem h hz).1]

theorem hpos_zero_at_two {z : ℂ} (hz : ‖z‖ < 1) :
    0 < CompactFoldHypBridges.modTwo σ z - ((CompactFoldHypBridges.bridgeZero σ z).re + 3 / 2) := by
  have := re_bridgeZero_lt h hz
  linarith [(CompactFoldHypBridges.modTwo_mem h hz).1]

theorem hpos_one_at_three {z : ℂ} (hz : ‖z‖ < 1) :
    0 < CompactFoldHypBridges.modThree σ z + (CompactFoldHypBridges.bridgeOne σ z).re := by
  have := CompactFoldHypBridges.re_bridgeOne_pos h hz
  linarith [(CompactFoldHypBridges.modThree_mem h hz).1]

theorem hpos_zero_at_three {z : ℂ} (hz : ‖z‖ < 1) :
    0 < CompactFoldHypBridges.modThree σ z - (CompactFoldHypBridges.bridgeZero σ z).re := by
  have := CompactFoldHypBridges.re_bridgeZero_neg h hz
  linarith [(CompactFoldHypBridges.modThree_mem h hz).1]

theorem det_fderiv_bridgeTwo_pos {z : ℂ} (hz : z ∈ CompactFoldHypRadii.domOneTwo σ)
    (hψ' : 0 < ‖exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z‖ +
      (exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).re) :
    0 < (fderiv ℝ (CompactFoldHypBridges.bridgeTwo σ) z).det := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domOneTwo hz
  have hv1 := CompactFoldHypShape.norm_vertexOne_lt_one h
  have hne := (CompactFoldHypBridges.hd_ne_zero_of_domOneTwo h hz).2
  have hd0 : 0 < CompactFoldHypRadii.hd σ 0 z := lt_of_le_of_ne (CompactFoldHypRadii.hd_nonneg 0 z) (Ne.symm hne)
  have hd1 := CompactFoldHypRadii.hd_lt_one h 0 hz1
  have t0 := CompactFoldHypRadii.tauOne_pos h
  have t1 := CompactFoldHypRadii.tauOne_lt_one (σ := σ)
  have hD : 1 - CompactFoldHypRadii.hd σ 0 z * CompactFoldHypRadii.tauOne σ ≠ 0 := by nlinarith
  have hev : CompactFoldHypBridges.bridgeTwo σ =ᶠ[𝓝 z] fun u => ((3 / 2 : ℝ) : ℂ) +
      ((fun ϖ => 3 / 2 + compactProfileSlope * Geometry.Hyperbolic.canonForm (CompactFoldHypRadii.tauOne σ) ϖ) (CompactFoldHypRadii.hd σ 0 u) : ℂ) *
        exp ((angleTwoAtOne σ u : ℂ) * I) := by
    filter_upwards [(CompactFoldHypBridges.isOpen_domOneTwo h).mem_nhds hz] with u hu
    exact modOne_polar h hu (hpos_two_at_one h hu)
  rw [hev.fderiv_eq]
  have hS : HasDerivAt (fun ϖ => 3 / 2 + compactProfileSlope * Geometry.Hyperbolic.canonForm (CompactFoldHypRadii.tauOne σ) ϖ)
      (compactProfileSlope * ((1 - CompactFoldHypRadii.tauOne σ ^ 2) / (1 - CompactFoldHypRadii.hd σ 0 z * CompactFoldHypRadii.tauOne σ) ^ 2))
      (CompactFoldHypRadii.hd σ 0 z) :=
    ((Geometry.Hyperbolic.hasDerivAt_canonForm hD).const_mul _).const_add _
  obtain ⟨D, hD0, hΘγ⟩ := exists_hasDerivAt_angleTwoAtOne h hz (hpos_two_at_one h hz) hψ'
  have hρ : DifferentiableAt ℝ (CompactFoldHypRadii.hd σ 0) z :=
    (CompactFoldHypBridges.contDiffAt_hd h 0 hz1 hne).differentiableAt (by simp)
  have hΘd : DifferentiableAt ℝ (angleTwoAtOne σ) z :=
    (contDiffAt_angleTwoAtOne h hz (hpos_two_at_one h hz)).differentiableAt (by simp)
  have hργ : ∀ᶠ t in 𝓝 (0 : ℝ), CompactFoldHypRadii.hd σ 0 (hcirc σ.vertexOne z t) = CompactFoldHypRadii.hd σ 0 z :=
    Eventually.of_forall fun t => hd_hcirc h 0 hz1 t
  have hm0 : Complex.diskMoebius σ.vertexOne z ≠ 0 := norm_ne_zero_iff.1 hne
  have hρN : HasDerivAt (fun t : ℝ => CompactFoldHypRadii.hd σ 0 (z + t * hrad σ.vertexOne z)) (CompactFoldHypRadii.hd σ 0 z) 0 :=
    hasDerivAt_norm_mob_hrad hv1 hz1 hm0
  have key := Analysis.det_fderiv_polar (c := ((3 / 2 : ℝ) : ℂ)) hS hρ hΘd
    (hasDerivAt_hcirc hv1 hz1) (hcirc_zero hv1 hz1) hργ hΘγ hρN (HasDerivAt.comp_ray hΘd)
  rw [Complex.cross_I_mul] at key
  have hN : 0 < ‖hrad σ.vertexOne z‖ ^ 2 := by
    have := norm_pos_iff.2 (hrad_ne_zero hv1 hz1 hm0)
    positivity
  have hS0 : 0 < 3 / 2 + compactProfileSlope * Geometry.Hyperbolic.canonForm (CompactFoldHypRadii.tauOne σ) (CompactFoldHypRadii.hd σ 0 z) := by
    have := CompactFoldHypBridges.modOne_mem h hz1
    rw [modOne_eq_radial] at this
    linarith [this.1]
  have hS' : 0 < compactProfileSlope * ((1 - CompactFoldHypRadii.tauOne σ ^ 2) / (1 - CompactFoldHypRadii.hd σ 0 z * CompactFoldHypRadii.tauOne σ) ^ 2) := by
    have : 0 < 1 - CompactFoldHypRadii.tauOne σ ^ 2 := by nlinarith
    unfold compactProfileSlope
    positivity
  exact Real.pos_of_mul_eq_pos hN key (by positivity)

theorem bridgeOne_polar {z : ℂ} (hz : z ∈ CompactFoldHypRadii.domOneThree σ) :
    CompactFoldHypBridges.bridgeOne σ z = ((0 : ℝ) : ℂ) + (CompactFoldHypBridges.modThree σ z : ℂ) * exp ((angleOneAtThree σ z : ℂ) * I) := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domOneThree hz
  have hS : 0 < CompactFoldHypBridges.modThree σ z := by linarith [(CompactFoldHypBridges.modThree_mem h hz1).1]
  have hn : ‖CompactFoldHypBridges.bridgeOne σ z - ((0 : ℝ) : ℂ)‖ = CompactFoldHypBridges.modThree σ z := by
    rw [ofReal_zero, sub_zero]
    exact (CompactFoldHypBridges.norm_bridgeOne h hz).1
  have e := DifferentialGeometry.Geometry.Euclidean.polar_of_norm_sub_halfArg hS hn (by rw [sub_zero]; exact hpos_one_at_three h hz1)
  rw [sub_zero] at e
  exact e

theorem det_fderiv_bridgeOne_pos {z : ℂ} (hz : z ∈ CompactFoldHypRadii.domOneThree σ) :
    0 < (fderiv ℝ (CompactFoldHypBridges.bridgeOne σ) z).det := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domOneThree hz
  have h00 : ‖(0 : ℂ)‖ < 1 := by simp
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (CompactFoldHypBridges.hd_ne_zero_of_domOneThree h hz).1
  have hd0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have t0 := CompactFoldHypRadii.tauThree_pos h
  have t1 := CompactFoldHypRadii.tauThree_lt_one (σ := σ)
  have hD : 1 - ‖z‖ * CompactFoldHypRadii.tauThree σ ≠ 0 := by nlinarith
  have hev : CompactFoldHypBridges.bridgeOne σ =ᶠ[𝓝 z] fun u => ((0 : ℝ) : ℂ) +
      ((fun ϖ => 3 - compactProfileSlope * Geometry.Hyperbolic.canonForm (CompactFoldHypRadii.tauThree σ) ϖ) ((fun v : ℂ => ‖v‖) u) : ℂ) *
        exp ((angleOneAtThree σ u : ℂ) * I) := by
    filter_upwards [(CompactFoldHypBridges.isOpen_domOneThree h).mem_nhds hz] with u hu
    exact bridgeOne_polar h hu
  rw [hev.fderiv_eq]
  have hS : HasDerivAt (fun ϖ => 3 - compactProfileSlope * Geometry.Hyperbolic.canonForm (CompactFoldHypRadii.tauThree σ) ϖ)
      (-(compactProfileSlope * ((1 - CompactFoldHypRadii.tauThree σ ^ 2) / (1 - ‖z‖ * CompactFoldHypRadii.tauThree σ) ^ 2))) ‖z‖ :=
    ((Geometry.Hyperbolic.hasDerivAt_canonForm hD).const_mul _).const_sub _
  obtain ⟨D, hD0, hΘγ⟩ := exists_hasDerivAt_angleOneAtThree h hz (hpos_one_at_three h hz1)
  have hnc : ContDiffAt ℝ ∞ (fun u : ℂ => ‖u‖) z := contDiffAt_norm ℝ hz0
  have hρ : DifferentiableAt ℝ (fun u : ℂ => ‖u‖) z := hnc.differentiableAt (by simp)
  have hΘd : DifferentiableAt ℝ (angleOneAtThree σ) z :=
    (contDiffAt_angleOneAtThree h hz (hpos_one_at_three h hz1)).differentiableAt (by simp)
  have hργ : ∀ᶠ t in 𝓝 (0 : ℝ), ‖hcirc 0 z t‖ = ‖z‖ :=
    Eventually.of_forall fun t => by rw [hcirc_zero_left, Complex.norm_mul_exp_I]
  have hm0 : Complex.diskMoebius 0 z ≠ 0 := by rwa [Complex.diskMoebius_zero]
  have hρN : HasDerivAt (fun t : ℝ => ‖z + t * hrad 0 z‖) ‖z‖ 0 := by
    have := hasDerivAt_norm_mob_hrad h00 hz1 hm0
    simp only [Complex.diskMoebius_zero] at this
    exact this
  have key := Analysis.det_fderiv_polar (c := ((0 : ℝ) : ℂ)) hS hρ hΘd
    (hasDerivAt_hcirc h00 hz1) (hcirc_zero h00 hz1) hργ hΘγ hρN (HasDerivAt.comp_ray hΘd)
  rw [Complex.cross_I_mul] at key
  have hN : 0 < ‖hrad 0 z‖ ^ 2 := by
    have := norm_pos_iff.2 (hrad_ne_zero h00 hz1 hm0)
    positivity
  have hS0 : 0 < 3 - compactProfileSlope * Geometry.Hyperbolic.canonForm (CompactFoldHypRadii.tauThree σ) ‖z‖ := by
    have := CompactFoldHypBridges.modThree_mem h hz1
    rw [modThree_eq_radial] at this
    linarith [this.1]
  have hS' : 0 < compactProfileSlope * ((1 - CompactFoldHypRadii.tauThree σ ^ 2) / (1 - ‖z‖ * CompactFoldHypRadii.tauThree σ) ^ 2) := by
    have : 0 < 1 - CompactFoldHypRadii.tauThree σ ^ 2 := by nlinarith
    unfold compactProfileSlope
    positivity
  have hpos : 0 < (3 - compactProfileSlope * Geometry.Hyperbolic.canonForm (CompactFoldHypRadii.tauThree σ) ‖z‖) *
      -(compactProfileSlope * ((1 - CompactFoldHypRadii.tauThree σ ^ 2) / (1 - ‖z‖ * CompactFoldHypRadii.tauThree σ) ^ 2)) * D * ‖z‖ := by
    have := mul_pos_of_neg_of_neg (neg_neg_of_pos hS') hD0
    have := mul_pos hS0 this
    nlinarith
  exact Real.pos_of_mul_eq_pos hN key hpos

theorem bridgeZero_polar {z : ℂ} (hz : z ∈ CompactFoldHypRadii.domZeroThree σ) :
    CompactFoldHypBridges.bridgeZero σ z = ((0 : ℝ) : ℂ) + (CompactFoldHypBridges.modThree σ z : ℂ) * exp ((angleZeroAtThree σ z : ℂ) * I) := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domZeroThree hz
  have hS : 0 < CompactFoldHypBridges.modThree σ z := by linarith [(CompactFoldHypBridges.modThree_mem h hz1).1]
  have hn : ‖CompactFoldHypBridges.bridgeZero σ z - ((0 : ℝ) : ℂ)‖ = CompactFoldHypBridges.modThree σ z := by
    rw [ofReal_zero, sub_zero]
    exact (CompactFoldHypBridges.norm_bridgeZero h hz).1
  have e := DifferentialGeometry.Analysis.Complex.polar_of_norm_sub_negHalfArg hS hn (by rw [sub_zero]; exact hpos_zero_at_three h hz1)
  rw [sub_zero] at e
  exact e

theorem det_fderiv_bridgeZero_pos {z : ℂ} (hz : z ∈ CompactFoldHypRadii.domZeroThree σ) :
    0 < (fderiv ℝ (CompactFoldHypBridges.bridgeZero σ) z).det := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domZeroThree hz
  have h00 : ‖(0 : ℂ)‖ < 1 := by simp
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (CompactFoldHypBridges.hd_ne_zero_of_domZeroThree h hz).1
  have hd0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have t0 := CompactFoldHypRadii.tauThree_pos h
  have t1 := CompactFoldHypRadii.tauThree_lt_one (σ := σ)
  have hD : 1 - ‖z‖ * CompactFoldHypRadii.tauThree σ ≠ 0 := by nlinarith
  have hev : CompactFoldHypBridges.bridgeZero σ =ᶠ[𝓝 z] fun u => ((0 : ℝ) : ℂ) +
      ((fun ϖ => 3 - compactProfileSlope * Geometry.Hyperbolic.canonForm (CompactFoldHypRadii.tauThree σ) ϖ) ((fun v : ℂ => ‖v‖) u) : ℂ) *
        exp ((angleZeroAtThree σ u : ℂ) * I) := by
    filter_upwards [(CompactFoldHypBridges.isOpen_domZeroThree h).mem_nhds hz] with u hu
    exact bridgeZero_polar h hu
  rw [hev.fderiv_eq]
  have hS : HasDerivAt (fun ϖ => 3 - compactProfileSlope * Geometry.Hyperbolic.canonForm (CompactFoldHypRadii.tauThree σ) ϖ)
      (-(compactProfileSlope * ((1 - CompactFoldHypRadii.tauThree σ ^ 2) / (1 - ‖z‖ * CompactFoldHypRadii.tauThree σ) ^ 2))) ‖z‖ :=
    ((Geometry.Hyperbolic.hasDerivAt_canonForm hD).const_mul _).const_sub _
  obtain ⟨D, hD0, hΘγ⟩ := exists_hasDerivAt_angleZeroAtThree h hz (hpos_zero_at_three h hz1)
  have hnc : ContDiffAt ℝ ∞ (fun u : ℂ => ‖u‖) z := contDiffAt_norm ℝ hz0
  have hρ : DifferentiableAt ℝ (fun u : ℂ => ‖u‖) z := hnc.differentiableAt (by simp)
  have hΘd : DifferentiableAt ℝ (angleZeroAtThree σ) z :=
    (contDiffAt_angleZeroAtThree h hz (hpos_zero_at_three h hz1)).differentiableAt (by simp)
  have hργ : ∀ᶠ t in 𝓝 (0 : ℝ), ‖hcirc 0 z t‖ = ‖z‖ :=
    Eventually.of_forall fun t => by rw [hcirc_zero_left, Complex.norm_mul_exp_I]
  have hm0 : Complex.diskMoebius 0 z ≠ 0 := by rwa [Complex.diskMoebius_zero]
  have hρN : HasDerivAt (fun t : ℝ => ‖z + t * hrad 0 z‖) ‖z‖ 0 := by
    have := hasDerivAt_norm_mob_hrad h00 hz1 hm0
    simp only [Complex.diskMoebius_zero] at this
    exact this
  have key := Analysis.det_fderiv_polar (c := ((0 : ℝ) : ℂ)) hS hρ hΘd
    (hasDerivAt_hcirc h00 hz1) (hcirc_zero h00 hz1) hργ hΘγ hρN (HasDerivAt.comp_ray hΘd)
  rw [Complex.cross_I_mul] at key
  have hN : 0 < ‖hrad 0 z‖ ^ 2 := by
    have := norm_pos_iff.2 (hrad_ne_zero h00 hz1 hm0)
    positivity
  have hS0 : 0 < 3 - compactProfileSlope * Geometry.Hyperbolic.canonForm (CompactFoldHypRadii.tauThree σ) ‖z‖ := by
    have := CompactFoldHypBridges.modThree_mem h hz1
    rw [modThree_eq_radial] at this
    linarith [this.1]
  have hS' : 0 < compactProfileSlope * ((1 - CompactFoldHypRadii.tauThree σ ^ 2) / (1 - ‖z‖ * CompactFoldHypRadii.tauThree σ) ^ 2) := by
    have : 0 < 1 - CompactFoldHypRadii.tauThree σ ^ 2 := by nlinarith
    unfold compactProfileSlope
    positivity
  have hpos : 0 < (3 - compactProfileSlope * Geometry.Hyperbolic.canonForm (CompactFoldHypRadii.tauThree σ) ‖z‖) *
      -(compactProfileSlope * ((1 - CompactFoldHypRadii.tauThree σ ^ 2) / (1 - ‖z‖ * CompactFoldHypRadii.tauThree σ) ^ 2)) * D * ‖z‖ := by
    have := mul_pos_of_neg_of_neg (neg_neg_of_pos hS') hD0
    have := mul_pos hS0 this
    nlinarith
  exact Real.pos_of_mul_eq_pos hN key hpos

theorem rotOne_ne_zero {z : ℂ} (hz : ‖z‖ < 1) (h1 : z ≠ σ.vertexOne) : σ.rotOne z ≠ 0 := by
  intro h0
  apply h1
  rw [CompactFoldHypShape.rotOne_eq_mul_mob h] at h0
  have hm := (mul_eq_zero.1 h0).resolve_left (neg_ne_zero.2 (Complex.exp_ne_zero _))
  rw [← mobInv_mob (CompactFoldHypShape.normSq_vertexOne_ne_one h)
    (one_sub_conj_mul_ne_zero (CompactFoldHypShape.norm_vertexOne_lt_one h) hz), hm]
  simp [mobInv]

theorem valid_one {z : ℂ} (hz : z ∈ σ.triangle) (h1 : z ≠ σ.vertexOne) :
    0 < ‖σ.rotOne z‖ + (σ.rotOne z).re ∧
      0 < ‖exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z‖ + (exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).re ∧
      0 ≤ (exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).re := by
  have hz1 := CompactFoldHypShape.norm_lt_one_of_mem h hz
  have hs := CompactFoldHypShape.sector_one h hz
  have hne := rotOne_ne_zero h hz1 h1
  have hr := Complex.re_nonneg_of_im_exp_neg_mul_nonpos (_root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ) hs.1 hs.2
  have hr' := Complex.re_exp_neg_mul_nonneg (_root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ) hs.1 hs.2
  refine ⟨Complex.pos_norm_add_re_of_re_nonneg hne hr, Complex.pos_norm_add_re_of_re_nonneg ?_ hr', hr'⟩
  exact mul_ne_zero (Complex.exp_ne_zero _) hne

theorem valid_two {z : ℂ} (hz : z ∈ σ.triangle) (h2 : z ≠ σ.vertexTwo) :
    0 < ‖σ.rotTwo z‖ + (σ.rotTwo z).re ∧
      0 < ‖exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z‖ + (exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z).re ∧
      0 ≤ (σ.rotTwo z).re := by
  have hz1 := CompactFoldHypShape.norm_lt_one_of_mem h hz
  have hs := CompactFoldHypShape.sector_two h hz
  have hne : σ.rotTwo z ≠ 0 := by
    intro h0
    exact h2 (CompactFoldHypRadii.rotTwo_injOn h hz1 (CompactFoldHypShape.norm_vertexTwo_lt_one h) (by rw [h0, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypRadii.rotTwo_vertexTwo h]))
  have hr := Complex.re_nonneg_of_im_exp_neg_mul_nonpos (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ) hs.1 hs.2
  have hr' := Complex.re_exp_neg_mul_nonneg (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ) hs.1 hs.2
  refine ⟨Complex.pos_norm_add_re_of_re_nonneg hne hr, Complex.pos_norm_add_re_of_re_nonneg ?_ hr', hr⟩
  exact mul_ne_zero (Complex.exp_ne_zero _) hne

omit h in
theorem valid_three {z : ℂ} (hz : z ∈ σ.triangle) (h0 : z ≠ 0) : 0 < ‖z‖ + z.re :=
  Complex.pos_norm_add_re_of_re_nonneg h0 (CompactFoldHypRadii.re_nonneg_of_mem hz)

theorem det_fderiv_cornerOne_pos_of_mem {a b β β' : ℝ} (hab : a < b) (hβ : β < β') {z : ℂ}
    (hz : z ∈ σ.triangle) (h0 : z ≠ 0) (h1 : z ≠ σ.vertexOne) (h2 : z ≠ σ.vertexTwo) :
    0 < (fderiv ℝ (cornerOne σ a b β β') z).det := by
  have hz1 := CompactFoldHypShape.norm_lt_one_of_mem h hz
  have d13 := CompactFoldHypRadii.mem_domOneThree h hz h0 h1
  have d12 := CompactFoldHypRadii.mem_domOneTwo h hz h1 h2
  obtain ⟨v1, v2, v3⟩ := valid_one h hz h1
  exact det_fderiv_cornerOne_pos h hab hβ d13 d12 v1 v2 (hpos_one_at_one h hz1)
    (hpos_two_at_one h d12) (angleOneAtOne_le_angleTwoAtOne h d13 d12 (hpos_one_at_one h hz1)
      (hpos_two_at_one h d12) (hz.2 1) (CompactFoldHypShape.sector_two h hz).1) (Or.inl v3)

theorem det_fderiv_cornerTwo_pos_of_mem {a b β β' : ℝ} (hab : a < b) (hβ : β < β') {z : ℂ}
    (hz : z ∈ σ.triangle) (h0 : z ≠ 0) (h1 : z ≠ σ.vertexOne) (h2 : z ≠ σ.vertexTwo) :
    0 < (fderiv ℝ (cornerTwo σ a b β β') z).det := by
  have hz1 := CompactFoldHypShape.norm_lt_one_of_mem h hz
  have d03 := CompactFoldHypRadii.mem_domZeroThree h hz h0 h2
  have d12 := CompactFoldHypRadii.mem_domOneTwo h hz h1 h2
  obtain ⟨v1, v2, v3⟩ := valid_two h hz h2
  exact det_fderiv_cornerTwo_pos h hab hβ d12 d03 v2 (hpos_two_at_two h d12)
    (hpos_zero_at_two h hz1) (angleTwoAtTwo_le_angleZeroAtTwo h d12 d03
      (hpos_two_at_two h d12) (hpos_zero_at_two h hz1) (CompactFoldHypShape.sector_two h hz).1 (hz.2 0)) (Or.inl v3)

theorem det_fderiv_cornerThree_pos_of_mem {a b w δ : ℝ} (hab : a < b) (hb : b ≤ 1 / 5)
    (hw : 0 < w) (hδ : 0 < δ) {z : ℂ}
    (hz : z ∈ σ.triangle) (h0 : z ≠ 0) (h1 : z ≠ σ.vertexOne) (h2 : z ≠ σ.vertexTwo) :
    0 < (fderiv ℝ (cornerThree σ a b w δ) z).det := by
  have hz1 := CompactFoldHypShape.norm_lt_one_of_mem h hz
  have d13 := CompactFoldHypRadii.mem_domOneThree h hz h0 h1
  have d03 := CompactFoldHypRadii.mem_domZeroThree h hz h0 h2
  exact det_fderiv_cornerThree_pos h hab hb hw hδ d13 d03 (valid_three hz h0)
    (hpos_one_at_three h hz1) (hpos_zero_at_three h hz1)
    (angleOneAtThree_le_angleZeroAtThree h d13 d03 (hpos_one_at_three h hz1)
      (hpos_zero_at_three h hz1) (hz.2 1) (hz.2 0)) (Or.inl ⟨hz.2 0, hz.2 1⟩)

end Hyp



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypValid
