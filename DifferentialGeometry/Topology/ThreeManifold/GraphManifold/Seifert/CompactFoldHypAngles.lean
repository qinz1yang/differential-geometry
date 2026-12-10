module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypBridges
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic
public import DifferentialGeometry.Geometry.Hyperbolic.CanonicalCoordinates
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypCircle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSphAngles
public import DifferentialGeometry.Geometry.Euclidean.TwoCircle
public import DifferentialGeometry.Analysis.Calculus.Derivative.Mobius
public import DifferentialGeometry.Analysis.Calculus.TwoCircleAngle
public import DifferentialGeometry.Analysis.Complex.CircleRotation
public import DifferentialGeometry.Analysis.Complex.NormSq
public import DifferentialGeometry.Analysis.Complex.Circle

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypRadii

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Set Filter
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert



theorem hcirc_zero_left (z : ℂ) (t : ℝ) : hcirc 0 z t = z * exp ((t : ℂ) * I) := by
  simp [hcirc, mobInv, Complex.diskMoebius]

theorem hasDerivAt_norm_mob_hcirc_coord {v z a u : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ < 1)
    (hz : ‖z‖ < 1) (ha : ‖a‖ < 1) (hne : Complex.diskMoebius a z ≠ 0) {s α : ℝ}
    (hφ : u * Complex.diskMoebius v a = (s : ℂ) * exp ((α : ℂ) * I)) :
    HasDerivAt (fun t : ℝ => ‖Complex.diskMoebius a (hcirc v z t)‖)
      (s * (exp (-((α : ℂ) * I)) * (u * Complex.diskMoebius v z)).im *
        ((1 - s ^ 2) * (1 - normSq (Complex.diskMoebius v z)) /
          (normSq (1 - conj (Complex.diskMoebius v a) * Complex.diskMoebius v z) ^ 2 * ‖Complex.diskMoebius a z‖))) 0 := by
  have h := hasDerivAt_norm_mob_hcirc hv hz ha hne
  have hcu : conj u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have hq : Complex.diskMoebius v a = conj u * ((s : ℂ) * exp ((α : ℂ) * I)) := by
    rw [← hφ, ← mul_assoc, hcu, one_mul]
  have e1 : conj (Complex.diskMoebius v a) * Complex.diskMoebius v z =
      (s : ℂ) * (exp (-((α : ℂ) * I)) * (u * Complex.diskMoebius v z)) := by
    rw [hq, map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  have e2 : normSq (Complex.diskMoebius v a) = s ^ 2 := by
    rw [hq, map_mul, map_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq u, hu,
      normSq_ofReal, Complex.normSq_eq_norm_sq (exp _), _root_.Complex.norm_exp_ofReal_mul_I]
    ring
  refine h.congr_deriv ?_
  rw [e1, e2, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  ring

variable (σ : CompactShape)

def angleOneAtOne (z : ℂ) : ℝ :=
  DifferentialGeometry.Geometry.Euclidean.halfArg (CompactFoldHypBridges.modOne σ z) ((CompactFoldHypBridges.bridgeOne σ z).re - 3 / 2) (CompactFoldHypBridges.bridgeOne σ z).im

def angleTwoAtOne (z : ℂ) : ℝ :=
  Analysis.Complex.negHalfArg (CompactFoldHypBridges.modOne σ z) ((CompactFoldHypBridges.bridgeTwo σ z).re - 3 / 2) (CompactFoldHypBridges.bridgeTwo σ z).im

def angleTwoAtTwo (z : ℂ) : ℝ :=
  DifferentialGeometry.Geometry.Euclidean.halfArg (CompactFoldHypBridges.modTwo σ z) ((CompactFoldHypBridges.bridgeTwo σ z).re + 3 / 2) (CompactFoldHypBridges.bridgeTwo σ z).im

def angleZeroAtTwo (z : ℂ) : ℝ :=
  Analysis.Complex.negHalfArg (CompactFoldHypBridges.modTwo σ z) ((CompactFoldHypBridges.bridgeZero σ z).re + 3 / 2) (CompactFoldHypBridges.bridgeZero σ z).im

def angleOneAtThree (z : ℂ) : ℝ :=
  DifferentialGeometry.Geometry.Euclidean.halfArg (CompactFoldHypBridges.modThree σ z) (CompactFoldHypBridges.bridgeOne σ z).re (CompactFoldHypBridges.bridgeOne σ z).im

def angleZeroAtThree (z : ℂ) : ℝ :=
  Analysis.Complex.negHalfArg (CompactFoldHypBridges.modThree σ z) (CompactFoldHypBridges.bridgeZero σ z).re (CompactFoldHypBridges.bridgeZero σ z).im

def gOne (z : ℂ) : ℝ := normSq (1 - conj σ.vertexOne * z) / (1 - CompactShape.sideTanOne σ ^ 2)

def gZero (z : ℂ) : ℝ := normSq (1 - σ.vertexTwo * z) / (1 - CompactShape.sideTanTwo σ ^ 2)

def gTwo (z : ℂ) : ℝ :=
  normSq (1 - (CompactShape.sphTOneTwo σ : ℂ) * σ.rotTwo z) / (1 - CompactShape.sphTOneTwo σ ^ 2)

def vtx : Fin 3 → ℂ
  | 0 => σ.vertexOne
  | 1 => σ.vertexTwo
  | 2 => 0

variable {σ}

theorem hd_eq (j : Fin 3) (u : ℂ) : hd σ j u = ‖Complex.diskMoebius (vtx σ j) u‖ := by
  fin_cases j
  · rfl
  · rfl
  · change ‖u‖ = ‖Complex.diskMoebius 0 u‖
    rw [Complex.diskMoebius_zero]

section Hyp

variable (h : σ.curv = .hyperbolic)
include h

theorem norm_vtx_lt_one (j : Fin 3) : ‖vtx σ j‖ < 1 := by
  fin_cases j
  · exact CompactFoldHypShape.norm_vertexOne_lt_one h
  · exact CompactFoldHypShape.norm_vertexTwo_lt_one h
  · change ‖(0 : ℂ)‖ < 1
    simp

theorem exists_hasDerivAt_canon_hcirc (j : Fin 3) {v z u : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ < 1)
    (hz : ‖z‖ < 1) (hne : hd σ j z ≠ 0) {s α : ℝ} (hs0 : 0 < s)
    (hφ : u * Complex.diskMoebius v (vtx σ j) = (s : ℂ) * exp ((α : ℂ) * I)) :
    ∃ c : ℝ, 0 < c ∧ HasDerivAt (fun t => canon σ j (hcirc v z t))
      ((exp (-((α : ℂ) * I)) * (u * Complex.diskMoebius v z)).im * c) 0 := by
  have ha := norm_vtx_lt_one h j
  have hne' : Complex.diskMoebius (vtx σ j) z ≠ 0 := by
    rw [hd_eq] at hne
    exact norm_ne_zero_iff.1 hne
  have hdd := hasDerivAt_norm_mob_hcirc_coord hu hv hz ha hne' hφ
  have hs1 : s < 1 := by
    have h1 : ‖(s : ℂ) * exp ((α : ℂ) * I)‖ = s := by
      rw [norm_mul, _root_.Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs0]
    rw [← h1, ← hφ, norm_mul, hu, one_mul]
    exact Complex.norm_diskMoebius_lt_one hv ha
  obtain ⟨t0, t1⟩ := tau_mem h j
  have hd0 : ‖Complex.diskMoebius (vtx σ j) (hcirc v z 0)‖ = hd σ j z := by
    rw [hcirc_zero hv hz, hd_eq]
  have hd1 := hd_lt_one h j hz
  have hdn := hd_nonneg (σ := σ) j z
  have hden : 1 - ‖Complex.diskMoebius (vtx σ j) (hcirc v z 0)‖ * tau σ j ≠ 0 := by
    rw [hd0]
    nlinarith
  have hc := DifferentialGeometry.Analysis.HasDerivAt.sub_div_one_sub_mul hdd hden
  have hm := Complex.norm_diskMoebius_lt_one hv hz
  have hm2 : 0 < 1 - normSq (Complex.diskMoebius v z) := by
    have := Geometry.Hyperbolic.normSq_lt_one_of_norm_lt hm
    linarith
  have hq : 1 - conj (Complex.diskMoebius v (vtx σ j)) * Complex.diskMoebius v z ≠ 0 :=
    one_sub_conj_mul_ne_zero (Complex.norm_diskMoebius_lt_one hv ha) hm
  have hN : 0 < normSq (1 - conj (Complex.diskMoebius v (vtx σ j)) * Complex.diskMoebius v z) := normSq_pos.2 hq
  have hmz : 0 < ‖Complex.diskMoebius (vtx σ j) z‖ := norm_pos_iff.2 hne'
  refine ⟨(1 - tau σ j ^ 2) / (1 - hd σ j z * tau σ j) ^ 2 * s *
    ((1 - s ^ 2) * (1 - normSq (Complex.diskMoebius v z)) /
      (normSq (1 - conj (Complex.diskMoebius v (vtx σ j)) * Complex.diskMoebius v z) ^ 2 * ‖Complex.diskMoebius (vtx σ j) z‖)), ?_, ?_⟩
  · have a1 : 0 < 1 - tau σ j ^ 2 := by nlinarith
    have a2 : 0 < 1 - s ^ 2 := by nlinarith
    have a3 : 0 < 1 - hd σ j z * tau σ j := by nlinarith
    positivity
  · have e : (fun t => canon σ j (hcirc v z t)) = fun t =>
        (‖Complex.diskMoebius (vtx σ j) (hcirc v z t)‖ - tau σ j) /
          (1 - ‖Complex.diskMoebius (vtx σ j) (hcirc v z t)‖ * tau σ j) := by
      funext t
      rw [canon, hd_eq]
    rw [e]
    refine hc.congr_deriv ?_
    rw [hd0]
    ring

theorem canon_hcirc (j : Fin 3) {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    canon σ j (hcirc (vtx σ j) z t) = canon σ j z := by
  rw [canon, canon, hd_eq, hd_eq, norm_mob_hcirc (norm_vtx_lt_one h j) hz]

theorem modThree_hcirc {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    CompactFoldHypBridges.modThree σ (hcirc 0 z t) = CompactFoldHypBridges.modThree σ z := by
  rw [CompactFoldHypBridges.modThree, CompactFoldHypBridges.modThree, ← canon_hcirc h 2 hz t]
  rfl

theorem modTwo_hcirc {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    CompactFoldHypBridges.modTwo σ (hcirc σ.vertexTwo z t) = CompactFoldHypBridges.modTwo σ z := by
  rw [CompactFoldHypBridges.modTwo, CompactFoldHypBridges.modTwo, ← canon_hcirc h 1 hz t]
  rfl

theorem modOne_hcirc {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    CompactFoldHypBridges.modOne σ (hcirc σ.vertexOne z t) = CompactFoldHypBridges.modOne σ z := by
  rw [CompactFoldHypBridges.modOne, CompactFoldHypBridges.modOne, ← canon_hcirc h 0 hz t]
  rfl

theorem contDiffAt_cofBridgeOne {z : ℂ} (hz : z ∈ domOneThree σ) :
    ContDiffAt ℝ ∞ (CompactFoldHypBridges.cofBridgeOne σ) z := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domOneThree hz
  have hv := CompactFoldHypBridges.hd_ne_zero_of_domOneThree h hz
  have hA : ContDiffAt ℝ ∞ (CompactFoldHypBridges.modThree σ) z :=
    contDiffAt_const.sub (contDiffAt_const.mul (CompactFoldHypBridges.contDiffAt_canon h 2 hz1 hv.1))
  have hB : ContDiffAt ℝ ∞ (CompactFoldHypBridges.modOne σ) z :=
    contDiffAt_const.add (contDiffAt_const.mul (CompactFoldHypBridges.contDiffAt_canon h 0 hz1 hv.2))
  exact ((((hA.add hB).pow 2).sub contDiffAt_const).mul ((contDiffAt_const.add hA).sub hB)).mul
    (contDiffAt_const.mul (CompactFoldHypBridges.contDiffAt_cofOneThree h hz))

theorem contDiffAt_cofBridgeZero {z : ℂ} (hz : z ∈ domZeroThree σ) :
    ContDiffAt ℝ ∞ (CompactFoldHypBridges.cofBridgeZero σ) z := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domZeroThree hz
  have hv := CompactFoldHypBridges.hd_ne_zero_of_domZeroThree h hz
  have hA : ContDiffAt ℝ ∞ (CompactFoldHypBridges.modThree σ) z :=
    contDiffAt_const.sub (contDiffAt_const.mul (CompactFoldHypBridges.contDiffAt_canon h 2 hz1 hv.1))
  have hB : ContDiffAt ℝ ∞ (CompactFoldHypBridges.modTwo σ) z :=
    contDiffAt_const.add (contDiffAt_const.mul (CompactFoldHypBridges.contDiffAt_canon h 1 hz1 hv.2))
  exact ((((hA.add hB).pow 2).sub contDiffAt_const).mul ((contDiffAt_const.add hA).sub hB)).mul
    (contDiffAt_const.mul (CompactFoldHypBridges.contDiffAt_cofZeroThree h hz))

theorem contDiffAt_cofBridgeTwo {z : ℂ} (hz : z ∈ domOneTwo σ) :
    ContDiffAt ℝ ∞ (CompactFoldHypBridges.cofBridgeTwo σ) z := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domOneTwo hz
  have hv := CompactFoldHypBridges.hd_ne_zero_of_domOneTwo h hz
  have hA : ContDiffAt ℝ ∞ (CompactFoldHypBridges.modOne σ) z :=
    contDiffAt_const.add (contDiffAt_const.mul (CompactFoldHypBridges.contDiffAt_canon h 0 hz1 hv.2))
  have hB : ContDiffAt ℝ ∞ (CompactFoldHypBridges.modTwo σ) z :=
    contDiffAt_const.add (contDiffAt_const.mul (CompactFoldHypBridges.contDiffAt_canon h 1 hz1 hv.1))
  exact (((hA.add hB).add contDiffAt_const).mul (contDiffAt_const.sub ((hA.sub hB).pow 2))).mul
    (contDiffAt_const.mul (CompactFoldHypBridges.contDiffAt_cofTwo h hz))

theorem exists_hasDerivAt_angleOneAtThree {z : ℂ} (hz : z ∈ domOneThree σ)
    (hpos : 0 < CompactFoldHypBridges.modThree σ z + (CompactFoldHypBridges.bridgeOne σ z).re) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun t => angleOneAtThree σ (hcirc 0 z t)) d 0 := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domOneThree hz
  have hv := CompactFoldHypBridges.hd_ne_zero_of_domOneThree h hz
  have hA0 : 0 < CompactFoldHypBridges.modThree σ z := by linarith [(CompactFoldHypBridges.modThree_mem h hz1).1]
  have hB0 : 0 < CompactFoldHypBridges.modOne σ z := by linarith [(CompactFoldHypBridges.modOne_mem h hz1).1]
  have hP0 := CompactFoldHypBridges.cofBridgeOne_pos h hz
  have h00 : ‖(0 : ℂ)‖ < 1 := by simp
  obtain ⟨c, hc0, hc⟩ := exists_hasDerivAt_canon_hcirc h 0 (u := 1) norm_one h00 hz1 hv.2
    (CompactFoldHypShape.sideOneThree_pos h) (α := σ.θ₃) (by rw [one_mul, Complex.diskMoebius_zero]; rfl)
  have hB' : HasDerivAt (fun t => CompactFoldHypBridges.modOne σ (hcirc 0 z t))
      (σ.wallSide 1 z * (-(compactProfileSlope * c))) 0 := by
    have := (hc.const_mul compactProfileSlope).const_add (3 / 2)
    refine this.congr_deriv ?_
    rw [one_mul, Complex.diskMoebius_zero, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypShape.wallSide_one_eq_neg_im]
    ring
  have hW : HasDerivAt (fun t => σ.wallSide 1 (hcirc 0 z t))
      (-(exp (-((σ.θ₃ : ℂ) * I)) * z).re) 0 := by
    have e : (fun t => σ.wallSide 1 (hcirc 0 z t)) =
        fun t : ℝ => -(exp (-((σ.θ₃ : ℂ) * I)) * (z * exp ((t : ℂ) * I))).im := by
      funext t
      rw [hcirc_zero_left, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypShape.wallSide_one_eq_neg_im]
    rw [e]
    exact (Complex.hasDerivAt_im_mul_rot _ z).neg
  have h' := DifferentialGeometry.Analysis.hasDerivAt_halfArg_twoCircle_curve (a := 0) (b := 3 / 2)
    (by norm_num) (hasDerivAt_hcirc h00 hz1) (hcirc_zero h00 hz1) (A := CompactFoldHypBridges.modThree σ)
    (B := CompactFoldHypBridges.modOne σ) (W := σ.wallSide 1) (P := CompactFoldHypBridges.cofBridgeOne σ) hA0
    (Filter.Eventually.of_forall (modThree_hcirc h hz1)) hB' hW
    (contDiffAt_cofBridgeOne h hz) (CompactFoldHypBridges.isOpen_domOneThree h) hz
    (fun u hu => CompactFoldHypBridges.cofBridgeOne_pos h hu) (fun u hu => CompactFoldHypBridges.heron_bridgeOne h hu)
    (by rw [sub_zero]; exact hpos)
  have e : (fun t => angleOneAtThree σ (hcirc 0 z t)) = fun t =>
      DifferentialGeometry.Geometry.Euclidean.halfArg (CompactFoldHypBridges.modThree σ (hcirc 0 z t))
        ((DifferentialGeometry.Geometry.Euclidean.twoCircle 0 (3 / 2) (CompactFoldHypBridges.modThree σ (hcirc 0 z t)) (CompactFoldHypBridges.modOne σ (hcirc 0 z t))
          (σ.wallSide 1 (hcirc 0 z t)) (CompactFoldHypBridges.cofBridgeOne σ (hcirc 0 z t))).re - 0)
        (DifferentialGeometry.Geometry.Euclidean.twoCircle 0 (3 / 2) (CompactFoldHypBridges.modThree σ (hcirc 0 z t)) (CompactFoldHypBridges.modOne σ (hcirc 0 z t))
          (σ.wallSide 1 (hcirc 0 z t)) (CompactFoldHypBridges.cofBridgeOne σ (hcirc 0 z t))).im := by
    funext t
    rw [angleOneAtThree, CompactFoldHypBridges.bridgeOne, sub_zero]
  rw [e]
  refine ⟨_, ?_, h'⟩
  split_ifs with hw
  · have hr : 0 < (exp (-((σ.θ₃ : ℂ) * I)) * z).re := by
      apply Complex.re_pos_of_norm_add_re_pos_of_im_eq_zero hz.2.1
      have := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypShape.wallSide_one_eq_neg_im (σ := σ) z
      rw [hw] at this
      linarith
    have := Real.sqrt_pos.2 hP0
    have : 0 < (exp (-((σ.θ₃ : ℂ) * I)) * z).re * Real.sqrt (CompactFoldHypBridges.cofBridgeOne σ z) /
        (2 * |3 / 2 - 0| * CompactFoldHypBridges.modThree σ z) := by positivity
    have e : -(exp (-((σ.θ₃ : ℂ) * I)) * z).re * Real.sqrt (CompactFoldHypBridges.cofBridgeOne σ z) /
        (2 * |3 / 2 - 0| * CompactFoldHypBridges.modThree σ z) = -((exp (-((σ.θ₃ : ℂ) * I)) * z).re *
        Real.sqrt (CompactFoldHypBridges.cofBridgeOne σ z) / (2 * |3 / 2 - 0| * CompactFoldHypBridges.modThree σ z)) := by ring
    rw [e]
    linarith
  · apply DifferentialGeometry.Analysis.twoCircle_deriv_neg (by norm_num) hB0 hP0
    have : 0 < compactProfileSlope * c := by unfold compactProfileSlope; positivity
    rw [show (3 / 2 - 0 : ℝ) = 3 / 2 by norm_num, neg_div]
    have := div_pos this (by norm_num : (0 : ℝ) < 3 / 2)
    linarith

theorem exists_hasDerivAt_angleZeroAtThree {z : ℂ} (hz : z ∈ domZeroThree σ)
    (hpos : 0 < CompactFoldHypBridges.modThree σ z - (CompactFoldHypBridges.bridgeZero σ z).re) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun t => angleZeroAtThree σ (hcirc 0 z t)) d 0 := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domZeroThree hz
  have hv := CompactFoldHypBridges.hd_ne_zero_of_domZeroThree h hz
  have hA0 : 0 < CompactFoldHypBridges.modThree σ z := by linarith [(CompactFoldHypBridges.modThree_mem h hz1).1]
  have hB0 : 0 < CompactFoldHypBridges.modTwo σ z := by linarith [(CompactFoldHypBridges.modTwo_mem h hz1).1]
  have hP0 := CompactFoldHypBridges.cofBridgeZero_pos h hz
  have h00 : ‖(0 : ℂ)‖ < 1 := by simp
  obtain ⟨c, hc0, hc⟩ := exists_hasDerivAt_canon_hcirc h 1 (u := 1) norm_one h00 hz1 hv.2
    (CompactFoldHypShape.sideTwoThree_pos h) (α := 0) (by
      rw [one_mul, Complex.diskMoebius_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]; rfl)
  have hB' : HasDerivAt (fun t => CompactFoldHypBridges.modTwo σ (hcirc 0 z t))
      (σ.wallSide 0 z * (compactProfileSlope * c)) 0 := by
    have := (hc.const_mul compactProfileSlope).const_add (3 / 2)
    refine this.congr_deriv ?_
    rw [one_mul, Complex.diskMoebius_zero, ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
    change compactProfileSlope * (z.im * c) = z.im * (compactProfileSlope * c)
    ring
  have hW : HasDerivAt (fun t => σ.wallSide 0 (hcirc 0 z t)) z.re 0 := by
    have e : (fun t => σ.wallSide 0 (hcirc 0 z t)) =
        fun t : ℝ => ((1 : ℂ) * (z * exp ((t : ℂ) * I))).im := by
      funext t
      rw [hcirc_zero_left, one_mul]
      rfl
    rw [e]
    have := Complex.hasDerivAt_im_mul_rot 1 z
    rwa [one_mul] at this
  have h' := DifferentialGeometry.Analysis.hasDerivAt_negHalfArg_twoCircle_curve (a := 0) (b := -(3 / 2))
    (by norm_num) (hasDerivAt_hcirc h00 hz1) (hcirc_zero h00 hz1)
    (A := CompactFoldHypBridges.modThree σ) (B := CompactFoldHypBridges.modTwo σ) (W := σ.wallSide 0) (P := CompactFoldHypBridges.cofBridgeZero σ) hA0
    (Filter.Eventually.of_forall (modThree_hcirc h hz1))
    hB' hW (contDiffAt_cofBridgeZero h hz) (CompactFoldHypBridges.isOpen_domZeroThree h) hz
    (fun u hu => CompactFoldHypBridges.cofBridgeZero_pos h hu) (fun u hu => CompactFoldHypBridges.heron_bridgeZero h hu)
    (by rw [sub_zero]; exact hpos)
  have e : (fun t => angleZeroAtThree σ (hcirc 0 z t)) = fun t =>
      Analysis.Complex.negHalfArg (CompactFoldHypBridges.modThree σ (hcirc 0 z t))
        ((DifferentialGeometry.Geometry.Euclidean.twoCircle 0 (-(3 / 2)) (CompactFoldHypBridges.modThree σ (hcirc 0 z t)) (CompactFoldHypBridges.modTwo σ (hcirc 0 z t))
          (σ.wallSide 0 (hcirc 0 z t)) (CompactFoldHypBridges.cofBridgeZero σ (hcirc 0 z t))).re - 0)
        (DifferentialGeometry.Geometry.Euclidean.twoCircle 0 (-(3 / 2)) (CompactFoldHypBridges.modThree σ (hcirc 0 z t)) (CompactFoldHypBridges.modTwo σ (hcirc 0 z t))
          (σ.wallSide 0 (hcirc 0 z t)) (CompactFoldHypBridges.cofBridgeZero σ (hcirc 0 z t))).im := by
    funext t
    rw [angleZeroAtThree, CompactFoldHypBridges.bridgeZero, sub_zero]
  rw [e]
  refine ⟨_, ?_, h'⟩
  split_ifs with hw
  · have hr : 0 < z.re := Complex.re_pos_of_norm_add_re_pos_of_im_eq_zero hz.2.1 hw
    have := Real.sqrt_pos.2 hP0
    have : 0 < z.re * Real.sqrt (CompactFoldHypBridges.cofBridgeZero σ z) /
        (2 * |-(3 / 2) - 0| * CompactFoldHypBridges.modThree σ z) := by positivity
    linarith
  · apply DifferentialGeometry.Analysis.twoCircle_deriv_neg (by norm_num) hB0 hP0
    have : 0 < compactProfileSlope * c := by unfold compactProfileSlope; positivity
    rw [show (-(3 / 2) - 0 : ℝ) = -(3 / 2) by norm_num, div_neg]
    have := div_pos this (by norm_num : (0 : ℝ) < 3 / 2)
    linarith

theorem rotTwo_hcirc {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    σ.rotTwo (hcirc σ.vertexTwo z t) = σ.rotTwo z * exp ((t : ℂ) * I) := by
  rw [CompactFoldHypShape.rotTwo_eq_mul_mob h, CompactFoldHypShape.rotTwo_eq_mul_mob h, mob_hcirc (CompactFoldHypShape.norm_vertexTwo_lt_one h) hz]
  ring

theorem rotOne_hcirc {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    σ.rotOne (hcirc σ.vertexOne z t) = σ.rotOne z * exp ((t : ℂ) * I) := by
  rw [CompactFoldHypShape.rotOne_eq_mul_mob h, CompactFoldHypShape.rotOne_eq_mul_mob h, mob_hcirc (CompactFoldHypShape.norm_vertexOne_lt_one h) hz]
  ring

theorem exists_hasDerivAt_angleTwoAtTwo {z : ℂ} (hz : z ∈ domOneTwo σ)
    (hpos : 0 < CompactFoldHypBridges.modTwo σ z + ((CompactFoldHypBridges.bridgeTwo σ z).re + 3 / 2)) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t => angleTwoAtTwo σ (hcirc σ.vertexTwo z t)) d 0 := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domOneTwo hz
  have hv := CompactFoldHypBridges.hd_ne_zero_of_domOneTwo h hz
  have hv2 := CompactFoldHypShape.norm_vertexTwo_lt_one h
  have hA0 : 0 < CompactFoldHypBridges.modTwo σ z := by linarith [(CompactFoldHypBridges.modTwo_mem h hz1).1]
  have hB0 : 0 < CompactFoldHypBridges.modOne σ z := by linarith [(CompactFoldHypBridges.modOne_mem h hz1).1]
  have hP0 := CompactFoldHypBridges.cofBridgeTwo_pos h hz
  obtain ⟨c, hc0, hc⟩ := exists_hasDerivAt_canon_hcirc h 0 (u := -exp ((σ.θ₂ : ℂ) * I))
    (Complex.norm_neg_exp_ofReal_mul_I σ.θ₂) hv2 hz1 hv.2 (CompactFoldHypShape.sideOneTwo_pos h) (α := 0) (by
      rw [ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ← CompactFoldHypShape.rotTwo_eq_mul_mob h]
      exact CompactFoldHypShape.rotTwo_vertexOne h)
  have hB' : HasDerivAt (fun t => CompactFoldHypBridges.modOne σ (hcirc σ.vertexTwo z t))
      (CompactFoldHypBridges.sideTwo σ z * (compactProfileSlope * c)) 0 := by
    have := (hc.const_mul compactProfileSlope).const_add (3 / 2)
    refine this.congr_deriv ?_
    rw [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, ← CompactFoldHypShape.rotTwo_eq_mul_mob h]
    change compactProfileSlope * ((σ.rotTwo z).im * c) = (σ.rotTwo z).im * _
    ring
  have hW : HasDerivAt (fun t => CompactFoldHypBridges.sideTwo σ (hcirc σ.vertexTwo z t)) (σ.rotTwo z).re 0 := by
    have e : (fun t => CompactFoldHypBridges.sideTwo σ (hcirc σ.vertexTwo z t)) =
        fun t : ℝ => ((1 : ℂ) * (σ.rotTwo z * exp ((t : ℂ) * I))).im := by
      funext t
      rw [CompactFoldHypBridges.sideTwo, rotTwo_hcirc h hz1, one_mul]
    rw [e]
    have := Complex.hasDerivAt_im_mul_rot 1 (σ.rotTwo z)
    rwa [one_mul] at this
  have h' := DifferentialGeometry.Analysis.hasDerivAt_halfArg_twoCircle_curve (a := -(3 / 2)) (b := 3 / 2)
    (by norm_num) (hasDerivAt_hcirc hv2 hz1) (hcirc_zero hv2 hz1)
    (A := CompactFoldHypBridges.modTwo σ) (B := CompactFoldHypBridges.modOne σ) (W := CompactFoldHypBridges.sideTwo σ) (P := CompactFoldHypBridges.cofBridgeTwo σ) hA0
    (Filter.Eventually.of_forall (modTwo_hcirc h hz1)) hB' hW
    (contDiffAt_cofBridgeTwo h hz) (CompactFoldHypBridges.isOpen_domOneTwo h) hz
    (fun u hu => CompactFoldHypBridges.cofBridgeTwo_pos h hu) (fun u hu => by
      have := CompactFoldHypBridges.heron_bridgeTwo h hu
      linear_combination this)
    (by rw [← DifferentialGeometry.Geometry.Euclidean.twoCircle_swap, sub_neg_eq_add]; exact hpos)
  have e : (fun t => angleTwoAtTwo σ (hcirc σ.vertexTwo z t)) = fun t =>
      DifferentialGeometry.Geometry.Euclidean.halfArg (CompactFoldHypBridges.modTwo σ (hcirc σ.vertexTwo z t))
        ((DifferentialGeometry.Geometry.Euclidean.twoCircle (-(3 / 2)) (3 / 2) (CompactFoldHypBridges.modTwo σ (hcirc σ.vertexTwo z t))
          (CompactFoldHypBridges.modOne σ (hcirc σ.vertexTwo z t)) (CompactFoldHypBridges.sideTwo σ (hcirc σ.vertexTwo z t))
          (CompactFoldHypBridges.cofBridgeTwo σ (hcirc σ.vertexTwo z t))).re - -(3 / 2))
        (DifferentialGeometry.Geometry.Euclidean.twoCircle (-(3 / 2)) (3 / 2) (CompactFoldHypBridges.modTwo σ (hcirc σ.vertexTwo z t))
          (CompactFoldHypBridges.modOne σ (hcirc σ.vertexTwo z t)) (CompactFoldHypBridges.sideTwo σ (hcirc σ.vertexTwo z t))
          (CompactFoldHypBridges.cofBridgeTwo σ (hcirc σ.vertexTwo z t))).im := by
    funext t
    rw [angleTwoAtTwo, CompactFoldHypBridges.bridgeTwo, DifferentialGeometry.Geometry.Euclidean.twoCircle_swap, sub_neg_eq_add]
  rw [e]
  refine ⟨_, ?_, h'⟩
  split_ifs with hw
  · have hr : 0 < (σ.rotTwo z).re := Complex.re_pos_of_norm_add_re_pos_of_im_eq_zero hz.2.2.1 hw
    have := Real.sqrt_pos.2 hP0
    positivity
  · apply DifferentialGeometry.Analysis.twoCircle_deriv_pos (by norm_num) hB0 hP0
    have : 0 < compactProfileSlope * c := by unfold compactProfileSlope; positivity
    rw [show (3 / 2 - -(3 / 2) : ℝ) = 3 by norm_num]
    positivity

theorem gOne_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < gOne σ z := by
  have a := Complex.normSq_pos.2 (CompactFoldHypShape.one_sub_conj_vertexOne_mul_ne_zero h hz)
  have b := CompactFoldHypShape.sideOneThree_lt_one h
  have c := CompactFoldHypShape.sideOneThree_pos h
  have : 0 < 1 - CompactShape.sideTanOne σ ^ 2 := by nlinarith
  exact div_pos a this

theorem gZero_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < gZero σ z := by
  have a := Complex.normSq_pos.2 (CompactFoldHypShape.one_sub_vertexTwo_mul_ne_zero h hz)
  have b := CompactFoldHypShape.sideTwoThree_lt_one h
  have c := CompactFoldHypShape.sideTwoThree_pos h
  have : 0 < 1 - CompactShape.sideTanTwo σ ^ 2 := by nlinarith
  exact div_pos a this

theorem one_sub_sideOneTwo_mul_rotTwo_ne_zero {z : ℂ} (hz : ‖z‖ < 1) :
    1 - (CompactShape.sphTOneTwo σ : ℂ) * σ.rotTwo z ≠ 0 :=
  Geometry.Hyperbolic.one_sub_ofReal_mul_ne_zero (CompactFoldHypShape.sideOneTwo_pos h) (CompactFoldHypShape.sideOneTwo_lt_one h) (CompactFoldHypShape.norm_rotTwo_lt_one h hz)

theorem gTwo_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < gTwo σ z := by
  have a := Complex.normSq_pos.2 (one_sub_sideOneTwo_mul_rotTwo_ne_zero h hz)
  have b := CompactFoldHypShape.sideOneTwo_lt_one h
  have c := CompactFoldHypShape.sideOneTwo_pos h
  have : 0 < 1 - CompactShape.sphTOneTwo σ ^ 2 := by nlinarith
  exact div_pos a this

theorem wallSide_one_eq_g {z : ℂ} (hz : ‖z‖ < 1) :
    σ.wallSide 1 z = (σ.rotOne z).im * gOne σ z := by
  have e := CompactFoldHypShape.rotOne_im_mul_normSq h hz
  have b := CompactFoldHypShape.sideOneThree_lt_one h
  have c := CompactFoldHypShape.sideOneThree_pos h
  have : 1 - CompactShape.sideTanOne σ ^ 2 ≠ 0 := by nlinarith
  rw [gOne, ← mul_div_assoc, e]
  field_simp

theorem wallSide_zero_eq_g (z : ℂ) :
    σ.wallSide 0 z = -(exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z).im * gZero σ z := by
  have e := CompactFoldHypShape.rotTwo_rot_im_mul_normSq h z
  have b := CompactFoldHypShape.sideTwoThree_lt_one h
  have c := CompactFoldHypShape.sideTwoThree_pos h
  have : 1 - CompactShape.sideTanTwo σ ^ 2 ≠ 0 := by nlinarith
  rw [gZero, neg_mul, ← mul_div_assoc, e]
  field_simp

theorem sideTwo_eq_g {z : ℂ} (hz : ‖z‖ < 1) :
    CompactFoldHypBridges.sideTwo σ z = -(exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).im * gTwo σ z := by
  have e := CompactFoldHypShape.rotOne_rot_im_mul_normSq h hz
  have b := CompactFoldHypShape.sideOneTwo_lt_one h
  have c := CompactFoldHypShape.sideOneTwo_pos h
  have : 1 - CompactShape.sphTOneTwo σ ^ 2 ≠ 0 := by nlinarith
  rw [gTwo, neg_mul, ← mul_div_assoc, e, CompactFoldHypBridges.sideTwo]
  field_simp

omit h in
theorem contDiffAt_gOne (z : ℂ) : ContDiffAt ℝ ∞ (gOne σ) z :=
  (Complex.contDiffAt_normSq_comp (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))).div_const _

omit h in
theorem contDiffAt_gZero (z : ℂ) : ContDiffAt ℝ ∞ (gZero σ) z :=
  (Complex.contDiffAt_normSq_comp (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))).div_const _

theorem contDiffAt_gTwo {z : ℂ} (hz : ‖z‖ < 1) : ContDiffAt ℝ ∞ (gTwo σ) z :=
  (Complex.contDiffAt_normSq_comp (contDiffAt_const.sub (contDiffAt_const.mul
    (CompactFoldHypBridges.contDiffAt_rotTwo h hz)))).div_const _

theorem angleOneAtOne_eq {z : ℂ} (hz : ‖z‖ < 1) : angleOneAtOne σ z =
    DifferentialGeometry.Geometry.Euclidean.halfArg (CompactFoldHypBridges.modOne σ z)
      ((DifferentialGeometry.Geometry.Euclidean.twoCircle (3 / 2) 0 (CompactFoldHypBridges.modOne σ z) (CompactFoldHypBridges.modThree σ z) (σ.rotOne z).im
        (CompactFoldHypBridges.cofBridgeOne σ z * gOne σ z ^ 2)).re - 3 / 2)
      (DifferentialGeometry.Geometry.Euclidean.twoCircle (3 / 2) 0 (CompactFoldHypBridges.modOne σ z) (CompactFoldHypBridges.modThree σ z) (σ.rotOne z).im
        (CompactFoldHypBridges.cofBridgeOne σ z * gOne σ z ^ 2)).im := by
  rw [angleOneAtOne, CompactFoldHypBridges.bridgeOne, DifferentialGeometry.Geometry.Euclidean.twoCircle_swap, wallSide_one_eq_g h hz,
    DifferentialGeometry.Geometry.Euclidean.twoCircle_rescale _ _ _ _ _ _ _ (gOne_pos h hz)]

theorem angleZeroAtTwo_eq {z : ℂ} (hz : ‖z‖ < 1) : angleZeroAtTwo σ z =
    Analysis.Complex.negHalfArg (CompactFoldHypBridges.modTwo σ z)
      ((DifferentialGeometry.Geometry.Euclidean.twoCircle (-(3 / 2)) 0 (CompactFoldHypBridges.modTwo σ z) (CompactFoldHypBridges.modThree σ z)
        (-(exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z).im) (CompactFoldHypBridges.cofBridgeZero σ z * gZero σ z ^ 2)).re -
          -(3 / 2))
      (DifferentialGeometry.Geometry.Euclidean.twoCircle (-(3 / 2)) 0 (CompactFoldHypBridges.modTwo σ z) (CompactFoldHypBridges.modThree σ z)
        (-(exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z).im) (CompactFoldHypBridges.cofBridgeZero σ z * gZero σ z ^ 2)).im := by
  rw [angleZeroAtTwo, CompactFoldHypBridges.bridgeZero, DifferentialGeometry.Geometry.Euclidean.twoCircle_swap, wallSide_zero_eq_g h,
    DifferentialGeometry.Geometry.Euclidean.twoCircle_rescale _ _ _ _ _ _ _ (gZero_pos h hz), sub_neg_eq_add]

theorem angleTwoAtOne_eq {z : ℂ} (hz : ‖z‖ < 1) : angleTwoAtOne σ z =
    Analysis.Complex.negHalfArg (CompactFoldHypBridges.modOne σ z)
      ((DifferentialGeometry.Geometry.Euclidean.twoCircle (3 / 2) (-(3 / 2)) (CompactFoldHypBridges.modOne σ z) (CompactFoldHypBridges.modTwo σ z)
        (-(exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).im) (CompactFoldHypBridges.cofBridgeTwo σ z * gTwo σ z ^ 2)).re -
          3 / 2)
      (DifferentialGeometry.Geometry.Euclidean.twoCircle (3 / 2) (-(3 / 2)) (CompactFoldHypBridges.modOne σ z) (CompactFoldHypBridges.modTwo σ z)
        (-(exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).im) (CompactFoldHypBridges.cofBridgeTwo σ z * gTwo σ z ^ 2)).im := by
  rw [angleTwoAtOne, CompactFoldHypBridges.bridgeTwo, sideTwo_eq_g h hz,
    DifferentialGeometry.Geometry.Euclidean.twoCircle_rescale _ _ _ _ _ _ _ (gTwo_pos h hz)]

theorem exists_hasDerivAt_angleOneAtOne {z : ℂ} (hz : z ∈ domOneThree σ)
    (hpos : 0 < CompactFoldHypBridges.modOne σ z + ((CompactFoldHypBridges.bridgeOne σ z).re - 3 / 2))
    (hψ : 0 < ‖σ.rotOne z‖ + (σ.rotOne z).re) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t => angleOneAtOne σ (hcirc σ.vertexOne z t)) d 0 := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domOneThree hz
  have hv := CompactFoldHypBridges.hd_ne_zero_of_domOneThree h hz
  have hv1 := CompactFoldHypShape.norm_vertexOne_lt_one h
  have hA0 : 0 < CompactFoldHypBridges.modOne σ z := by linarith [(CompactFoldHypBridges.modOne_mem h hz1).1]
  have hB0 : 0 < CompactFoldHypBridges.modThree σ z := by linarith [(CompactFoldHypBridges.modThree_mem h hz1).1]
  have hP0 : 0 < CompactFoldHypBridges.cofBridgeOne σ z * gOne σ z ^ 2 :=
    mul_pos (CompactFoldHypBridges.cofBridgeOne_pos h hz) (pow_pos (gOne_pos h hz1) 2)
  obtain ⟨c, hc0, hc⟩ := exists_hasDerivAt_canon_hcirc h 2 (u := -exp (-((σ.θ₃ : ℂ) * I)))
    (Complex.norm_neg_exp_neg_ofReal_mul_I σ.θ₃) hv1 hz1 hv.1 (CompactFoldHypShape.sideOneThree_pos h) (α := 0) (by
      rw [ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ← CompactFoldHypShape.rotOne_eq_mul_mob h]
      exact CompactFoldHypShape.rotOne_zero_eq)
  have hB' : HasDerivAt (fun t => CompactFoldHypBridges.modThree σ (hcirc σ.vertexOne z t))
      ((σ.rotOne z).im * (-(compactProfileSlope * c))) 0 := by
    have := (hc.const_mul compactProfileSlope).const_sub 3
    refine this.congr_deriv ?_
    rw [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, ← CompactFoldHypShape.rotOne_eq_mul_mob h]
    ring
  have hW : HasDerivAt (fun t => (σ.rotOne (hcirc σ.vertexOne z t)).im) (σ.rotOne z).re 0 := by
    have e : (fun t => (σ.rotOne (hcirc σ.vertexOne z t)).im) =
        fun t : ℝ => ((1 : ℂ) * (σ.rotOne z * exp ((t : ℂ) * I))).im := by
      funext t
      rw [rotOne_hcirc h hz1, one_mul]
    rw [e]
    have := Complex.hasDerivAt_im_mul_rot 1 (σ.rotOne z)
    rwa [one_mul] at this
  have hPc : ContDiffAt ℝ ∞ (fun u => CompactFoldHypBridges.cofBridgeOne σ u * gOne σ u ^ 2) z :=
    (contDiffAt_cofBridgeOne h hz).mul ((contDiffAt_gOne z).pow 2)
  have h' := DifferentialGeometry.Analysis.hasDerivAt_halfArg_twoCircle_curve (a := 3 / 2) (b := 0)
    (by norm_num) (hasDerivAt_hcirc hv1 hz1) (hcirc_zero hv1 hz1)
    (A := CompactFoldHypBridges.modOne σ) (B := CompactFoldHypBridges.modThree σ) (W := fun u => (σ.rotOne u).im)
    (P := fun u => CompactFoldHypBridges.cofBridgeOne σ u * gOne σ u ^ 2) hA0
    (Filter.Eventually.of_forall (modOne_hcirc h hz1)) hB' hW hPc (CompactFoldHypBridges.isOpen_domOneThree h) hz
    (fun u hu => mul_pos (CompactFoldHypBridges.cofBridgeOne_pos h hu)
      (pow_pos (gOne_pos h (CompactFoldHypBridges.norm_lt_one_of_domOneThree hu)) 2))
    (fun u hu => by
      have e := CompactFoldHypBridges.heron_bridgeOne h hu
      rw [wallSide_one_eq_g h (CompactFoldHypBridges.norm_lt_one_of_domOneThree hu)] at e
      linear_combination e)
    (by
      rw [show DifferentialGeometry.Geometry.Euclidean.twoCircle (3 / 2) 0 (CompactFoldHypBridges.modOne σ z) (CompactFoldHypBridges.modThree σ z) (σ.rotOne z).im
          (CompactFoldHypBridges.cofBridgeOne σ z * gOne σ z ^ 2) = CompactFoldHypBridges.bridgeOne σ z by
        rw [CompactFoldHypBridges.bridgeOne, DifferentialGeometry.Geometry.Euclidean.twoCircle_swap, wallSide_one_eq_g h hz1,
          DifferentialGeometry.Geometry.Euclidean.twoCircle_rescale _ _ _ _ _ _ _ (gOne_pos h hz1)]]
      exact hpos)
  have e : (fun t => angleOneAtOne σ (hcirc σ.vertexOne z t)) = fun t =>
      DifferentialGeometry.Geometry.Euclidean.halfArg (CompactFoldHypBridges.modOne σ (hcirc σ.vertexOne z t))
        ((DifferentialGeometry.Geometry.Euclidean.twoCircle (3 / 2) 0 (CompactFoldHypBridges.modOne σ (hcirc σ.vertexOne z t))
          (CompactFoldHypBridges.modThree σ (hcirc σ.vertexOne z t)) (σ.rotOne (hcirc σ.vertexOne z t)).im
          (CompactFoldHypBridges.cofBridgeOne σ (hcirc σ.vertexOne z t) *
            gOne σ (hcirc σ.vertexOne z t) ^ 2)).re - 3 / 2)
        (DifferentialGeometry.Geometry.Euclidean.twoCircle (3 / 2) 0 (CompactFoldHypBridges.modOne σ (hcirc σ.vertexOne z t))
          (CompactFoldHypBridges.modThree σ (hcirc σ.vertexOne z t)) (σ.rotOne (hcirc σ.vertexOne z t)).im
          (CompactFoldHypBridges.cofBridgeOne σ (hcirc σ.vertexOne z t) * gOne σ (hcirc σ.vertexOne z t) ^ 2)).im := by
    funext t
    exact angleOneAtOne_eq h (norm_hcirc_lt_one hv1 hz1 t)
  rw [e]
  refine ⟨_, ?_, h'⟩
  split_ifs with hw
  · have hr : 0 < (σ.rotOne z).re := Complex.re_pos_of_norm_add_re_pos_of_im_eq_zero hψ hw
    have := Real.sqrt_pos.2 hP0
    positivity
  · apply DifferentialGeometry.Analysis.twoCircle_deriv_pos (by norm_num) hB0 hP0
    have : 0 < compactProfileSlope * c := by unfold compactProfileSlope; positivity
    rw [show (0 - 3 / 2 : ℝ) = -(3 / 2) by norm_num, div_neg, neg_div, neg_neg]
    positivity

theorem exists_hasDerivAt_angleZeroAtTwo {z : ℂ} (hz : z ∈ domZeroThree σ)
    (hpos : 0 < CompactFoldHypBridges.modTwo σ z - ((CompactFoldHypBridges.bridgeZero σ z).re + 3 / 2))
    (hψ : 0 < ‖exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z‖ +
      (exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z).re) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t => angleZeroAtTwo σ (hcirc σ.vertexTwo z t)) d 0 := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domZeroThree hz
  have hv := CompactFoldHypBridges.hd_ne_zero_of_domZeroThree h hz
  have hv2 := CompactFoldHypShape.norm_vertexTwo_lt_one h
  have hA0 : 0 < CompactFoldHypBridges.modTwo σ z := by linarith [(CompactFoldHypBridges.modTwo_mem h hz1).1]
  have hB0 : 0 < CompactFoldHypBridges.modThree σ z := by linarith [(CompactFoldHypBridges.modThree_mem h hz1).1]
  have hP0 : 0 < CompactFoldHypBridges.cofBridgeZero σ z * gZero σ z ^ 2 :=
    mul_pos (CompactFoldHypBridges.cofBridgeZero_pos h hz) (pow_pos (gZero_pos h hz1) 2)
  obtain ⟨c, hc0, hc⟩ := exists_hasDerivAt_canon_hcirc h 2 (u := -exp ((σ.θ₂ : ℂ) * I))
    (Complex.norm_neg_exp_ofReal_mul_I σ.θ₂) hv2 hz1 hv.1 (CompactFoldHypShape.sideTwoThree_pos h) (α := σ.θ₂) (by
      rw [← CompactFoldHypShape.rotTwo_eq_mul_mob h]
      exact CompactFoldHypShape.rotTwo_zero_eq)
  have hB' : HasDerivAt (fun t => CompactFoldHypBridges.modThree σ (hcirc σ.vertexTwo z t))
      ((-(exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z).im) * (compactProfileSlope * c)) 0 := by
    have := (hc.const_mul compactProfileSlope).const_sub 3
    refine this.congr_deriv ?_
    rw [← CompactFoldHypShape.rotTwo_eq_mul_mob h]
    ring
  have hW : HasDerivAt (fun t => -(exp (-((σ.θ₂ : ℂ) * I)) *
      σ.rotTwo (hcirc σ.vertexTwo z t)).im) (-(exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z).re) 0 := by
    have e : (fun t => -(exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo (hcirc σ.vertexTwo z t)).im) =
        fun t : ℝ => -(exp (-((σ.θ₂ : ℂ) * I)) * (σ.rotTwo z * exp ((t : ℂ) * I))).im := by
      funext t
      rw [rotTwo_hcirc h hz1]
    rw [e]
    exact (Complex.hasDerivAt_im_mul_rot _ _).neg
  have hPc : ContDiffAt ℝ ∞ (fun u => CompactFoldHypBridges.cofBridgeZero σ u * gZero σ u ^ 2) z :=
    (contDiffAt_cofBridgeZero h hz).mul ((contDiffAt_gZero z).pow 2)
  have h' := DifferentialGeometry.Analysis.hasDerivAt_negHalfArg_twoCircle_curve (a := -(3 / 2)) (b := 0)
    (by norm_num) (hasDerivAt_hcirc hv2 hz1) (hcirc_zero hv2 hz1)
    (A := CompactFoldHypBridges.modTwo σ) (B := CompactFoldHypBridges.modThree σ)
    (W := fun u => -(exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo u).im)
    (P := fun u => CompactFoldHypBridges.cofBridgeZero σ u * gZero σ u ^ 2) hA0
    (Filter.Eventually.of_forall (modTwo_hcirc h hz1)) hB' hW hPc (CompactFoldHypBridges.isOpen_domZeroThree h) hz
    (fun u hu => mul_pos (CompactFoldHypBridges.cofBridgeZero_pos h hu)
      (pow_pos (gZero_pos h (CompactFoldHypBridges.norm_lt_one_of_domZeroThree hu)) 2))
    (fun u hu => by
      have e := CompactFoldHypBridges.heron_bridgeZero h hu
      rw [wallSide_zero_eq_g h u] at e
      linear_combination e)
    (by
      rw [show DifferentialGeometry.Geometry.Euclidean.twoCircle (-(3 / 2)) 0 (CompactFoldHypBridges.modTwo σ z) (CompactFoldHypBridges.modThree σ z)
          (-(exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z).im) (CompactFoldHypBridges.cofBridgeZero σ z * gZero σ z ^ 2) =
          CompactFoldHypBridges.bridgeZero σ z by
        rw [CompactFoldHypBridges.bridgeZero, DifferentialGeometry.Geometry.Euclidean.twoCircle_swap, wallSide_zero_eq_g h,
          DifferentialGeometry.Geometry.Euclidean.twoCircle_rescale _ _ _ _ _ _ _ (gZero_pos h hz1)], sub_neg_eq_add]
      exact hpos)
  have e : (fun t => angleZeroAtTwo σ (hcirc σ.vertexTwo z t)) = fun t =>
      Analysis.Complex.negHalfArg (CompactFoldHypBridges.modTwo σ (hcirc σ.vertexTwo z t))
        ((DifferentialGeometry.Geometry.Euclidean.twoCircle (-(3 / 2)) 0 (CompactFoldHypBridges.modTwo σ (hcirc σ.vertexTwo z t))
          (CompactFoldHypBridges.modThree σ (hcirc σ.vertexTwo z t))
          (-(exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo (hcirc σ.vertexTwo z t)).im)
          (CompactFoldHypBridges.cofBridgeZero σ (hcirc σ.vertexTwo z t) *
            gZero σ (hcirc σ.vertexTwo z t) ^ 2)).re - -(3 / 2))
        (DifferentialGeometry.Geometry.Euclidean.twoCircle (-(3 / 2)) 0 (CompactFoldHypBridges.modTwo σ (hcirc σ.vertexTwo z t))
          (CompactFoldHypBridges.modThree σ (hcirc σ.vertexTwo z t))
          (-(exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo (hcirc σ.vertexTwo z t)).im)
          (CompactFoldHypBridges.cofBridgeZero σ (hcirc σ.vertexTwo z t) *
            gZero σ (hcirc σ.vertexTwo z t) ^ 2)).im := by
    funext t
    exact angleZeroAtTwo_eq h (norm_hcirc_lt_one hv2 hz1 t)
  rw [e]
  refine ⟨_, ?_, h'⟩
  split_ifs with hw
  · have hr : 0 < (exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z).re :=
      Complex.re_pos_of_norm_add_re_pos_of_im_eq_zero hψ (by linarith)
    have := Real.sqrt_pos.2 hP0
    have : 0 < (exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z).re * Real.sqrt
        (CompactFoldHypBridges.cofBridgeZero σ z * gZero σ z ^ 2) / (2 * |0 - -(3 / 2)| * CompactFoldHypBridges.modTwo σ z) := by
      positivity
    have e2 : -(-(exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z).re * Real.sqrt
        (CompactFoldHypBridges.cofBridgeZero σ z * gZero σ z ^ 2) / (2 * |0 - -(3 / 2)| * CompactFoldHypBridges.modTwo σ z)) =
        (exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z).re * Real.sqrt
        (CompactFoldHypBridges.cofBridgeZero σ z * gZero σ z ^ 2) / (2 * |0 - -(3 / 2)| * CompactFoldHypBridges.modTwo σ z) := by ring
    rw [e2]
    exact this
  · apply DifferentialGeometry.Analysis.twoCircle_deriv_pos (by norm_num) hB0 hP0
    have : 0 < compactProfileSlope * c := by unfold compactProfileSlope; positivity
    rw [show (0 - -(3 / 2) : ℝ) = 3 / 2 by norm_num]
    positivity

theorem exists_hasDerivAt_angleTwoAtOne {z : ℂ} (hz : z ∈ domOneTwo σ)
    (hpos : 0 < CompactFoldHypBridges.modOne σ z - ((CompactFoldHypBridges.bridgeTwo σ z).re - 3 / 2))
    (hψ : 0 < ‖exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z‖ +
      (exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).re) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t => angleTwoAtOne σ (hcirc σ.vertexOne z t)) d 0 := by
  have hz1 := CompactFoldHypBridges.norm_lt_one_of_domOneTwo hz
  have hv := CompactFoldHypBridges.hd_ne_zero_of_domOneTwo h hz
  have hv1 := CompactFoldHypShape.norm_vertexOne_lt_one h
  have hA0 : 0 < CompactFoldHypBridges.modOne σ z := by linarith [(CompactFoldHypBridges.modOne_mem h hz1).1]
  have hB0 : 0 < CompactFoldHypBridges.modTwo σ z := by linarith [(CompactFoldHypBridges.modTwo_mem h hz1).1]
  have hP0 : 0 < CompactFoldHypBridges.cofBridgeTwo σ z * gTwo σ z ^ 2 :=
    mul_pos (CompactFoldHypBridges.cofBridgeTwo_pos h hz) (pow_pos (gTwo_pos h hz1) 2)
  obtain ⟨c, hc0, hc⟩ := exists_hasDerivAt_canon_hcirc h 1 (u := -exp (-((σ.θ₃ : ℂ) * I)))
    (Complex.norm_neg_exp_neg_ofReal_mul_I σ.θ₃) hv1 hz1 hv.1 (CompactFoldHypShape.sideOneTwo_pos h) (α := σ.θ₁) (by
      rw [← CompactFoldHypShape.rotOne_eq_mul_mob h]
      exact CompactFoldHypShape.rotOne_vertexTwo h)
  have hB' : HasDerivAt (fun t => CompactFoldHypBridges.modTwo σ (hcirc σ.vertexOne z t))
      ((-(exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).im) * (-(compactProfileSlope * c))) 0 := by
    have := (hc.const_mul compactProfileSlope).const_add (3 / 2)
    refine this.congr_deriv ?_
    rw [← CompactFoldHypShape.rotOne_eq_mul_mob h]
    ring
  have hW : HasDerivAt (fun t => -(exp (-((σ.θ₁ : ℂ) * I)) *
      σ.rotOne (hcirc σ.vertexOne z t)).im) (-(exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).re) 0 := by
    have e : (fun t => -(exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne (hcirc σ.vertexOne z t)).im) =
        fun t : ℝ => -(exp (-((σ.θ₁ : ℂ) * I)) * (σ.rotOne z * exp ((t : ℂ) * I))).im := by
      funext t
      rw [rotOne_hcirc h hz1]
    rw [e]
    exact (Complex.hasDerivAt_im_mul_rot _ _).neg
  have hPc : ContDiffAt ℝ ∞ (fun u => CompactFoldHypBridges.cofBridgeTwo σ u * gTwo σ u ^ 2) z :=
    (contDiffAt_cofBridgeTwo h hz).mul ((contDiffAt_gTwo h hz1).pow 2)
  have h' := DifferentialGeometry.Analysis.hasDerivAt_negHalfArg_twoCircle_curve (a := 3 / 2) (b := -(3 / 2))
    (by norm_num) (hasDerivAt_hcirc hv1 hz1) (hcirc_zero hv1 hz1)
    (A := CompactFoldHypBridges.modOne σ) (B := CompactFoldHypBridges.modTwo σ)
    (W := fun u => -(exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne u).im)
    (P := fun u => CompactFoldHypBridges.cofBridgeTwo σ u * gTwo σ u ^ 2) hA0
    (Filter.Eventually.of_forall (modOne_hcirc h hz1)) hB' hW hPc (CompactFoldHypBridges.isOpen_domOneTwo h) hz
    (fun u hu => mul_pos (CompactFoldHypBridges.cofBridgeTwo_pos h hu)
      (pow_pos (gTwo_pos h (CompactFoldHypBridges.norm_lt_one_of_domOneTwo hu)) 2))
    (fun u hu => by
      have e := CompactFoldHypBridges.heron_bridgeTwo h hu
      rw [sideTwo_eq_g h (CompactFoldHypBridges.norm_lt_one_of_domOneTwo hu)] at e
      linear_combination e)
    (by
      rw [show DifferentialGeometry.Geometry.Euclidean.twoCircle (3 / 2) (-(3 / 2)) (CompactFoldHypBridges.modOne σ z) (CompactFoldHypBridges.modTwo σ z)
          (-(exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).im) (CompactFoldHypBridges.cofBridgeTwo σ z * gTwo σ z ^ 2) =
          CompactFoldHypBridges.bridgeTwo σ z by
        rw [CompactFoldHypBridges.bridgeTwo, sideTwo_eq_g h hz1, DifferentialGeometry.Geometry.Euclidean.twoCircle_rescale _ _ _ _ _ _ _ (gTwo_pos h hz1)]]
      exact hpos)
  have e : (fun t => angleTwoAtOne σ (hcirc σ.vertexOne z t)) = fun t =>
      Analysis.Complex.negHalfArg (CompactFoldHypBridges.modOne σ (hcirc σ.vertexOne z t))
        ((DifferentialGeometry.Geometry.Euclidean.twoCircle (3 / 2) (-(3 / 2)) (CompactFoldHypBridges.modOne σ (hcirc σ.vertexOne z t))
          (CompactFoldHypBridges.modTwo σ (hcirc σ.vertexOne z t))
          (-(exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne (hcirc σ.vertexOne z t)).im)
          (CompactFoldHypBridges.cofBridgeTwo σ (hcirc σ.vertexOne z t) *
            gTwo σ (hcirc σ.vertexOne z t) ^ 2)).re - 3 / 2)
        (DifferentialGeometry.Geometry.Euclidean.twoCircle (3 / 2) (-(3 / 2)) (CompactFoldHypBridges.modOne σ (hcirc σ.vertexOne z t))
          (CompactFoldHypBridges.modTwo σ (hcirc σ.vertexOne z t))
          (-(exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne (hcirc σ.vertexOne z t)).im)
          (CompactFoldHypBridges.cofBridgeTwo σ (hcirc σ.vertexOne z t) *
            gTwo σ (hcirc σ.vertexOne z t) ^ 2)).im := by
    funext t
    exact angleTwoAtOne_eq h (norm_hcirc_lt_one hv1 hz1 t)
  rw [e]
  refine ⟨_, ?_, h'⟩
  split_ifs with hw
  · have hr : 0 < (exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).re :=
      Complex.re_pos_of_norm_add_re_pos_of_im_eq_zero hψ (by linarith)
    have := Real.sqrt_pos.2 hP0
    have : 0 < (exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).re * Real.sqrt
        (CompactFoldHypBridges.cofBridgeTwo σ z * gTwo σ z ^ 2) / (2 * |-(3 / 2) - 3 / 2| * CompactFoldHypBridges.modOne σ z) := by
      positivity
    have e2 : -(-(exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).re * Real.sqrt
        (CompactFoldHypBridges.cofBridgeTwo σ z * gTwo σ z ^ 2) / (2 * |-(3 / 2) - 3 / 2| * CompactFoldHypBridges.modOne σ z)) =
        (exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).re * Real.sqrt
        (CompactFoldHypBridges.cofBridgeTwo σ z * gTwo σ z ^ 2) / (2 * |-(3 / 2) - 3 / 2| * CompactFoldHypBridges.modOne σ z) := by ring
    rw [e2]
    exact this
  · apply DifferentialGeometry.Analysis.twoCircle_deriv_pos (by norm_num) hB0 hP0
    have : 0 < compactProfileSlope * c := by unfold compactProfileSlope; positivity
    rw [show (-(3 / 2) - 3 / 2 : ℝ) = -3 by norm_num, div_neg, neg_div, neg_neg]
    positivity

end Hyp



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
