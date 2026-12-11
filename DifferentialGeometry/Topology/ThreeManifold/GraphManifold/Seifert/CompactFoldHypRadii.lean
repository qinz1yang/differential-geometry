module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypTriangle
public import Mathlib.Analysis.Complex.Trigonometric
public import DifferentialGeometry.Geometry.Hyperbolic.CanonicalRadii
public import DifferentialGeometry.Geometry.Hyperbolic.CanonicalCoordinates
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSphCanon
public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Analysis.Complex.Circle
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic
import all DifferentialGeometry.Geometry.Hyperbolic.CanonicalCoordinates

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate

open DifferentialGeometry.Geometry.Hyperbolic (norm_mob_ofReal_lt_one bracket_identity_real canon_add_aux bracketCof cay uncay cay_pos radTan oplus_radTan uncay_lt_one neg_one_lt_uncay uncay_pos cay_mul_cay cay_lt_cay radTan_comm radTan_lt_one radTan_pos)

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypRadii



def pairCof (t a b : ℝ) (W : ℂ) : ℝ :=
  (1 + a * b) / ((1 - ‖W‖ * a) * (1 - ‖Complex.diskMoebius (t : ℂ) W‖ * b)) *
    bracketCof t W.re W.im ‖W‖ ‖Complex.diskMoebius (t : ℂ) W‖

theorem pairCof_eq (t a b : ℝ) (W : ℂ) :
    pairCof t a b W = _root_.DifferentialGeometry.Geometry.Hyperbolic.pairCof t a b W := rfl

def pairDom (t : ℝ) : Set ℂ :=
  {W | ‖W‖ < 1 ∧ 0 < ‖W‖ + W.re ∧ 0 < ‖Complex.diskMoebius (t : ℂ) W‖ * (1 - t * W.re) + t - W.re}

theorem pairDom_eq (t : ℝ) : pairDom t = _root_.DifferentialGeometry.Geometry.Hyperbolic.pairDom t := rfl

theorem pair_bracket {t a b : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hab : Geometry.Hyperbolic.oplus a b = t) {W : ℂ} (hW : W ∈ pairDom t) :
    (‖W‖ - a) / (1 - ‖W‖ * a) + (‖Complex.diskMoebius (t : ℂ) W‖ - b) / (1 - ‖Complex.diskMoebius (t : ℂ) W‖ * b) =
      W.im ^ 2 * pairCof t a b W := by
  exact _root_.DifferentialGeometry.Geometry.Hyperbolic.pair_bracket ht0 ht1 ha0 ha1 hb0 hb1 hab hW

theorem pairCof_pos {t a b : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) {W : ℂ} (hW : W ∈ pairDom t) : 0 < pairCof t a b W := by
  exact _root_.DifferentialGeometry.Geometry.Hyperbolic.pairCof_pos ht0 ht1 ha0 ha1 hb0 hb1 hW

theorem mem_pairDom {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {W : ℂ} (hW : ‖W‖ < 1)
    (h1 : W.im ≠ 0 ∨ 0 < W.re) (h2 : W.im ≠ 0 ∨ W.re < t) : W ∈ pairDom t := by
  refine ⟨hW, Complex.pos_norm_add_re h1, ?_⟩
  have hX : W.re < 1 := lt_of_le_of_lt (Complex.re_le_norm W) hW
  have hm0 := norm_nonneg (Complex.diskMoebius (t : ℂ) W)
  rcases h2 with h2 | h2
  · exact Geometry.Hyperbolic.bracket_den_pos_of_im_ne_zero ht0 ht1 hX h2 hm0
      (by linear_combination Complex.norm_diskMoebius_ofReal_sq (Geometry.Hyperbolic.one_sub_ofReal_mul_ne_zero ht0 ht1 hW))
  · exact Geometry.Hyperbolic.bracket_den_pos_of_re_lt ht0 ht1 hX h2 hm0

variable (σ : CompactShape)

def tauOne : ℝ := radTan (CompactShape.sphTOneTwo σ) (CompactShape.sideTanOne σ) (CompactShape.sideTanTwo σ)

def tauTwo : ℝ := radTan (CompactShape.sphTOneTwo σ) (CompactShape.sideTanTwo σ) (CompactShape.sideTanOne σ)

def tauThree : ℝ := radTan (CompactShape.sideTanOne σ) (CompactShape.sideTanTwo σ) (CompactShape.sphTOneTwo σ)

def tau : Fin 3 → ℝ
  | 0 => tauOne σ
  | 1 => tauTwo σ
  | 2 => tauThree σ

def hd : Fin 3 → ℂ → ℝ
  | 0 => fun z => ‖Complex.diskMoebius σ.vertexOne z‖
  | 1 => fun z => ‖Complex.diskMoebius σ.vertexTwo z‖
  | 2 => fun z => ‖z‖

def canon (j : Fin 3) (z : ℂ) : ℝ := (hd σ j z - tau σ j) / (1 - hd σ j z * tau σ j)

def cofZeroThree (z : ℂ) : ℝ := pairCof (CompactShape.sideTanTwo σ) (tauThree σ) (tauTwo σ) z

def cofOneThree (z : ℂ) : ℝ :=
  pairCof (CompactShape.sideTanOne σ) (tauThree σ) (tauOne σ) (exp (-((σ.θ₃ : ℂ) * I)) * z)

def cofOneTwo (z : ℂ) : ℝ :=
  pairCof (CompactShape.sphTOneTwo σ) (tauTwo σ) (tauOne σ) (σ.rotTwo z) /
    normSq (1 - σ.vertexTwo * z) ^ 2

def domZeroThree : Set ℂ := pairDom (CompactShape.sideTanTwo σ)

def domOneThree : Set ℂ := {z | exp (-((σ.θ₃ : ℂ) * I)) * z ∈ pairDom (CompactShape.sideTanOne σ)}

def domOneTwo : Set ℂ := {z | ‖z‖ < 1 ∧ σ.rotTwo z ∈ pairDom (CompactShape.sphTOneTwo σ)}

variable {σ}

section Hyp

variable (h : σ.curv = .hyperbolic)
include h

theorem tauOne_pos : 0 < tauOne σ := by
  have a : 0 < CompactShape.sphTOneTwo σ ∧ CompactShape.sphTOneTwo σ < 1 := ⟨CompactFoldHypShape.sideOneTwo_pos h, CompactFoldHypShape.sideOneTwo_lt_one h⟩
  have b : 0 < CompactShape.sideTanOne σ ∧ CompactShape.sideTanOne σ < 1 :=
    ⟨CompactFoldHypShape.sideOneThree_pos h, CompactFoldHypShape.sideOneThree_lt_one h⟩
  have c : 0 < CompactShape.sideTanTwo σ ∧ CompactShape.sideTanTwo σ < 1 :=
    ⟨CompactFoldHypShape.sideTwoThree_pos h, CompactFoldHypShape.sideTwoThree_lt_one h⟩
  exact radTan_pos (by linarith) a.2 (by linarith) b.2 (by linarith) c.2 (CompactFoldHypShape.oplus_one h)
    (Geometry.Hyperbolic.oplus_lt_one a.2 b.2 (by nlinarith))

theorem tauTwo_pos : 0 < tauTwo σ := by
  have a : 0 < CompactShape.sphTOneTwo σ ∧ CompactShape.sphTOneTwo σ < 1 := ⟨CompactFoldHypShape.sideOneTwo_pos h, CompactFoldHypShape.sideOneTwo_lt_one h⟩
  have b : 0 < CompactShape.sideTanOne σ ∧ CompactShape.sideTanOne σ < 1 :=
    ⟨CompactFoldHypShape.sideOneThree_pos h, CompactFoldHypShape.sideOneThree_lt_one h⟩
  have c : 0 < CompactShape.sideTanTwo σ ∧ CompactShape.sideTanTwo σ < 1 :=
    ⟨CompactFoldHypShape.sideTwoThree_pos h, CompactFoldHypShape.sideTwoThree_lt_one h⟩
  exact radTan_pos (by linarith) a.2 (by linarith) c.2 (by linarith) b.2 (CompactFoldHypShape.oplus_two h)
    (Geometry.Hyperbolic.oplus_lt_one a.2 c.2 (by nlinarith))

theorem tauThree_pos : 0 < tauThree σ := by
  have a : 0 < CompactShape.sphTOneTwo σ ∧ CompactShape.sphTOneTwo σ < 1 := ⟨CompactFoldHypShape.sideOneTwo_pos h, CompactFoldHypShape.sideOneTwo_lt_one h⟩
  have b : 0 < CompactShape.sideTanOne σ ∧ CompactShape.sideTanOne σ < 1 :=
    ⟨CompactFoldHypShape.sideOneThree_pos h, CompactFoldHypShape.sideOneThree_lt_one h⟩
  have c : 0 < CompactShape.sideTanTwo σ ∧ CompactShape.sideTanTwo σ < 1 :=
    ⟨CompactFoldHypShape.sideTwoThree_pos h, CompactFoldHypShape.sideTwoThree_lt_one h⟩
  exact radTan_pos (by linarith) b.2 (by linarith) c.2 (by linarith) a.2 (CompactFoldHypShape.oplus_three h)
    (Geometry.Hyperbolic.oplus_lt_one b.2 c.2 (by nlinarith))

omit h in
theorem tauOne_lt_one : tauOne σ < 1 := radTan_lt_one _ _ _

omit h in
theorem tauTwo_lt_one : tauTwo σ < 1 := radTan_lt_one _ _ _

omit h in
theorem tauThree_lt_one : tauThree σ < 1 := radTan_lt_one _ _ _

theorem oplus_tauOne_tauThree : Geometry.Hyperbolic.oplus (tauOne σ) (tauThree σ) = CompactShape.sideTanOne σ := by
  have a : 0 < CompactShape.sphTOneTwo σ ∧ CompactShape.sphTOneTwo σ < 1 := ⟨CompactFoldHypShape.sideOneTwo_pos h, CompactFoldHypShape.sideOneTwo_lt_one h⟩
  have b : 0 < CompactShape.sideTanOne σ ∧ CompactShape.sideTanOne σ < 1 :=
    ⟨CompactFoldHypShape.sideOneThree_pos h, CompactFoldHypShape.sideOneThree_lt_one h⟩
  have c : 0 < CompactShape.sideTanTwo σ ∧ CompactShape.sideTanTwo σ < 1 :=
    ⟨CompactFoldHypShape.sideTwoThree_pos h, CompactFoldHypShape.sideTwoThree_lt_one h⟩
  rw [tauOne, radTan_comm, tauThree]
  exact oplus_radTan (by linarith) b.2 (by linarith) a.2 (by linarith) c.2

theorem oplus_tauTwo_tauThree : Geometry.Hyperbolic.oplus (tauTwo σ) (tauThree σ) = CompactShape.sideTanTwo σ := by
  have a : 0 < CompactShape.sphTOneTwo σ ∧ CompactShape.sphTOneTwo σ < 1 := ⟨CompactFoldHypShape.sideOneTwo_pos h, CompactFoldHypShape.sideOneTwo_lt_one h⟩
  have b : 0 < CompactShape.sideTanOne σ ∧ CompactShape.sideTanOne σ < 1 :=
    ⟨CompactFoldHypShape.sideOneThree_pos h, CompactFoldHypShape.sideOneThree_lt_one h⟩
  have c : 0 < CompactShape.sideTanTwo σ ∧ CompactShape.sideTanTwo σ < 1 :=
    ⟨CompactFoldHypShape.sideTwoThree_pos h, CompactFoldHypShape.sideTwoThree_lt_one h⟩
  rw [tauTwo, radTan_comm, tauThree, radTan_comm (CompactShape.sideTanOne σ)]
  exact oplus_radTan (by linarith) c.2 (by linarith) a.2 (by linarith) b.2

theorem oplus_tauOne_tauTwo : Geometry.Hyperbolic.oplus (tauOne σ) (tauTwo σ) = CompactShape.sphTOneTwo σ := by
  have a : 0 < CompactShape.sphTOneTwo σ ∧ CompactShape.sphTOneTwo σ < 1 := ⟨CompactFoldHypShape.sideOneTwo_pos h, CompactFoldHypShape.sideOneTwo_lt_one h⟩
  have b : 0 < CompactShape.sideTanOne σ ∧ CompactShape.sideTanOne σ < 1 :=
    ⟨CompactFoldHypShape.sideOneThree_pos h, CompactFoldHypShape.sideOneThree_lt_one h⟩
  have c : 0 < CompactShape.sideTanTwo σ ∧ CompactShape.sideTanTwo σ < 1 :=
    ⟨CompactFoldHypShape.sideTwoThree_pos h, CompactFoldHypShape.sideTwoThree_lt_one h⟩
  exact oplus_radTan (by linarith) a.2 (by linarith) b.2 (by linarith) c.2

theorem tau_mem (j : Fin 3) : 0 < tau σ j ∧ tau σ j < 1 := by
  fin_cases j
  · exact ⟨tauOne_pos h, tauOne_lt_one⟩
  · exact ⟨tauTwo_pos h, tauTwo_lt_one⟩
  · exact ⟨tauThree_pos h, tauThree_lt_one⟩

theorem hd_lt_one (j : Fin 3) {z : ℂ} (hz : ‖z‖ < 1) : hd σ j z < 1 := by
  fin_cases j
  · exact Complex.norm_diskMoebius_lt_one (CompactFoldHypShape.norm_vertexOne_lt_one h) hz
  · exact Complex.norm_diskMoebius_lt_one (CompactFoldHypShape.norm_vertexTwo_lt_one h) hz
  · exact hz

omit h in
theorem hd_nonneg (j : Fin 3) (z : ℂ) : 0 ≤ hd σ j z := by
  fin_cases j <;> exact norm_nonneg _

theorem abs_canon_lt_one (j : Fin 3) {z : ℂ} (hz : ‖z‖ < 1) : |canon σ j z| < 1 := by
  have h1 := hd_lt_one h j hz
  have h0 := hd_nonneg (σ := σ) j z
  obtain ⟨t0, t1⟩ := tau_mem h j
  have hD : 0 < 1 - hd σ j z * tau σ j := by nlinarith
  rw [canon, abs_lt, lt_div_iff₀ hD, div_lt_one hD]
  constructor <;> nlinarith

omit h in
theorem norm_mob_vertexOne_eq (z : ℂ) :
    ‖Complex.diskMoebius σ.vertexOne z‖ = ‖Complex.diskMoebius (CompactShape.sideTanOne σ : ℂ) (exp (-((σ.θ₃ : ℂ) * I)) * z)‖ := by
  have hu : ‖exp ((σ.θ₃ : ℂ) * I)‖ = 1 := _root_.Complex.norm_exp_ofReal_mul_I _
  have ez : z = exp ((σ.θ₃ : ℂ) * I) * (exp (-((σ.θ₃ : ℂ) * I)) * z) := by
    rw [← mul_assoc, Geometry.Euclidean.EuclidShape.exp_mul_I_mul_exp_neg, one_mul]
  conv_lhs => rw [σ.vertexOne_eq_ray, mul_comm, ez, Complex.diskMoebius_mul_mul hu, norm_mul, hu, one_mul]

theorem canon_add_canon_zero_three {z : ℂ} (hz : z ∈ domZeroThree σ) :
    canon σ 1 z + canon σ 2 z = σ.wallSide 0 z ^ 2 * cofZeroThree σ z := by
  have e := _root_.DifferentialGeometry.Geometry.Hyperbolic.pair_bracket
    (CompactFoldHypShape.sideTwoThree_pos h) (CompactFoldHypShape.sideTwoThree_lt_one h) (tauThree_pos h)
    tauThree_lt_one (tauTwo_pos h) tauTwo_lt_one
    (by rw [Geometry.Hyperbolic.oplus_comm]; exact oplus_tauTwo_tauThree h) hz
  rw [add_comm]
  exact e

theorem canon_add_canon_one_three {z : ℂ} (hz : z ∈ domOneThree σ) :
    canon σ 0 z + canon σ 2 z = σ.wallSide 1 z ^ 2 * cofOneThree σ z := by
  have e := _root_.DifferentialGeometry.Geometry.Hyperbolic.pair_bracket
    (CompactFoldHypShape.sideOneThree_pos h) (CompactFoldHypShape.sideOneThree_lt_one h) (tauThree_pos h)
    tauThree_lt_one (tauOne_pos h) tauOne_lt_one
    (by rw [Geometry.Hyperbolic.oplus_comm]; exact oplus_tauOne_tauThree h) hz
  have hn : ‖exp (-((σ.θ₃ : ℂ) * I)) * z‖ = ‖z‖ := by
    rw [norm_mul, show -((σ.θ₃ : ℂ) * I) = ((-σ.θ₃ : ℝ) : ℂ) * I by push_cast; ring,
      _root_.Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hn, ← norm_mob_vertexOne_eq] at e
  rw [add_comm, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypShape.wallSide_one_eq_neg_im, neg_sq]
  exact e

theorem canon_add_canon_one_two {z : ℂ} (hz : z ∈ domOneTwo σ) :
    canon σ 0 z + canon σ 1 z = σ.wallSide 2 z ^ 2 * cofOneTwo σ z := by
  have e := _root_.DifferentialGeometry.Geometry.Hyperbolic.pair_bracket
    (CompactFoldHypShape.sideOneTwo_pos h) (CompactFoldHypShape.sideOneTwo_lt_one h) (tauTwo_pos h)
    tauTwo_lt_one (tauOne_pos h) tauOne_lt_one
    (by rw [Geometry.Hyperbolic.oplus_comm]; exact oplus_tauOne_tauTwo h) hz.2
  rw [← pairCof_eq] at e
  have h1 := CompactFoldHypTriangle.norm_disc_vertexOne_eq h hz.1
  rw [CompactShape.disc_eq_mob h] at h1
  rw [CompactFoldHypShape.norm_rotTwo h, ← h1] at e
  have hN := Complex.normSq_pos.2 (CompactFoldHypShape.one_sub_vertexTwo_mul_ne_zero h hz.1)
  rw [add_comm, CompactFoldHypShape.wallSide_two_eq_rotTwo h, cofOneTwo]
  change (‖Complex.diskMoebius σ.vertexTwo z‖ - tauTwo σ) / (1 - ‖Complex.diskMoebius σ.vertexTwo z‖ * tauTwo σ) +
    (‖Complex.diskMoebius σ.vertexOne z‖ - tauOne σ) / (1 - ‖Complex.diskMoebius σ.vertexOne z‖ * tauOne σ) = _
  rw [e]
  field_simp

theorem cofZeroThree_pos {z : ℂ} (hz : z ∈ domZeroThree σ) : 0 < cofZeroThree σ z :=
  pairCof_pos (CompactFoldHypShape.sideTwoThree_pos h) (CompactFoldHypShape.sideTwoThree_lt_one h) (tauThree_pos h) tauThree_lt_one
    (tauTwo_pos h) tauTwo_lt_one hz

theorem cofOneThree_pos {z : ℂ} (hz : z ∈ domOneThree σ) : 0 < cofOneThree σ z :=
  pairCof_pos (CompactFoldHypShape.sideOneThree_pos h) (CompactFoldHypShape.sideOneThree_lt_one h) (tauThree_pos h) tauThree_lt_one
    (tauOne_pos h) tauOne_lt_one hz

theorem cofOneTwo_pos {z : ℂ} (hz : z ∈ domOneTwo σ) : 0 < cofOneTwo σ z := by
  have hN := Complex.normSq_pos.2 (CompactFoldHypShape.one_sub_vertexTwo_mul_ne_zero h hz.1)
  have := pairCof_pos (CompactFoldHypShape.sideOneTwo_pos h) (CompactFoldHypShape.sideOneTwo_lt_one h) (tauTwo_pos h) tauTwo_lt_one
    (tauOne_pos h) tauOne_lt_one hz.2
  unfold cofOneTwo
  positivity

omit h in
theorem re_nonneg_of_mem {z : ℂ} (hz : z ∈ σ.triangle) : 0 ≤ z.re :=
  Complex.re_nonneg_of_im_exp_neg_mul_nonpos (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape.θ₃_le σ) (CompactFoldHypShape.sector_three hz).1 (CompactFoldHypShape.sector_three hz).2

theorem mem_domZeroThree {z : ℂ} (hz : z ∈ σ.triangle) (h0 : z ≠ 0) (h2 : z ≠ σ.vertexTwo) :
    z ∈ domZeroThree σ := by
  have hz1 := CompactFoldHypShape.norm_lt_one_of_mem h hz
  have hre := re_nonneg_of_mem hz
  have t0 := CompactFoldHypShape.sideTwoThree_pos h
  have t1 := CompactFoldHypShape.sideTwoThree_lt_one h
  apply mem_pairDom t0 t1 hz1
  · by_cases hi : z.im = 0
    · right
      rcases hre.lt_or_eq with hr | hr
      · exact hr
      · exact absurd (Complex.ext (by simp [← hr]) (by simp [hi])) h0
    · exact Or.inl hi
  · by_cases hi : z.im = 0
    · right
      by_contra hc
      push Not at hc
      have hx : z = (z.re : ℂ) := Complex.eq_ofReal_re_of_im_eq_zero hi
      rcases hc.lt_or_eq with hc | hc
      · have hw := hz.2 2
        rw [hx, CompactFoldHypTriangle.wallSide_two_ofReal h] at hw
        have hr1 : z.re < 1 := lt_of_le_of_lt (Complex.re_le_norm z) hz1
        have : 0 < 1 - CompactShape.sideTanTwo σ * z.re := by nlinarith
        have := mul_pos (mul_pos (Geometry.Euclidean.EuclidShape.sin_pos_aux (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ))
          (show 0 < z.re - CompactShape.sideTanTwo σ by linarith)) this
        nlinarith
      · exact h2 (by rw [hx, σ.vertexTwo_eq_real, hc])
    · exact Or.inl hi

theorem mem_domOneThree {z : ℂ} (hz : z ∈ σ.triangle) (h0 : z ≠ 0) (h1 : z ≠ σ.vertexOne) :
    z ∈ domOneThree σ := by
  have hz1 := CompactFoldHypShape.norm_lt_one_of_mem h hz
  set W := exp (-((σ.θ₃ : ℂ) * I)) * z with hW
  have hn : ‖W‖ = ‖z‖ := by
    rw [hW, norm_mul, show -((σ.θ₃ : ℂ) * I) = ((-σ.θ₃ : ℝ) : ℂ) * I by push_cast; ring,
      _root_.Complex.norm_exp_ofReal_mul_I, one_mul]
  have ez : z = exp ((σ.θ₃ : ℂ) * I) * W := by
    rw [hW, ← mul_assoc, Geometry.Euclidean.EuclidShape.exp_mul_I_mul_exp_neg, one_mul]
  have hWi : W.im = -σ.wallSide 1 z := by
    rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypShape.wallSide_one_eq_neg_im, neg_neg]
  have hre : 0 ≤ W.re := by
    have e1 : (conj W).im = σ.wallSide 1 z := by rw [Complex.conj_im, hWi, neg_neg]
    have e2 : (exp (-((σ.θ₃ : ℂ) * I)) * conj W).im = -z.im := by
      have : exp (-((σ.θ₃ : ℂ) * I)) * conj W = conj z := by
        rw [hW, map_mul, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal,
          Complex.conj_I, ← mul_assoc, ← Complex.exp_add]
        ring_nf
        rw [Complex.exp_zero, one_mul]
      rw [this, Complex.conj_im]
    have := Complex.re_nonneg_of_im_exp_neg_mul_nonpos (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape.θ₃_le σ) (W := conj W) (by rw [e1]; exact hz.2 1)
      (by rw [e2]; have h00 : 0 ≤ z.im := hz.2 0; linarith)
    rwa [Complex.conj_re] at this
  have t0 := CompactFoldHypShape.sideOneThree_pos h
  have t1 := CompactFoldHypShape.sideOneThree_lt_one h
  change W ∈ pairDom (CompactShape.sideTanOne σ)
  apply mem_pairDom t0 t1 (by rw [hn]; exact hz1)
  · by_cases hi : W.im = 0
    · right
      rcases hre.lt_or_eq with hr | hr
      · exact hr
      · have : W = 0 := Complex.ext (by simp [← hr]) (by simp [hi])
        exact absurd (by rw [ez, this, mul_zero]) h0
    · exact Or.inl hi
  · by_cases hi : W.im = 0
    · right
      by_contra hc
      push Not at hc
      have hx : W = (W.re : ℂ) := Complex.eq_ofReal_re_of_im_eq_zero hi
      rcases hc.lt_or_eq with hc | hc
      · have hw := hz.2 2
        have hr := CompactFoldHypTriangle.wallSide_two_ray h W.re
        rw [← mul_comm (exp _), ← hx, ← ez] at hr
        have hr1 : W.re < 1 := lt_of_le_of_lt (Complex.re_le_norm W) (by rw [hn]; exact hz1)
        have a1 : 0 < 1 - CompactShape.sideTanOne σ * W.re := by nlinarith
        have a2 := mul_pos (mul_pos (mul_pos (CompactFoldHypShape.sideTwoThree_pos h)
          (Geometry.Euclidean.EuclidShape.sin_pos_aux (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ))) (show 0 < W.re - CompactShape.sideTanOne σ by linarith)) a1
        nlinarith
      · exact h1 (by rw [ez, hx, σ.vertexOne_eq_ray, hc, mul_comm])
    · exact Or.inl hi

theorem rotTwo_injOn {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (e : σ.rotTwo z = σ.rotTwo w) :
    z = w := by
  rw [CompactFoldHypShape.rotTwo_eq_mul_mob h, CompactFoldHypShape.rotTwo_eq_mul_mob h] at e
  have e' := mul_left_cancel₀ (neg_ne_zero.2 (Complex.exp_ne_zero _)) e
  rw [← mobInv_mob (CompactFoldHypShape.normSq_vertexTwo_ne_one h)
      (one_sub_conj_mul_ne_zero (CompactFoldHypShape.norm_vertexTwo_lt_one h) hz), e',
    mobInv_mob (CompactFoldHypShape.normSq_vertexTwo_ne_one h)
      (one_sub_conj_mul_ne_zero (CompactFoldHypShape.norm_vertexTwo_lt_one h) hw)]

theorem rotTwo_vertexTwo : σ.rotTwo σ.vertexTwo = 0 := by
  rw [CompactFoldHypShape.rotTwo_eq_mul_mob h, Complex.diskMoebius_self, mul_zero]

theorem mem_domOneTwo {z : ℂ} (hz : z ∈ σ.triangle) (h1 : z ≠ σ.vertexOne)
    (h2 : z ≠ σ.vertexTwo) : z ∈ domOneTwo σ := by
  have hz1 := CompactFoldHypShape.norm_lt_one_of_mem h hz
  set W := σ.rotTwo z with hW
  have hW1 : ‖W‖ < 1 := CompactFoldHypShape.norm_rotTwo_lt_one h hz1
  have hs := CompactFoldHypShape.sector_two h hz
  have hre : 0 ≤ W.re := Complex.re_nonneg_of_im_exp_neg_mul_nonpos (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ) hs.1 hs.2
  have t0 := CompactFoldHypShape.sideOneTwo_pos h
  have t1 := CompactFoldHypShape.sideOneTwo_lt_one h
  refine ⟨hz1, mem_pairDom t0 t1 hW1 ?_ ?_⟩
  · by_cases hi : W.im = 0
    · right
      rcases hre.lt_or_eq with hr | hr
      · exact hr
      · have : W = 0 := Complex.ext (by simp [← hr]) (by simp [hi])
        refine absurd (rotTwo_injOn h hz1 (CompactFoldHypShape.norm_vertexTwo_lt_one h) ?_) h2
        rw [← hW, this, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypRadii.rotTwo_vertexTwo h]
    · exact Or.inl hi
  · by_cases hi : W.im = 0
    · right
      by_contra hc
      push Not at hc
      have hx : W = (W.re : ℂ) := Complex.eq_ofReal_re_of_im_eq_zero hi
      rcases hc.lt_or_eq with hc | hc
      · have hr1 : W.re < 1 := lt_of_le_of_lt (Complex.re_le_norm W) hW1
        have hone := (CompactFoldHypShape.sector_one h hz).1
        rw [CompactFoldHypShape.rotOne_eq_mob_rotTwo h hz1, ← hW, hx, Geometry.Hyperbolic.diskMoebius_ofReal,
          exp_ofReal_mul_I] at hone
        simp only [neg_mul, neg_im, mul_im, add_re, add_im, ofReal_re, ofReal_im, mul_re,
          I_re, I_im, mul_zero, sub_zero, add_zero, mul_one, zero_add] at hone
        have a1 : 0 < 1 - CompactShape.sphTOneTwo σ * W.re := by nlinarith
        have a2 : 0 < (W.re - CompactShape.sphTOneTwo σ) / (1 - CompactShape.sphTOneTwo σ * W.re) :=
          div_pos (by linarith) a1
        have a3 := Geometry.Euclidean.EuclidShape.sin_pos_aux (_root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ)
        nlinarith
      · refine absurd (rotTwo_injOn h hz1 (CompactFoldHypShape.norm_vertexOne_lt_one h) ?_) h1
        rw [← hW, hx, CompactFoldHypShape.rotTwo_vertexOne h, hW, ← hc]
    · exact Or.inl hi

end Hyp



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypRadii
