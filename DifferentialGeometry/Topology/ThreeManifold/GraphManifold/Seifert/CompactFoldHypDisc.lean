module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSpec
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldGenericShape
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldApex
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Hyperbolic.CanonicalCoordinates
public import DifferentialGeometry.Analysis.Complex.ConformalJacobian
import all DifferentialGeometry.Geometry.Hyperbolic.CanonicalCoordinates

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate ContDiff

open DifferentialGeometry.Geometry.Hyperbolic (one_sub_normSq_mob normSq_mob_lt_one norm_mob_lt_one normSq_mob_eq)

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace HypFold

def mobInv (a w : ℂ) : ℂ := (w + a) / (1 + conj a * w)

theorem mob_self (a : ℂ) : diskMoebius a a = 0 := by
  simp [diskMoebius]

theorem mob_zero_left (z : ℂ) : diskMoebius 0 z = z := by
  simp [diskMoebius]

theorem mob_zero_right (a : ℂ) : diskMoebius a 0 = -a := by
  simp [diskMoebius]

theorem normSq_lt_one_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) : normSq z < 1 := by
  rw [← Complex.sq_norm]
  nlinarith [norm_nonneg z]

theorem norm_conj_mul_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖conj a * z‖ < 1 := by
  rw [norm_mul, Complex.norm_conj]
  nlinarith [norm_nonneg a, norm_nonneg z]

theorem one_sub_conj_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - conj a * z ≠ 0 := by
  intro h
  have h1 : conj a * z = 1 := (sub_eq_zero.1 h).symm
  have := norm_conj_mul_lt_one ha hz
  rw [h1, norm_one] at this
  exact lt_irrefl _ this

theorem one_add_conj_mul_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    1 + conj a * w ≠ 0 := by
  have h := one_sub_conj_mul_ne_zero ha (show ‖-w‖ < 1 by rwa [norm_neg])
  rwa [mul_neg, sub_neg_eq_add] at h

theorem one_sub_normSq_mob {a z : ℂ} (h : 1 - conj a * z ≠ 0) :
    1 - normSq (diskMoebius a z) = (1 - normSq a) * (1 - normSq z) / normSq (1 - conj a * z) := by
  exact DifferentialGeometry.Geometry.Hyperbolic.one_sub_normSq_mob h

theorem normSq_mob_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : normSq (diskMoebius a z) < 1 := by
  exact DifferentialGeometry.Geometry.Hyperbolic.normSq_mob_lt_one ha hz

theorem norm_mob_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖diskMoebius a z‖ < 1 := by
  exact DifferentialGeometry.Geometry.Hyperbolic.norm_mob_lt_one ha hz

theorem one_sub_conj_mul_self_ne_zero {a : ℂ} (ha : normSq a ≠ 1) : (1 : ℂ) - conj a * a ≠ 0 := by
  rw [mul_comm, Complex.mul_conj]
  intro h
  apply ha
  have := congrArg Complex.re h
  simp at this
  linarith

theorem mob_mobInv {a w : ℂ} (ha : normSq a ≠ 1) (hw : 1 + conj a * w ≠ 0) :
    diskMoebius a (mobInv a w) = w := by
  have ha' := one_sub_conj_mul_self_ne_zero ha
  have hnum : (w + a) / (1 + conj a * w) - a = w * (1 - conj a * a) / (1 + conj a * w) := by
    rw [eq_div_iff hw, sub_mul, div_mul_cancel₀ _ hw]
    ring
  have hden : 1 - conj a * ((w + a) / (1 + conj a * w)) =
      (1 - conj a * a) / (1 + conj a * w) := by
    rw [eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw]
    ring
  rw [diskMoebius, mobInv, hnum, hden, div_div_div_cancel_right₀ hw, mul_div_assoc, div_self ha', mul_one]

theorem mobInv_mob {a z : ℂ} (ha : normSq a ≠ 1) (hz : 1 - conj a * z ≠ 0) :
    mobInv a (diskMoebius a z) = z := by
  have ha' := one_sub_conj_mul_self_ne_zero ha
  have hnum : (z - a) / (1 - conj a * z) + a = z * (1 - conj a * a) / (1 - conj a * z) := by
    rw [eq_div_iff hz, add_mul, div_mul_cancel₀ _ hz]
    ring
  have hden : 1 + conj a * ((z - a) / (1 - conj a * z)) =
      (1 - conj a * a) / (1 - conj a * z) := by
    rw [eq_div_iff hz, add_mul, mul_assoc, div_mul_cancel₀ _ hz]
    ring
  rw [mobInv, diskMoebius, hnum, hden, div_div_div_cancel_right₀ hz, mul_div_assoc, div_self ha', mul_one]

theorem one_add_conj_mul_mob {a z : ℂ} (h : 1 - conj a * z ≠ 0) :
    1 + conj a * diskMoebius a z = (1 - normSq a) / (1 - conj a * z) := by
  rw [diskMoebius, Complex.normSq_eq_conj_mul_self]
  field_simp
  ring

theorem one_sub_conj_mul_mobInv {a w : ℂ} (h : 1 + conj a * w ≠ 0) :
    1 - conj a * mobInv a w = (1 - normSq a) / (1 + conj a * w) := by
  rw [mobInv, Complex.normSq_eq_conj_mul_self]
  field_simp
  ring

theorem mob_sub_mob {v a z : ℂ} (ha : 1 - conj v * a ≠ 0) (hz : 1 - conj v * z ≠ 0) :
    diskMoebius v z - diskMoebius v a = (z - a) * (1 - normSq v) / ((1 - conj v * z) * (1 - conj v * a)) := by
  rw [diskMoebius, diskMoebius, Complex.normSq_eq_conj_mul_self, div_sub_div _ _ hz ha]
  congr 1
  ring

theorem conj_one_sub_conj_mul (v a : ℂ) : conj (1 - conj v * a) = 1 - v * conj a := by
  simp [map_sub, map_mul]

theorem one_sub_conj_mob_mul_mob {v a z : ℂ} (ha : 1 - conj v * a ≠ 0)
    (hz : 1 - conj v * z ≠ 0) :
    1 - conj (diskMoebius v a) * diskMoebius v z =
      (1 - normSq v) * (1 - conj a * z) / ((1 - v * conj a) * (1 - conj v * z)) := by
  have ha' : 1 - v * conj a ≠ 0 := by
    rw [← conj_one_sub_conj_mul]
    exact (map_ne_zero (starRingEnd ℂ)).2 ha
  rw [diskMoebius, diskMoebius, map_div₀, conj_one_sub_conj_mul, eq_div_iff (mul_ne_zero ha' hz),
    Complex.normSq_eq_conj_mul_self, sub_mul, one_mul, div_mul_div_comm,
    div_mul_cancel₀ _ (mul_ne_zero ha' hz)]
  simp only [map_sub]
  ring

theorem norm_one_sub_mul_conj {v a : ℂ} :
    ‖1 - v * conj a‖ = ‖1 - conj v * a‖ := by
  rw [← Complex.norm_conj]
  simp [map_sub, map_mul]

theorem norm_mob_mob_mob {v a z : ℂ} (hv : normSq v ≠ 1) (ha : 1 - conj v * a ≠ 0)
    (hz : 1 - conj v * z ≠ 0) (haz : 1 - conj a * z ≠ 0) :
    ‖diskMoebius (diskMoebius v a) (diskMoebius v z)‖ = ‖diskMoebius a z‖ := by
  exact Complex.norm_diskMoebius_cocycle hv ha hz haz

theorem mob_mul_mul {u : ℂ} (hu : ‖u‖ = 1) (a z : ℂ) : diskMoebius (u * a) (u * z) = u * diskMoebius a z := by
  exact Complex.diskMoebius_mul_mul hu a z

theorem mob_conj_conj (a z : ℂ) : diskMoebius (conj a) (conj z) = conj (diskMoebius a z) := by
  exact Complex.diskMoebius_conj_conj a z

theorem norm_mob_comm (a z : ℂ) : ‖diskMoebius a z‖ = ‖diskMoebius z a‖ := by
  exact Complex.norm_diskMoebius_comm a z

theorem mob_mul_normSq {a z : ℂ} (h : 1 - conj a * z ≠ 0) :
    diskMoebius a z * (normSq (1 - conj a * z) : ℂ) = (z - a) * conj (1 - conj a * z) := by
  rw [diskMoebius, Complex.normSq_eq_conj_mul_self, div_mul_eq_mul_div, mul_div_assoc,
    mul_div_cancel_right₀ _ h]

theorem im_mob_mul_normSq (a z : ℂ) :
    (diskMoebius a z).im * normSq (1 - conj a * z) = ((z - a) * conj (1 - conj a * z)).im := by
  by_cases h : 1 - conj a * z = 0
  · simp [h]
  · rw [← mob_mul_normSq h, Complex.mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]

theorem hasDerivAt_mob {a z : ℂ} (h : 1 - conj a * z ≠ 0) :
    HasDerivAt (diskMoebius a) ((1 - conj a * a) / (1 - conj a * z) ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
  have h2 : HasDerivAt (fun w : ℂ => 1 - conj a * w) (-(conj a)) z := by
    simpa using ((hasDerivAt_id z).const_mul (conj a)).const_sub 1
  have h3 := h1.div h2 h
  refine h3.congr_deriv ?_
  field_simp
  ring

theorem contDiffAt_mob {a z : ℂ} (h : 1 - conj a * z ≠ 0) : ContDiffAt ℝ ∞ (diskMoebius a) z := by
  have h1 : ContDiffAt ℂ ∞ (fun w : ℂ => w - a) z := contDiffAt_id.sub contDiffAt_const
  have h2 : ContDiffAt ℂ ∞ (fun w : ℂ => 1 - conj a * w) z :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  exact (h1.div h2 h).restrict_scalars ℝ

theorem det_fderiv_mob_pos {a z : ℂ} (ha : normSq a ≠ 1) (h : 1 - conj a * z ≠ 0) :
    0 < (fderiv ℝ (diskMoebius a) z).det := by
  rw [det_fderiv_of_hasDerivAt (hasDerivAt_mob h)]
  apply normSq_pos.2
  apply div_ne_zero _ (pow_ne_zero 2 h)
  rw [mul_comm, Complex.mul_conj]
  intro h0
  apply ha
  have := congrArg Complex.re h0
  simp at this
  linarith

theorem normSq_mob_eq (p W : ℂ) :
    normSq (diskMoebius p W) = normSq (W - p) / normSq (1 - conj p * W) := by
  exact DifferentialGeometry.Geometry.Hyperbolic.normSq_mob_eq p W

theorem normSq_sub_circle (p W : ℂ) (t : ℝ) :
    normSq (W * exp ((t : ℂ) * I) - p) =
      normSq W - 2 * (conj p * (W * exp ((t : ℂ) * I))).re + normSq p := by
  have hn : normSq (exp ((t : ℂ) * I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, _root_.Complex.norm_exp_ofReal_mul_I]
    norm_num
  have e : normSq (W * exp ((t : ℂ) * I) - p) =
      normSq (W * exp ((t : ℂ) * I)) - 2 * (conj p * (W * exp ((t : ℂ) * I))).re + normSq p := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im]
    ring
  rw [e, map_mul, hn, mul_one]

theorem normSq_one_sub_circle (p W : ℂ) (t : ℝ) :
    normSq (1 - conj p * (W * exp ((t : ℂ) * I))) =
      1 - 2 * (conj p * (W * exp ((t : ℂ) * I))).re + normSq p * normSq W := by
  have hn : normSq (exp ((t : ℂ) * I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, _root_.Complex.norm_exp_ofReal_mul_I]
    norm_num
  have e : normSq (1 - conj p * (W * exp ((t : ℂ) * I))) =
      1 - 2 * (conj p * (W * exp ((t : ℂ) * I))).re +
        normSq (conj p * (W * exp ((t : ℂ) * I))) := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]
    ring
  rw [e, map_mul, map_mul, hn, mul_one, Complex.normSq_conj]

theorem hasDerivAt_re_conj_mul_circle (p W : ℂ) :
    HasDerivAt (fun t : ℝ => (conj p * (W * exp ((t : ℂ) * I))).re)
      (-(conj p * W).im) 0 := by
  have h : HasDerivAt (fun t : ℝ => conj p * (W * exp ((t : ℂ) * I))) (conj p * W * I) 0 := by
    have he : HasDerivAt (fun t : ℝ => exp ((t : ℂ) * I)) I 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).cexp
      simpa using this
    have := (he.const_mul W).const_mul (conj p)
    simpa [mul_assoc] using this
  have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h)
  refine hre.congr_deriv ?_
  simp [mul_re, I_re, I_im]

end HypFold

namespace CompactShape

variable {σ : CompactShape}

theorem disc_eq_mob (h : σ.curv = .hyperbolic) (v z : ℂ) : σ.disc v z = diskMoebius v z := by
  rw [disc, eps_of_hyp _ h, diskMoebius]
  simp

theorem discInv_eq_mobInv (h : σ.curv = .hyperbolic) (v w : ℂ) :
    σ.discInv v w = HypFold.mobInv v w := by
  rw [discInv, eps_of_hyp _ h, HypFold.mobInv]
  simp

theorem plane_hyp (h : σ.curv = .hyperbolic) : σ.plane = Metric.ball 0 1 := by
  ext z
  simp only [plane, eps_of_hyp _ h, one_mul, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
  constructor
  · intro hz
    nlinarith [norm_nonneg z]
  · intro hz
    nlinarith [norm_nonneg z]

end CompactShape

end DifferentialGeometry.Topology.ThreeManifold.Seifert
