module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypTriangle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldAngles
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSphCircle
public import DifferentialGeometry.Geometry.Hyperbolic.Circle
public import DifferentialGeometry.Geometry.Euclidean.TwoCircle
public import DifferentialGeometry.Analysis.Calculus.TwoCircleAngle
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic
public import DifferentialGeometry.Geometry.Hyperbolic.CanonicalCoordinates
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Estimates

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Set Filter
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace HypFold

def hcirc (v z : ℂ) (t : ℝ) : ℂ := mobInv v (Complex.diskMoebius v z * exp ((t : ℂ) * I))

def hrad (v z : ℂ) : ℂ := Complex.diskMoebius v z * (1 - conj v * z) ^ 2 / (1 - (normSq v : ℂ))

section Disc

variable {v z : ℂ} (hv : ‖v‖ < 1) (hz : ‖z‖ < 1)
include hv hz

theorem hcirc_zero : hcirc v z 0 = z := by
  rw [hcirc, ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    mobInv_mob (Geometry.Hyperbolic.normSq_lt_one_of_norm_lt hv).ne (one_sub_conj_mul_ne_zero hv hz)]

theorem norm_hcirc_lt_one (t : ℝ) : ‖hcirc v z t‖ < 1 :=
  norm_mobInv_lt_one hv (Complex.norm_diskMoebius_mul_exp_lt hv hz t)

theorem mob_hcirc (t : ℝ) : Complex.diskMoebius v (hcirc v z t) = Complex.diskMoebius v z * exp ((t : ℂ) * I) :=
  mob_mobInv (Geometry.Hyperbolic.normSq_lt_one_of_norm_lt hv).ne
    (one_add_conj_mul_ne_zero hv (Complex.norm_diskMoebius_mul_exp_lt hv hz t))

theorem norm_mob_hcirc (t : ℝ) : ‖Complex.diskMoebius v (hcirc v z t)‖ = ‖Complex.diskMoebius v z‖ := by
  rw [mob_hcirc hv hz, Complex.norm_mul_exp_I]

theorem norm_mob_hcirc_other {a : ℂ} (ha : ‖a‖ < 1) (t : ℝ) :
    ‖Complex.diskMoebius a (hcirc v z t)‖ = ‖Complex.diskMoebius (Complex.diskMoebius v a) (Complex.diskMoebius v z * exp ((t : ℂ) * I))‖ := by
  have hc := norm_hcirc_lt_one hv hz t
  rw [← mob_hcirc hv hz t, Complex.norm_diskMoebius_cocycle (Geometry.Hyperbolic.normSq_lt_one_of_norm_lt hv).ne
    (one_sub_conj_mul_ne_zero hv ha) (one_sub_conj_mul_ne_zero hv hc)
    (one_sub_conj_mul_ne_zero ha hc)]

theorem hasDerivAt_hcirc : HasDerivAt (hcirc v z) (I * hrad v z) 0 := by
  have hv1 := Geometry.Hyperbolic.normSq_lt_one_of_norm_lt hv
  have hD : 1 - conj v * z ≠ 0 := one_sub_conj_mul_ne_zero hv hz
  have hm := Complex.norm_diskMoebius_lt_one hv hz
  have hE : HasDerivAt (fun t : ℝ => Complex.diskMoebius v z * exp ((t : ℂ) * I)) (Complex.diskMoebius v z * I) 0 := by
    have he : HasDerivAt (fun t : ℝ => exp ((t : ℂ) * I)) I 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).cexp
      simpa using this
    exact he.const_mul _
  have hden : 1 + conj v * (Complex.diskMoebius v z * exp (((0 : ℝ) : ℂ) * I)) ≠ 0 := by
    simpa using one_add_conj_mul_ne_zero hv hm
  have hN : HasDerivAt (fun t : ℝ => Complex.diskMoebius v z * exp ((t : ℂ) * I) + v) (Complex.diskMoebius v z * I) 0 :=
    hE.add_const v
  have hDd : HasDerivAt (fun t : ℝ => 1 + conj v * (Complex.diskMoebius v z * exp ((t : ℂ) * I)))
      (conj v * (Complex.diskMoebius v z * I)) 0 := (hE.const_mul _).const_add 1
  have h := hN.div hDd hden
  refine h.congr_deriv ?_
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  have e1 := Complex.one_add_conj_mul_diskMoebius hD
  have hv0 : (1 : ℂ) - (normSq v : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  rw [e1, hrad]
  have hD' : 1 - z * conj v ≠ 0 := by rwa [mul_comm]
  have e2 : Complex.diskMoebius v z + v = z * (1 - (normSq v : ℂ)) / (1 - conj v * z) := by
    rw [Complex.diskMoebius, Complex.normSq_eq_conj_mul_self]
    field_simp
    ring
  rw [e2]
  field_simp

theorem hasDerivAt_mob_hrad :
    HasDerivAt (fun s : ℝ => Complex.diskMoebius v (z + (s : ℂ) * hrad v z)) (Complex.diskMoebius v z) 0 := by
  have hD : 1 - conj v * z ≠ 0 := one_sub_conj_mul_ne_zero hv hz
  have hl : HasDerivAt (fun s : ℝ => z + (s : ℂ) * hrad v z) (hrad v z) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (hrad v z)).const_add z
  have hM : HasDerivAt (Complex.diskMoebius v) ((1 - conj v * v) / (1 - conj v * z) ^ 2)
      (z + ((0 : ℝ) : ℂ) * hrad v z) := by
    have h := Complex.hasDerivAt_diskMoebius (a := v) (z := z) hD
    convert h using 1
    · rw [Complex.normSq_eq_conj_mul_self]
    · simp
  have h := (hM.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hl
  refine h.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  have hv0 : (1 : ℂ) - (normSq v : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith [Geometry.Hyperbolic.normSq_lt_one_of_norm_lt hv]
  rw [hrad, Complex.normSq_eq_conj_mul_self]
  rw [Complex.normSq_eq_conj_mul_self] at hv0
  field_simp

theorem hrad_ne_zero (hne : Complex.diskMoebius v z ≠ 0) : hrad v z ≠ 0 := by
  have hD : 1 - conj v * z ≠ 0 := one_sub_conj_mul_ne_zero hv hz
  have hv0 : (1 : ℂ) - (normSq v : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith [Geometry.Hyperbolic.normSq_lt_one_of_norm_lt hv]
  rw [hrad]
  exact div_ne_zero (mul_ne_zero hne (pow_ne_zero 2 hD)) hv0

theorem continuousAt_hcirc : ContinuousAt (hcirc v z) 0 :=
  (hasDerivAt_hcirc hv hz).continuousAt

theorem eventually_hcirc_mem {s : Set ℂ} (hs : IsOpen s) (hzs : z ∈ s) :
    ∀ᶠ t in 𝓝 (0 : ℝ), hcirc v z t ∈ s := by
  have hc := continuousAt_hcirc hv hz
  rw [ContinuousAt, hcirc_zero hv hz] at hc
  exact hc (hs.mem_nhds hzs)

theorem differentiableAt_comp_hcirc {f : ℂ → ℝ} (hf : ContDiffAt ℝ ∞ f z) :
    DifferentiableAt ℝ (fun t => f (hcirc v z t)) 0 := by
  have hf' : DifferentiableAt ℝ f (hcirc v z 0) := by
    rw [hcirc_zero hv hz]
    exact hf.differentiableAt (by simp)
  exact hf'.comp 0 (hasDerivAt_hcirc hv hz).differentiableAt

end Disc

theorem hasDerivAt_norm_mob_hcirc {v z a : ℂ} (hv : ‖v‖ < 1) (hz : ‖z‖ < 1) (ha : ‖a‖ < 1)
    (hne : Complex.diskMoebius a z ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖Complex.diskMoebius a (hcirc v z t)‖)
      ((conj (Complex.diskMoebius v a) * Complex.diskMoebius v z).im * (1 - normSq (Complex.diskMoebius v a)) * (1 - normSq (Complex.diskMoebius v z)) /
        (normSq (1 - conj (Complex.diskMoebius v a) * Complex.diskMoebius v z) ^ 2 * ‖Complex.diskMoebius a z‖)) 0 := by
  have hq := Complex.norm_diskMoebius_lt_one hv ha
  have hm := Complex.norm_diskMoebius_lt_one hv hz
  have h1 : 1 - conj (Complex.diskMoebius v a) * Complex.diskMoebius v z ≠ 0 := one_sub_conj_mul_ne_zero hq hm
  have hnn : ‖Complex.diskMoebius (Complex.diskMoebius v a) (Complex.diskMoebius v z)‖ = ‖Complex.diskMoebius a z‖ :=
    Complex.norm_diskMoebius_cocycle (Geometry.Hyperbolic.normSq_lt_one_of_norm_lt hv).ne (one_sub_conj_mul_ne_zero hv ha)
      (one_sub_conj_mul_ne_zero hv hz) (one_sub_conj_mul_ne_zero ha hz)
  have hne' : Complex.diskMoebius (Complex.diskMoebius v a) (Complex.diskMoebius v z) ≠ 0 := by
    rw [← norm_ne_zero_iff, hnn]
    exact norm_ne_zero_iff.2 hne
  have h := Complex.hasDerivAt_norm_diskMoebius_circle h1 hne'
  rw [hnn] at h
  refine h.congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun t => norm_mob_hcirc_other hv hz ha t

end HypFold

end DifferentialGeometry.Topology.ThreeManifold.Seifert
