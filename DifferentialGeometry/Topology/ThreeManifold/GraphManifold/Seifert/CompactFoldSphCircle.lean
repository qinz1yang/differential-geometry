module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSphCanon
public import DifferentialGeometry.Analysis.Complex.StereographicRotation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Set Filter
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert


theorem norm_mul_exp_I_sph (ζ : ℂ) (t : ℝ) : ‖ζ * exp ((t : ℂ) * I)‖ = ‖ζ‖ := by
  rw [norm_mul, _root_.Complex.norm_exp_ofReal_mul_I, mul_one]



def sphCirc (a z : ℂ) (t : ℝ) : ℂ := sphMoebInv a (sphMoeb a z * exp ((t : ℂ) * I))

theorem sphCirc_zero {a z : ℂ} (h : 1 + conj a * z ≠ 0) : sphCirc a z 0 = z := by
  simp only [sphCirc, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  exact sphMoebInv_sphMoeb h

theorem hasDerivAt_rot_sph (ζ : ℂ) :
    HasDerivAt (fun t : ℝ => ζ * exp ((t : ℂ) * I)) (ζ * I) 0 := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).cexp.const_mul ζ
  refine h.congr_deriv ?_
  simp

theorem hasDerivAt_sphMoebInv {a w : ℂ} (h : 1 - conj a * w ≠ 0) :
    HasDerivAt (sphMoebInv a) ((1 + conj a * a) / (1 - conj a * w) ^ 2) w := by
  have h1 : HasDerivAt (fun u : ℂ => u + a) 1 w := (hasDerivAt_id w).add_const a
  have h2 : HasDerivAt (fun u : ℂ => 1 - conj a * u) (-conj a) w := by
    simpa using ((hasDerivAt_id w).const_mul (conj a)).const_sub 1
  refine (h1.div h2 h).congr_deriv ?_
  field_simp
  ring


theorem hasDerivAt_sphCirc {a z : ℂ} (h : 1 + conj a * z ≠ 0) :
    HasDerivAt (sphCirc a z)
      ((1 + conj a * a) / (1 - conj a * sphMoeb a z) ^ 2 * (sphMoeb a z * I)) 0 := by
  have hr := DifferentialGeometry.Topology.ThreeManifold.Seifert.hasDerivAt_rot_sph (sphMoeb a z)
  have hm : HasDerivAt (sphMoebInv a) ((1 + conj a * a) / (1 - conj a * sphMoeb a z) ^ 2)
      (sphMoeb a z * exp (((0 : ℝ) : ℂ) * I)) := by
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    exact hasDerivAt_sphMoebInv (Complex.one_sub_conj_mul_sphMoeb_ne h)
  exact hm.comp (0 : ℝ) hr

theorem continuousAt_sphCirc {a z : ℂ} (h : 1 + conj a * z ≠ 0) :
    ContinuousAt (sphCirc a z) 0 :=
  (hasDerivAt_sphCirc h).continuousAt

theorem eventually_sphCirc {a z : ℂ} (h : 1 + conj a * z ≠ 0) {s : Set ℂ} (hs : IsOpen s)
    (hz : z ∈ s) : ∀ᶠ t in 𝓝 (0 : ℝ), sphCirc a z t ∈ s := by
  have hc := continuousAt_sphCirc h
  rw [ContinuousAt, sphCirc_zero h] at hc
  exact hc (hs.mem_nhds hz)

theorem eventually_sphMoeb_sphCirc {a z : ℂ} (h : 1 + conj a * z ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), sphMoeb a (sphCirc a z t) = sphMoeb a z * exp ((t : ℂ) * I) := by
  have hc : ContinuousAt (fun t : ℝ => 1 - conj a * (sphMoeb a z * exp ((t : ℂ) * I))) 0 := by
    fun_prop
  have h0 : (fun t : ℝ => 1 - conj a * (sphMoeb a z * exp ((t : ℂ) * I))) 0 ≠ 0 := by
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    exact Complex.one_sub_conj_mul_sphMoeb_ne h
  filter_upwards [hc.eventually_ne h0] with t ht
  exact sphMoeb_sphMoebInv ht

theorem eventually_norm_sphMoeb_sphCirc {a z : ℂ} (h : 1 + conj a * z ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ‖sphMoeb a (sphCirc a z t)‖ = ‖sphMoeb a z‖ := by
  filter_upwards [eventually_sphMoeb_sphCirc h] with t ht
  rw [ht, DifferentialGeometry.Topology.ThreeManifold.Seifert.norm_mul_exp_I_sph]

theorem eventually_ne_sphCirc {a z b : ℂ} (h : 1 + conj a * z ≠ 0) (hb : 1 + conj b * z ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 1 + conj b * sphCirc a z t ≠ 0 := by
  have hc : ContinuousAt (fun t : ℝ => 1 + conj b * sphCirc a z t) 0 :=
    continuousAt_const.add (continuousAt_const.mul (continuousAt_sphCirc h))
  have h0 : (fun t : ℝ => 1 + conj b * sphCirc a z t) 0 ≠ 0 := by
    simp only [sphCirc_zero h]
    exact hb
  exact hc.eventually_ne h0

theorem one_add_conj_sphMoeb_ne {a b z : ℂ} (h1 : 1 + conj a * z ≠ 0)
    (h2 : 1 + conj a * b ≠ 0) (h3 : 1 + conj b * z ≠ 0) :
    1 + conj (sphMoeb a b) * sphMoeb a z ≠ 0 := by
  rw [one_add_conj_sphMoeb_mul h1 h2]
  exact div_ne_zero (mul_ne_zero (one_add_conj_mul_self_ne_sph a) h3)
    (mul_ne_zero (one_add_mul_conj_ne_sph h2) h1)

theorem hasDerivAt_norm_sphMoeb_sphCirc {a b z : ℂ} (h1 : 1 + conj a * z ≠ 0)
    (h2 : 1 + conj a * b ≠ 0) (h3 : 1 + conj b * z ≠ 0) (h0 : sphMoeb b z ≠ 0) :
    HasDerivAt (fun t => ‖sphMoeb b (sphCirc a z t)‖)
      ((conj (sphMoeb a b) * sphMoeb a z).im * (1 + ‖sphMoeb a z‖ ^ 2) *
        (1 + ‖sphMoeb a b‖ ^ 2) /
        (‖1 + conj (sphMoeb a b) * sphMoeb a z‖ ^ 4 * ‖sphMoeb b z‖)) 0 := by
  have hD := one_add_conj_sphMoeb_ne h1 h2 h3
  have hn := norm_sphMoeb_comp h1 h2 h3
  have h0' : sphMoeb (sphMoeb a b) (sphMoeb a z) ≠ 0 := by
    rw [← norm_ne_zero_iff, hn, norm_ne_zero_iff]
    exact h0
  have hd := Complex.hasDerivAt_norm_sphMoeb_rot hD h0'
  rw [hn] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_sphMoeb_sphCirc h1, eventually_ne_sphCirc h1 h1,
    eventually_ne_sphCirc h1 h3] with t e1 e2 e3
  rw [← e1, norm_sphMoeb_comp e2 h2 e3]

end DifferentialGeometry.Topology.ThreeManifold.Seifert
