module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldEuclidTriangle
public import DifferentialGeometry.Analysis.Complex.PolarJacobian
public import DifferentialGeometry.Geometry.Euclidean.CircleAngle

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldConeCorner
public import Mathlib.Analysis.Complex.Trigonometric
public import DifferentialGeometry.Analysis.InnerProductSpace.NormDerivative
public import DifferentialGeometry.Geometry.Euclidean.TwoCircle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

def circ (c z : ℂ) (t : ℝ) : ℂ := c + (z - c) * exp ((t : ℂ) * I)

theorem circ_zero (c z : ℂ) : circ c z 0 = z := by
  simp [circ]

theorem hasDerivAt_circ (c z : ℂ) : HasDerivAt (circ c z) ((z - c) * I) 0 := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).cexp.const_mul
    (z - c)).const_add c
  have h' : HasDerivAt (circ c z)
      ((z - c) * (exp (Complex.ofRealCLM 0 * I) * (Complex.ofRealCLM 1 * I))) 0 := h
  refine h'.congr_deriv ?_
  simp

theorem continuous_circ (c z : ℂ) : Continuous (circ c z) := by
  unfold circ
  fun_prop

theorem norm_circ_sub (c z : ℂ) (t : ℝ) : ‖circ c z t - c‖ = ‖z - c‖ := by
  rw [circ, add_sub_cancel_left, norm_mul, _root_.Complex.norm_exp_ofReal_mul_I, mul_one]

theorem hasDerivAt_norm_curve {γ : ℝ → ℂ} {V : ℂ} (hγ : HasDerivAt γ V 0) (q : ℂ)
    (h : γ 0 ≠ q) :
    HasDerivAt (fun t => ‖γ t - q‖)
      (((γ 0 - q).re * V.re + (γ 0 - q).im * V.im) / ‖γ 0 - q‖) 0 := by
  have hmain := HasDerivAt.norm_sub hγ h
  refine hmain.congr_deriv ?_
  simp only [Complex.inner, mul_re, conj_re, conj_im, sub_re, sub_im]
  ring

theorem eventually_circ_mem {c z : ℂ} {s : Set ℂ} (hs : IsOpen s) (hz : z ∈ s) :
    ∀ᶠ t in 𝓝 (0 : ℝ), circ c z t ∈ s := by
  have hc : ContinuousAt (circ c z) 0 := (continuous_circ c z).continuousAt
  rw [ContinuousAt, circ_zero] at hc
  exact hc (hs.mem_nhds hz)

theorem differentiableAt_comp_circ {f : ℂ → ℝ} {c z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    DifferentiableAt ℝ (fun t => f (circ c z t)) 0 := by
  have hf' : DifferentiableAt ℝ f (circ c z 0) := by
    rw [circ_zero]
    exact hf.differentiableAt (by simp)
  exact hf'.comp 0 (hasDerivAt_circ c z).differentiableAt

theorem hasDerivAt_halfArg_circ {a b : ℝ} (hab : a ≠ b) {A B W P : ℂ → ℝ} {c z : ℂ}
    {κ w' : ℝ} (hA0 : 0 < A z) (hA : ∀ t, A (circ c z t) = A z)
    (hB : HasDerivAt (fun t => B (circ c z t)) (W z * κ) 0)
    (hW : HasDerivAt (fun t => W (circ c z t)) w' 0) (hP : ContDiffAt ℝ ∞ P z)
    {s : Set ℂ} (hs : IsOpen s) (hz : z ∈ s) (hPs : ∀ u ∈ s, 0 < P u)
    (hH : ∀ u ∈ s, ((A u + B u) ^ 2 - (b - a) ^ 2) * ((b - a) ^ 2 - (A u - B u) ^ 2) =
      W u ^ 2 * P u)
    (hpos : 0 < A z + ((DifferentialGeometry.Geometry.Euclidean.twoCircle a b (A z) (B z) (W z) (P z)).re - a)) :
    HasDerivAt (fun t => halfArg (A (circ c z t))
        ((DifferentialGeometry.Geometry.Euclidean.twoCircle a b (A (circ c z t)) (B (circ c z t)) (W (circ c z t))
          (P (circ c z t))).re - a)
        (DifferentialGeometry.Geometry.Euclidean.twoCircle a b (A (circ c z t)) (B (circ c z t)) (W (circ c z t)) (P (circ c z t))).im)
      (if W z = 0 then w' * Real.sqrt (P z) / (2 * |b - a| * A z)
        else 2 * |b - a| * B z * κ / ((b - a) * Real.sqrt (P z))) 0 := by
  simp only [hA]
  have hev := eventually_circ_mem (c := c) hs hz
  have hB' : HasDerivAt (fun t => B (circ c z t)) ((fun t => W (circ c z t)) 0 * κ) 0 := by
    simpa only [circ_zero] using hB
  have h := hasDerivAt_halfArg_twoCircle' (a := a) (b := b) (A₀ := A z)
    (B := fun t => B (circ c z t)) (w := fun t => W (circ c z t)) (P := fun t => P (circ c z t))
    hab hA0 hB' hW (differentiableAt_comp_circ hP) (hev.mono fun t ht => hPs _ ht)
    (hev.mono fun t ht => by rw [← hA t]; exact hH _ ht) (by simpa only [circ_zero] using hpos)
  simpa only [circ_zero] using h

theorem hasDerivAt_negHalfArg_circ {a b : ℝ} (hab : a ≠ b) {A B W P : ℂ → ℝ} {c z : ℂ}
    {κ w' : ℝ} (hA0 : 0 < A z) (hA : ∀ t, A (circ c z t) = A z)
    (hB : HasDerivAt (fun t => B (circ c z t)) (W z * κ) 0)
    (hW : HasDerivAt (fun t => W (circ c z t)) w' 0) (hP : ContDiffAt ℝ ∞ P z)
    {s : Set ℂ} (hs : IsOpen s) (hz : z ∈ s) (hPs : ∀ u ∈ s, 0 < P u)
    (hH : ∀ u ∈ s, ((A u + B u) ^ 2 - (b - a) ^ 2) * ((b - a) ^ 2 - (A u - B u) ^ 2) =
      W u ^ 2 * P u)
    (hpos : 0 < A z - ((DifferentialGeometry.Geometry.Euclidean.twoCircle a b (A z) (B z) (W z) (P z)).re - a)) :
    HasDerivAt (fun t => negHalfArg (A (circ c z t))
        ((DifferentialGeometry.Geometry.Euclidean.twoCircle a b (A (circ c z t)) (B (circ c z t)) (W (circ c z t))
          (P (circ c z t))).re - a)
        (DifferentialGeometry.Geometry.Euclidean.twoCircle a b (A (circ c z t)) (B (circ c z t)) (W (circ c z t)) (P (circ c z t))).im)
      (if W z = 0 then -(w' * Real.sqrt (P z) / (2 * |b - a| * A z))
        else 2 * |b - a| * B z * κ / ((b - a) * Real.sqrt (P z))) 0 := by
  simp only [hA]
  have hev := eventually_circ_mem (c := c) hs hz
  have hB' : HasDerivAt (fun t => B (circ c z t)) ((fun t => W (circ c z t)) 0 * κ) 0 := by
    simpa only [circ_zero] using hB
  have h := hasDerivAt_negHalfArg_twoCircle' (a := a) (b := b) (A₀ := A z)
    (B := fun t => B (circ c z t)) (w := fun t => W (circ c z t)) (P := fun t => P (circ c z t))
    hab hA0 hB' hW (differentiableAt_comp_circ hP) (hev.mono fun t ht => hPs _ ht)
    (hev.mono fun t ht => by rw [← hA t]; exact hH _ ht) (by simpa only [circ_zero] using hpos)
  simpa only [circ_zero] using h

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Euclidean.EuclidShape

open DifferentialGeometry.Geometry.Euclidean
open DifferentialGeometry.Topology.ThreeManifold.Seifert

variable (σ : Geometry.Euclidean.EuclidShape)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_wallSide_zero_curve {γ : ℝ → ℂ} {V : ℂ} (hγ : HasDerivAt γ V 0) :
    HasDerivAt (fun t => σ.wallSide 0 (γ t)) V.im 0 := by
  have h : HasDerivAt (fun t => (γ t).im) V.im 0 := by
    refine (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv ?_
    simp
  exact h

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_wallSide_one_curve {γ : ℝ → ℂ} {V : ℂ} (hγ : HasDerivAt γ V 0) :
    HasDerivAt (fun t => σ.wallSide 1 (γ t))
      (Real.sin σ.θ₃ * V.re - Real.cos σ.θ₃ * V.im) 0 := by
  have hre : HasDerivAt (fun t => (γ t).re) V.re 0 := by
    refine (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv ?_
    simp
  have him : HasDerivAt (fun t => (γ t).im) V.im 0 := by
    refine (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv ?_
    simp
  have e : (fun t => σ.wallSide 1 (γ t)) =
      fun t => Real.sin σ.θ₃ * (γ t).re - Real.cos σ.θ₃ * (γ t).im := by
    funext t
    rw [Geometry.Euclidean.EuclidShape.wallSide_one_apply]
  rw [e]
  exact (hre.const_mul _).sub (him.const_mul _)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_wallSide_two_curve {γ : ℝ → ℂ} {V : ℂ} (hγ : HasDerivAt γ V 0) :
    HasDerivAt (fun t => σ.wallSide 2 (γ t))
      (-(Real.sin σ.θ₂ * V.re) - Real.cos σ.θ₂ * V.im) 0 := by
  have hre : HasDerivAt (fun t => (γ t).re) V.re 0 := by
    refine (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv ?_
    simp
  have him : HasDerivAt (fun t => (γ t).im) V.im 0 := by
    refine (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv ?_
    simp
  have e : (fun t => σ.wallSide 2 (γ t)) = fun t => Real.sin σ.θ₁ * Real.sin σ.θ₂ -
      Real.sin σ.θ₂ * (γ t).re - Real.cos σ.θ₂ * (γ t).im := by
    funext t
    rw [Geometry.Euclidean.EuclidShape.wallSide_two_apply]
  rw [e]
  refine ((hasDerivAt_const _ _).sub (hre.const_mul _)).sub (him.const_mul _) |>.congr_deriv ?_
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.vertexTwo_im' : σ.vertexTwo.im = 0 := by
  simp only [Geometry.Euclidean.EuclidShape.vertexTwo, ofReal_im]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.inner_circOne_zero (z : ℂ) :
    z.re * ((z - σ.vertexOne) * I).re + z.im * ((z - σ.vertexOne) * I).im =
      Real.sin σ.θ₂ * σ.wallSide 1 z := by
  rw [Geometry.Euclidean.EuclidShape.wallSide_one_apply]
  simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, σ.vertexOne_re, σ.vertexOne_im]
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.inner_circOne_two (z : ℂ) :
    (z - σ.vertexTwo).re * ((z - σ.vertexOne) * I).re +
      (z - σ.vertexTwo).im * ((z - σ.vertexOne) * I).im = -(Real.sin σ.θ₃ * σ.wallSide 2 z) := by
  have he := σ.sin_θ₁_eq
  rw [Geometry.Euclidean.EuclidShape.wallSide_two_apply]
  simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, σ.vertexOne_re, σ.vertexOne_im,
    show σ.vertexTwo.re = Real.sin σ.θ₁ from Complex.ofReal_re _, σ.vertexTwo_im']
  linear_combination z.im * he

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.inner_circTwo_zero (z : ℂ) :
    z.re * ((z - σ.vertexTwo) * I).re + z.im * ((z - σ.vertexTwo) * I).im =
      -(Real.sin σ.θ₁ * σ.wallSide 0 z) := by
  rw [Geometry.Euclidean.EuclidShape.wallSide_zero_apply]
  simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, show σ.vertexTwo.re = Real.sin σ.θ₁ from Complex.ofReal_re _, σ.vertexTwo_im']
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.inner_circTwo_one (z : ℂ) :
    (z - σ.vertexOne).re * ((z - σ.vertexTwo) * I).re +
      (z - σ.vertexOne).im * ((z - σ.vertexTwo) * I).im = Real.sin σ.θ₃ * σ.wallSide 2 z := by
  have he := σ.sin_θ₁_eq
  rw [Geometry.Euclidean.EuclidShape.wallSide_two_apply]
  simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, σ.vertexOne_re, σ.vertexOne_im,
    show σ.vertexTwo.re = Real.sin σ.θ₁ from Complex.ofReal_re _, σ.vertexTwo_im']
  linear_combination (-(z.im)) * he

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.inner_circThree_two (z : ℂ) :
    (z - σ.vertexTwo).re * (z * I).re + (z - σ.vertexTwo).im * (z * I).im =
      Real.sin σ.θ₁ * σ.wallSide 0 z := by
  rw [Geometry.Euclidean.EuclidShape.wallSide_zero_apply]
  simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, show σ.vertexTwo.re = Real.sin σ.θ₁ from Complex.ofReal_re _, σ.vertexTwo_im']
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.inner_circThree_one (z : ℂ) :
    (z - σ.vertexOne).re * (z * I).re + (z - σ.vertexOne).im * (z * I).im =
      -(Real.sin σ.θ₂ * σ.wallSide 1 z) := by
  rw [Geometry.Euclidean.EuclidShape.wallSide_one_apply]
  simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, σ.vertexOne_re, σ.vertexOne_im]
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_norm_circ_sub (c z q : ℂ) (h : z ≠ q) :
    HasDerivAt (fun t => ‖circ c z t - q‖)
      (((z - q).re * ((z - c) * I).re + (z - q).im * ((z - c) * I).im) / ‖z - q‖) 0 := by
  have h' := HasDerivAt.norm_sub (hasDerivAt_circ c z) (by rwa [circ_zero])
  refine h'.congr_deriv ?_
  simp only [circ_zero, Complex.inner, mul_re, conj_re, conj_im, sub_re, sub_im]
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_modOne_circ (c : ℂ) {z : ℂ} (h : z ≠ σ.vertexOne) :
    HasDerivAt (fun t => σ.modOne (circ c z t)) (Geometry.Euclidean.EuclidShape.profileSlope *
      (((z - σ.vertexOne).re * ((z - c) * I).re + (z - σ.vertexOne).im * ((z - c) * I).im) /
        ‖z - σ.vertexOne‖)) 0 := by
  have hn := Geometry.Euclidean.EuclidShape.hasDerivAt_norm_circ_sub c z σ.vertexOne h
  have h2 := ((hn.sub_const σ.radOne).const_mul Geometry.Euclidean.EuclidShape.profileSlope).const_add (3 / 2)
  exact h2

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_modTwo_circ (c : ℂ) {z : ℂ} (h : z ≠ σ.vertexTwo) :
    HasDerivAt (fun t => σ.modTwo (circ c z t)) (Geometry.Euclidean.EuclidShape.profileSlope *
      (((z - σ.vertexTwo).re * ((z - c) * I).re + (z - σ.vertexTwo).im * ((z - c) * I).im) /
        ‖z - σ.vertexTwo‖)) 0 := by
  have hn := Geometry.Euclidean.EuclidShape.hasDerivAt_norm_circ_sub c z σ.vertexTwo h
  have h2 := ((hn.sub_const σ.radTwo).const_mul Geometry.Euclidean.EuclidShape.profileSlope).const_add (3 / 2)
  exact h2

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_modThree_circ (c : ℂ) {z : ℂ} (h : z ≠ 0) :
    HasDerivAt (fun t => σ.modThree (circ c z t)) (-(Geometry.Euclidean.EuclidShape.profileSlope *
      ((z.re * ((z - c) * I).re + z.im * ((z - c) * I).im) / ‖z‖))) 0 := by
  have hn := Geometry.Euclidean.EuclidShape.hasDerivAt_norm_circ_sub c z 0 h
  simp only [sub_zero] at hn
  have h2 := ((hn.sub_const σ.radThree).const_mul Geometry.Euclidean.EuclidShape.profileSlope).const_sub 3
  exact h2

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.modOne_circ (z : ℂ) (t : ℝ) : σ.modOne (circ σ.vertexOne z t) = σ.modOne z := by
  change 3 / 2 + Geometry.Euclidean.EuclidShape.profileSlope * (‖circ σ.vertexOne z t - σ.vertexOne‖ - σ.radOne) =
    3 / 2 + Geometry.Euclidean.EuclidShape.profileSlope * (‖z - σ.vertexOne‖ - σ.radOne)
  rw [norm_circ_sub]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.modTwo_circ (z : ℂ) (t : ℝ) : σ.modTwo (circ σ.vertexTwo z t) = σ.modTwo z := by
  change 3 / 2 + Geometry.Euclidean.EuclidShape.profileSlope * (‖circ σ.vertexTwo z t - σ.vertexTwo‖ - σ.radTwo) =
    3 / 2 + Geometry.Euclidean.EuclidShape.profileSlope * (‖z - σ.vertexTwo‖ - σ.radTwo)
  rw [norm_circ_sub]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.modThree_circ (z : ℂ) (t : ℝ) : σ.modThree (circ 0 z t) = σ.modThree z := by
  change 3 - Geometry.Euclidean.EuclidShape.profileSlope * (‖circ 0 z t‖ - σ.radThree) = 3 - Geometry.Euclidean.EuclidShape.profileSlope * (‖z‖ - σ.radThree)
  have := norm_circ_sub 0 z t
  rw [sub_zero, sub_zero] at this
  rw [this]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.wall_deriv_one_one (z : ℂ) :
    Real.sin σ.θ₃ * ((z - σ.vertexOne) * I).re - Real.cos σ.θ₃ * ((z - σ.vertexOne) * I).im =
      (σ.rotOne z).re := by
  simp only [Geometry.Euclidean.EuclidShape.rotOne, neg_re, mul_re, mul_im, sub_re, sub_im, I_re, I_im,
    σ.vertexOne_re, σ.vertexOne_im]
  rw [show -((σ.θ₃ : ℂ) * I) = ((-σ.θ₃ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.wall_deriv_one_two (z : ℂ) :
    -(Real.sin σ.θ₂ * ((z - σ.vertexOne) * I).re) - Real.cos σ.θ₂ * ((z - σ.vertexOne) * I).im =
      (σ.rotTwo z).re - Real.sin σ.θ₃ := by
  have h := σ.rotTwo_eq_rotOne z
  have e : (σ.rotTwo z).re - Real.sin σ.θ₃ = -(exp ((σ.θ₂ : ℂ) * I) * (z - σ.vertexOne)).re := by
    have hm := σ.vertexTwo_sub_vertexOne
    rw [Geometry.Euclidean.EuclidShape.rotTwo, show z - σ.vertexTwo = (z - σ.vertexOne) - (σ.vertexTwo - σ.vertexOne) by ring,
      hm, mul_sub, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    simp only [neg_re, sub_re, ofReal_re]
    ring
  rw [e]
  simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.wall_deriv_two_two (z : ℂ) :
    -(Real.sin σ.θ₂ * ((z - σ.vertexTwo) * I).re) - Real.cos σ.θ₂ * ((z - σ.vertexTwo) * I).im =
      (σ.rotTwo z).re := by
  simp only [Geometry.Euclidean.EuclidShape.rotTwo, neg_re, mul_re, mul_im, sub_re, sub_im, I_re, I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.wall_deriv_three_one (z : ℂ) :
    Real.sin σ.θ₃ * (z * I).re - Real.cos σ.θ₃ * (z * I).im =
      -(exp (-((σ.θ₃ : ℂ) * I)) * z).re := by
  rw [show -((σ.θ₃ : ℂ) * I) = ((-σ.θ₃ : ℝ) : ℂ) * I by push_cast; ring]
  simp only [mul_re, mul_im, I_re, I_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.angleOneAtOne (z : ℂ) : ℝ :=
  halfArg (σ.modOne z) ((σ.bridgeOne z).re - 3 / 2) (σ.bridgeOne z).im

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.angleTwoAtOne (z : ℂ) : ℝ :=
  negHalfArg (σ.modOne z) ((σ.bridgeTwo z).re - 3 / 2) (σ.bridgeTwo z).im

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.angleTwoAtTwo (z : ℂ) : ℝ :=
  halfArg (σ.modTwo z) ((σ.bridgeTwo z).re + 3 / 2) (σ.bridgeTwo z).im

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.angleZeroAtTwo (z : ℂ) : ℝ :=
  negHalfArg (σ.modTwo z) ((σ.bridgeZero z).re + 3 / 2) (σ.bridgeZero z).im

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.angleOneAtThree (z : ℂ) : ℝ :=
  halfArg (σ.modThree z) (σ.bridgeOne z).re (σ.bridgeOne z).im

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.angleZeroAtThree (z : ℂ) : ℝ :=
  negHalfArg (σ.modThree z) (σ.bridgeZero z).re (σ.bridgeZero z).im

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_modOne {z : ℂ} (h : z ≠ σ.vertexOne) : ContDiffAt ℝ ∞ σ.modOne z :=
  contDiffAt_const.add (contDiffAt_const.mul (σ.contDiffAt_canon_zero h))

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_modTwo {z : ℂ} (h : z ≠ σ.vertexTwo) : ContDiffAt ℝ ∞ σ.modTwo z :=
  contDiffAt_const.add (contDiffAt_const.mul (σ.contDiffAt_canon_one h))

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_modThree {z : ℂ} (h : z ≠ 0) : ContDiffAt ℝ ∞ σ.modThree z :=
  contDiffAt_const.sub (contDiffAt_const.mul (σ.contDiffAt_canon_two h))

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_cofBridgeOne {z : ℂ} (hz : z ∈ σ.domOne) :
    ContDiffAt ℝ ∞ σ.cofBridgeOne z := by
  have hA := σ.contDiffAt_modThree (σ.ne_zero_of_mem_domOne hz)
  have hB := σ.contDiffAt_modOne (σ.ne_vertexOne_of_mem_domOne hz)
  exact ((((hA.add hB).pow 2).sub contDiffAt_const).mul ((contDiffAt_const.add hA).sub hB)).mul
    (contDiffAt_const.mul (σ.contDiffAt_cofOneThree hz))

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_cofBridgeZero {z : ℂ} (hz : z ∈ σ.domZero) :
    ContDiffAt ℝ ∞ σ.cofBridgeZero z := by
  have hA := σ.contDiffAt_modThree (σ.ne_zero_of_mem_domZero hz)
  have hB := σ.contDiffAt_modTwo (σ.ne_vertexTwo_of_mem_domZero hz)
  exact ((((hA.add hB).pow 2).sub contDiffAt_const).mul ((contDiffAt_const.add hA).sub hB)).mul
    (contDiffAt_const.mul (σ.contDiffAt_cofZeroThree hz))

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_cofBridgeTwo {z : ℂ} (hz : z ∈ σ.domTwo) :
    ContDiffAt ℝ ∞ σ.cofBridgeTwo z := by
  have hA := σ.contDiffAt_modOne (σ.ne_vertexOne_of_mem_domTwo hz)
  have hB := σ.contDiffAt_modTwo (σ.ne_vertexTwo_of_mem_domTwo hz)
  exact (((hA.add hB).add contDiffAt_const).mul (contDiffAt_const.sub ((hA.sub hB).pow 2))).mul
    (contDiffAt_const.mul (σ.contDiffAt_cofOneTwo hz))

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.exists_hasDerivAt_angleOneAtOne {z : ℂ} (hz : z ∈ σ.domOne)
    (hpos : 0 < σ.modOne z + ((σ.bridgeOne z).re - 3 / 2))
    (hψ : 0 < ‖σ.rotOne z‖ + (σ.rotOne z).re) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t => σ.angleOneAtOne (circ σ.vertexOne z t)) d 0 := by
  have h0 := σ.ne_zero_of_mem_domOne hz
  have hB0 := σ.modThree_pos hz.2.2
  have hA0 := σ.modOne_pos z
  have hP0 := σ.cofBridgeOne_pos hz
  have hB := σ.hasDerivAt_modThree_circ σ.vertexOne h0
  rw [σ.inner_circOne_zero z] at hB
  have hB' : HasDerivAt (fun t => σ.modThree (circ σ.vertexOne z t))
      (σ.wallSide 1 z * (-(Geometry.Euclidean.EuclidShape.profileSlope * Real.sin σ.θ₂ / ‖z‖))) 0 := by
    refine hB.congr_deriv ?_
    ring
  have hW := σ.hasDerivAt_wallSide_one_curve (hasDerivAt_circ σ.vertexOne z)
  rw [σ.wall_deriv_one_one z] at hW
  have h := hasDerivAt_halfArg_circ (a := 3 / 2) (b := 0) (by norm_num) (A := σ.modOne)
    (B := σ.modThree) (W := σ.wallSide 1) (P := σ.cofBridgeOne) hA0 (σ.modOne_circ z) hB'
    hW (σ.contDiffAt_cofBridgeOne hz) σ.isOpen_domOne hz (fun u hu => σ.cofBridgeOne_pos hu)
    (fun u hu => by have := σ.heron_bridgeOne hu; linear_combination this)
    (by rw [← twoCircle_swap]; exact hpos)
  have e : (fun t => σ.angleOneAtOne (circ σ.vertexOne z t)) = fun t =>
      halfArg (σ.modOne (circ σ.vertexOne z t))
        ((DifferentialGeometry.Geometry.Euclidean.twoCircle (3 / 2) 0 (σ.modOne (circ σ.vertexOne z t))
          (σ.modThree (circ σ.vertexOne z t)) (σ.wallSide 1 (circ σ.vertexOne z t))
          (σ.cofBridgeOne (circ σ.vertexOne z t))).re - 3 / 2)
        (DifferentialGeometry.Geometry.Euclidean.twoCircle (3 / 2) 0 (σ.modOne (circ σ.vertexOne z t))
          (σ.modThree (circ σ.vertexOne z t)) (σ.wallSide 1 (circ σ.vertexOne z t))
          (σ.cofBridgeOne (circ σ.vertexOne z t))).im := by
    funext t
    rw [Geometry.Euclidean.EuclidShape.angleOneAtOne, Geometry.Euclidean.EuclidShape.bridgeOne, twoCircle_swap]
  rw [e]
  refine ⟨_, ?_, h⟩
  split_ifs with hw
  · have hr : 0 < (σ.rotOne z).re :=
      DifferentialGeometry.Topology.ThreeManifold.Seifert.re_pos_of_im_eq_zero_sph hψ (by rw [← Geometry.Euclidean.EuclidShape.wallSide_one_eq_im_rotOne]; exact hw)
    have := Real.sqrt_pos.2 hP0
    positivity
  · apply DifferentialGeometry.Topology.ThreeManifold.Seifert.twoCircle_div_sqrt_pos_sph (by norm_num) hB0 hP0
    have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
    have : 0 < Geometry.Euclidean.EuclidShape.profileSlope * Real.sin σ.θ₂ / ‖z‖ := by
      have := σ.sin_θ₂_pos
      unfold Geometry.Euclidean.EuclidShape.profileSlope
      positivity
    rw [show (0 : ℝ) - 3 / 2 = -(3 / 2) by norm_num, div_neg]
    have h2 : -(Geometry.Euclidean.EuclidShape.profileSlope * Real.sin σ.θ₂ / ‖z‖) / (3 / 2) < 0 := by
      rw [neg_div]
      have := div_pos this (by norm_num : (0 : ℝ) < 3 / 2)
      linarith
    linarith

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.norm_sub_vertexOne_eq_rotTwo (z : ℂ) :
    ‖z - σ.vertexOne‖ = ‖(Real.sin σ.θ₃ : ℂ) - σ.rotTwo z‖ := by
  have hm := σ.vertexTwo_sub_vertexOne
  have e : (Real.sin σ.θ₃ : ℂ) - σ.rotTwo z = exp ((σ.θ₂ : ℂ) * I) * (z - σ.vertexOne) := by
    rw [Geometry.Euclidean.EuclidShape.rotTwo, show z - σ.vertexTwo = (z - σ.vertexOne) - (σ.vertexTwo - σ.vertexOne) by ring,
      hm, mul_sub, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    ring
  rw [e, norm_mul, norm_exp_ofReal_mul_I, one_mul]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.exists_hasDerivAt_angleTwoAtOne {z : ℂ} (hz : z ∈ σ.domTwo)
    (hpos : 0 < σ.modOne z - ((σ.bridgeTwo z).re - 3 / 2)) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t => σ.angleTwoAtOne (circ σ.vertexOne z t)) d 0 := by
  have h2 := σ.ne_vertexTwo_of_mem_domTwo hz
  have hB0 := σ.modTwo_pos z
  have hA0 := σ.modOne_pos z
  have hP0 := σ.cofBridgeTwo_pos hz
  have hB := σ.hasDerivAt_modTwo_circ σ.vertexOne h2
  rw [σ.inner_circOne_two z] at hB
  have hB' : HasDerivAt (fun t => σ.modTwo (circ σ.vertexOne z t))
      (σ.wallSide 2 z * (-(Geometry.Euclidean.EuclidShape.profileSlope * Real.sin σ.θ₃ / ‖z - σ.vertexTwo‖))) 0 := by
    refine hB.congr_deriv ?_
    ring
  have hW := σ.hasDerivAt_wallSide_two_curve (hasDerivAt_circ σ.vertexOne z)
  rw [σ.wall_deriv_one_two z] at hW
  have h := hasDerivAt_negHalfArg_circ (a := 3 / 2) (b := -(3 / 2)) (by norm_num)
    (A := σ.modOne) (B := σ.modTwo) (W := σ.wallSide 2) (P := σ.cofBridgeTwo) hA0
    (σ.modOne_circ z) hB' hW (σ.contDiffAt_cofBridgeTwo hz) σ.isOpen_domTwo hz
    (fun u hu => σ.cofBridgeTwo_pos hu) (fun u hu => σ.heron_bridgeTwo hu) hpos
  refine ⟨_, ?_, h⟩
  split_ifs with hw
  · have hr : 0 < ((Real.sin σ.θ₃ : ℂ) - σ.rotTwo z).re := by
      apply DifferentialGeometry.Topology.ThreeManifold.Seifert.re_pos_of_im_eq_zero_sph
      · rw [← σ.norm_sub_vertexOne_eq_rotTwo, sub_re, ofReal_re]
        exact hz.2.1
      · rw [sub_im, ofReal_im, zero_sub, neg_eq_zero]
        exact hw
    rw [sub_re, ofReal_re] at hr
    have := Real.sqrt_pos.2 hP0
    have hn : 0 < ((σ.rotTwo z).re - Real.sin σ.θ₃) * -1 := by linarith
    have e : -(((σ.rotTwo z).re - Real.sin σ.θ₃) * Real.sqrt (σ.cofBridgeTwo z) /
        (2 * |-(3 / 2) - 3 / 2| * σ.modOne z)) = (((σ.rotTwo z).re - Real.sin σ.θ₃) * -1) *
        Real.sqrt (σ.cofBridgeTwo z) / (2 * |-(3 / 2) - 3 / 2| * σ.modOne z) := by ring
    rw [e]
    positivity
  · apply DifferentialGeometry.Topology.ThreeManifold.Seifert.twoCircle_div_sqrt_pos_sph (by norm_num) hB0 hP0
    have hn : 0 < ‖z - σ.vertexTwo‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
    have : 0 < Geometry.Euclidean.EuclidShape.profileSlope * Real.sin σ.θ₃ / ‖z - σ.vertexTwo‖ := by
      have := σ.sin_θ₃_pos
      unfold Geometry.Euclidean.EuclidShape.profileSlope
      positivity
    rw [show (-(3 / 2) - 3 / 2 : ℝ) = -3 by norm_num, div_neg, neg_div, neg_neg]
    positivity

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.exists_hasDerivAt_angleTwoAtTwo {z : ℂ} (hz : z ∈ σ.domTwo)
    (hpos : 0 < σ.modTwo z + ((σ.bridgeTwo z).re + 3 / 2))
    (hψ : 0 < ‖σ.rotTwo z‖ + (σ.rotTwo z).re) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t => σ.angleTwoAtTwo (circ σ.vertexTwo z t)) d 0 := by
  have h1 := σ.ne_vertexOne_of_mem_domTwo hz
  have hB0 := σ.modOne_pos z
  have hA0 := σ.modTwo_pos z
  have hP0 := σ.cofBridgeTwo_pos hz
  have hB := σ.hasDerivAt_modOne_circ σ.vertexTwo h1
  rw [σ.inner_circTwo_one z] at hB
  have hB' : HasDerivAt (fun t => σ.modOne (circ σ.vertexTwo z t))
      (σ.wallSide 2 z * (Geometry.Euclidean.EuclidShape.profileSlope * Real.sin σ.θ₃ / ‖z - σ.vertexOne‖)) 0 := by
    refine hB.congr_deriv ?_
    ring
  have hW := σ.hasDerivAt_wallSide_two_curve (hasDerivAt_circ σ.vertexTwo z)
  rw [σ.wall_deriv_two_two z] at hW
  have h := hasDerivAt_halfArg_circ (a := -(3 / 2)) (b := 3 / 2) (by norm_num)
    (A := σ.modTwo) (B := σ.modOne) (W := σ.wallSide 2) (P := σ.cofBridgeTwo) hA0
    (σ.modTwo_circ z) hB' hW (σ.contDiffAt_cofBridgeTwo hz) σ.isOpen_domTwo hz
    (fun u hu => σ.cofBridgeTwo_pos hu)
    (fun u hu => by have := σ.heron_bridgeTwo hu; linear_combination this)
    (by rw [← twoCircle_swap, sub_neg_eq_add]; exact hpos)
  have e : (fun t => σ.angleTwoAtTwo (circ σ.vertexTwo z t)) = fun t =>
      halfArg (σ.modTwo (circ σ.vertexTwo z t))
        ((DifferentialGeometry.Geometry.Euclidean.twoCircle (-(3 / 2)) (3 / 2) (σ.modTwo (circ σ.vertexTwo z t))
          (σ.modOne (circ σ.vertexTwo z t)) (σ.wallSide 2 (circ σ.vertexTwo z t))
          (σ.cofBridgeTwo (circ σ.vertexTwo z t))).re - -(3 / 2))
        (DifferentialGeometry.Geometry.Euclidean.twoCircle (-(3 / 2)) (3 / 2) (σ.modTwo (circ σ.vertexTwo z t))
          (σ.modOne (circ σ.vertexTwo z t)) (σ.wallSide 2 (circ σ.vertexTwo z t))
          (σ.cofBridgeTwo (circ σ.vertexTwo z t))).im := by
    funext t
    rw [Geometry.Euclidean.EuclidShape.angleTwoAtTwo, bridgeTwo, twoCircle_swap, sub_neg_eq_add]
  rw [e]
  refine ⟨_, ?_, h⟩
  split_ifs with hw
  · have hr : 0 < (σ.rotTwo z).re := DifferentialGeometry.Topology.ThreeManifold.Seifert.re_pos_of_im_eq_zero_sph hψ hw
    have := Real.sqrt_pos.2 hP0
    positivity
  · apply DifferentialGeometry.Topology.ThreeManifold.Seifert.twoCircle_div_sqrt_pos_sph (by norm_num) hB0 hP0
    have hn : 0 < ‖z - σ.vertexOne‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
    have : 0 < Geometry.Euclidean.EuclidShape.profileSlope * Real.sin σ.θ₃ / ‖z - σ.vertexOne‖ := by
      have := σ.sin_θ₃_pos
      unfold Geometry.Euclidean.EuclidShape.profileSlope
      positivity
    rw [show (3 / 2 - -(3 / 2) : ℝ) = 3 by norm_num]
    positivity

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.exists_hasDerivAt_angleZeroAtTwo {z : ℂ} (hz : z ∈ σ.domZero)
    (hpos : 0 < σ.modTwo z - ((σ.bridgeZero z).re + 3 / 2)) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t => σ.angleZeroAtTwo (circ σ.vertexTwo z t)) d 0 := by
  have h0 := σ.ne_zero_of_mem_domZero hz
  have hB0 := σ.modThree_pos hz.2.2
  have hA0 := σ.modTwo_pos z
  have hP0 := σ.cofBridgeZero_pos hz
  have hB := σ.hasDerivAt_modThree_circ σ.vertexTwo h0
  rw [σ.inner_circTwo_zero z] at hB
  have hB' : HasDerivAt (fun t => σ.modThree (circ σ.vertexTwo z t))
      (σ.wallSide 0 z * (Geometry.Euclidean.EuclidShape.profileSlope * Real.sin σ.θ₁ / ‖z‖)) 0 := by
    refine hB.congr_deriv ?_
    ring
  have hW := σ.hasDerivAt_wallSide_zero_curve (hasDerivAt_circ σ.vertexTwo z)
  have h := hasDerivAt_negHalfArg_circ (a := -(3 / 2)) (b := 0) (by norm_num)
    (A := σ.modTwo) (B := σ.modThree) (W := σ.wallSide 0) (P := σ.cofBridgeZero) hA0
    (σ.modTwo_circ z) hB' hW (σ.contDiffAt_cofBridgeZero hz) σ.isOpen_domZero hz
    (fun u hu => σ.cofBridgeZero_pos hu)
    (fun u hu => by have := σ.heron_bridgeZero hu; linear_combination this)
    (by rw [← twoCircle_swap, sub_neg_eq_add]; exact hpos)
  have e : (fun t => σ.angleZeroAtTwo (circ σ.vertexTwo z t)) = fun t =>
      negHalfArg (σ.modTwo (circ σ.vertexTwo z t))
        ((DifferentialGeometry.Geometry.Euclidean.twoCircle (-(3 / 2)) 0 (σ.modTwo (circ σ.vertexTwo z t))
          (σ.modThree (circ σ.vertexTwo z t)) (σ.wallSide 0 (circ σ.vertexTwo z t))
          (σ.cofBridgeZero (circ σ.vertexTwo z t))).re - -(3 / 2))
        (DifferentialGeometry.Geometry.Euclidean.twoCircle (-(3 / 2)) 0 (σ.modTwo (circ σ.vertexTwo z t))
          (σ.modThree (circ σ.vertexTwo z t)) (σ.wallSide 0 (circ σ.vertexTwo z t))
          (σ.cofBridgeZero (circ σ.vertexTwo z t))).im := by
    funext t
    rw [Geometry.Euclidean.EuclidShape.angleZeroAtTwo, bridgeZero, twoCircle_swap, sub_neg_eq_add]
  rw [e]
  refine ⟨_, ?_, h⟩
  split_ifs with hw
  · have hr : 0 < (σ.vertexTwo - z).re := by
      apply DifferentialGeometry.Topology.ThreeManifold.Seifert.re_pos_of_im_eq_zero_sph
      · rw [← norm_neg, neg_sub, sub_re, show σ.vertexTwo.re = Real.sin σ.θ₁ from Complex.ofReal_re _]
        exact hz.2.1
      · rw [sub_im, σ.vertexTwo_im', zero_sub, neg_eq_zero]
        exact hw
    have hv : ((σ.vertexTwo - z) * I).im = -((z - σ.vertexTwo) * I).im := by
      rw [← neg_sub, neg_mul, neg_im]
    have := Real.sqrt_pos.2 hP0
    have hr' : ((z - σ.vertexTwo) * I).im < 0 := by
      simp only [mul_im, I_re, I_im, mul_zero, mul_one, add_zero, sub_re] at hr ⊢
      linarith
    have e : -(((z - σ.vertexTwo) * I).im * Real.sqrt (σ.cofBridgeZero z) /
        (2 * |0 - -(3 / 2)| * σ.modTwo z)) = (-((z - σ.vertexTwo) * I).im) *
        Real.sqrt (σ.cofBridgeZero z) / (2 * |0 - -(3 / 2)| * σ.modTwo z) := by ring
    rw [e]
    have : 0 < -((z - σ.vertexTwo) * I).im := by linarith
    positivity
  · apply DifferentialGeometry.Topology.ThreeManifold.Seifert.twoCircle_div_sqrt_pos_sph (by norm_num) hB0 hP0
    have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
    have : 0 < Geometry.Euclidean.EuclidShape.profileSlope * Real.sin σ.θ₁ / ‖z‖ := by
      have := σ.sin_θ₁_pos
      unfold Geometry.Euclidean.EuclidShape.profileSlope
      positivity
    rw [show (0 - -(3 / 2) : ℝ) = 3 / 2 by norm_num]
    positivity

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.exists_hasDerivAt_angleZeroAtThree {z : ℂ} (hz : z ∈ σ.domZero)
    (hpos : 0 < σ.modThree z - (σ.bridgeZero z).re) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun t => σ.angleZeroAtThree (circ 0 z t)) d 0 := by
  have h0 := σ.ne_zero_of_mem_domZero hz
  have h2 := σ.ne_vertexTwo_of_mem_domZero hz
  have hB0 := σ.modTwo_pos z
  have hA0 := σ.modThree_pos hz.2.2
  have hP0 := σ.cofBridgeZero_pos hz
  have hB := σ.hasDerivAt_modTwo_circ 0 h2
  rw [sub_zero, σ.inner_circThree_two z] at hB
  have hB' : HasDerivAt (fun t => σ.modTwo (circ 0 z t))
      (σ.wallSide 0 z * (Geometry.Euclidean.EuclidShape.profileSlope * Real.sin σ.θ₁ / ‖z - σ.vertexTwo‖)) 0 := by
    refine hB.congr_deriv ?_
    ring
  have hW := σ.hasDerivAt_wallSide_zero_curve (hasDerivAt_circ 0 z)
  rw [sub_zero] at hW
  have h := hasDerivAt_negHalfArg_circ (a := 0) (b := -(3 / 2)) (by norm_num)
    (A := σ.modThree) (B := σ.modTwo) (W := σ.wallSide 0) (P := σ.cofBridgeZero) hA0
    (σ.modThree_circ z) hB' hW (σ.contDiffAt_cofBridgeZero hz) σ.isOpen_domZero hz
    (fun u hu => σ.cofBridgeZero_pos hu) (fun u hu => σ.heron_bridgeZero hu)
    (by rw [sub_zero]; exact hpos)
  have e : (fun t => σ.angleZeroAtThree (circ 0 z t)) = fun t =>
      negHalfArg (σ.modThree (circ 0 z t))
        ((DifferentialGeometry.Geometry.Euclidean.twoCircle 0 (-(3 / 2)) (σ.modThree (circ 0 z t)) (σ.modTwo (circ 0 z t))
          (σ.wallSide 0 (circ 0 z t)) (σ.cofBridgeZero (circ 0 z t))).re - 0)
        (DifferentialGeometry.Geometry.Euclidean.twoCircle 0 (-(3 / 2)) (σ.modThree (circ 0 z t)) (σ.modTwo (circ 0 z t))
          (σ.wallSide 0 (circ 0 z t)) (σ.cofBridgeZero (circ 0 z t))).im := by
    funext t
    rw [Geometry.Euclidean.EuclidShape.angleZeroAtThree, bridgeZero, sub_zero]
  rw [e]
  refine ⟨_, ?_, h⟩
  split_ifs with hw
  · have hr : 0 < z.re := DifferentialGeometry.Topology.ThreeManifold.Seifert.re_pos_of_im_eq_zero_sph hz.1 hw
    have hr' : 0 < (z * I).im := by
      simp only [mul_im, I_re, I_im, mul_zero, mul_one, add_zero]
      exact hr
    have := Real.sqrt_pos.2 hP0
    have : 0 < (z * I).im * Real.sqrt (σ.cofBridgeZero z) /
        (2 * |-(3 / 2) - 0| * σ.modThree z) := by positivity
    linarith
  · apply DifferentialGeometry.Topology.ThreeManifold.Seifert.twoCircle_div_sqrt_neg_sph (by norm_num) hB0 hP0
    have hn : 0 < ‖z - σ.vertexTwo‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
    have : 0 < Geometry.Euclidean.EuclidShape.profileSlope * Real.sin σ.θ₁ / ‖z - σ.vertexTwo‖ := by
      have := σ.sin_θ₁_pos
      unfold Geometry.Euclidean.EuclidShape.profileSlope
      positivity
    rw [show (-(3 / 2) - 0 : ℝ) = -(3 / 2) by norm_num, div_neg]
    have := div_pos this (by norm_num : (0 : ℝ) < 3 / 2)
    linarith

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.exists_hasDerivAt_angleOneAtThree {z : ℂ} (hz : z ∈ σ.domOne)
    (hpos : 0 < σ.modThree z + (σ.bridgeOne z).re) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun t => σ.angleOneAtThree (circ 0 z t)) d 0 := by
  have h0 := σ.ne_zero_of_mem_domOne hz
  have h1 := σ.ne_vertexOne_of_mem_domOne hz
  have hB0 := σ.modOne_pos z
  have hA0 := σ.modThree_pos hz.2.2
  have hP0 := σ.cofBridgeOne_pos hz
  have hB := σ.hasDerivAt_modOne_circ 0 h1
  rw [sub_zero, σ.inner_circThree_one z] at hB
  have hB' : HasDerivAt (fun t => σ.modOne (circ 0 z t))
      (σ.wallSide 1 z * (-(Geometry.Euclidean.EuclidShape.profileSlope * Real.sin σ.θ₂ / ‖z - σ.vertexOne‖))) 0 := by
    refine hB.congr_deriv ?_
    ring
  have hW := σ.hasDerivAt_wallSide_one_curve (hasDerivAt_circ 0 z)
  rw [sub_zero, σ.wall_deriv_three_one z] at hW
  have h := hasDerivAt_halfArg_circ (a := 0) (b := 3 / 2) (by norm_num)
    (A := σ.modThree) (B := σ.modOne) (W := σ.wallSide 1) (P := σ.cofBridgeOne) hA0
    (σ.modThree_circ z) hB' hW (σ.contDiffAt_cofBridgeOne hz) σ.isOpen_domOne hz
    (fun u hu => σ.cofBridgeOne_pos hu) (fun u hu => σ.heron_bridgeOne hu)
    (by rw [sub_zero]; exact hpos)
  have e : (fun t => σ.angleOneAtThree (circ 0 z t)) = fun t =>
      halfArg (σ.modThree (circ 0 z t))
        ((DifferentialGeometry.Geometry.Euclidean.twoCircle 0 (3 / 2) (σ.modThree (circ 0 z t)) (σ.modOne (circ 0 z t))
          (σ.wallSide 1 (circ 0 z t)) (σ.cofBridgeOne (circ 0 z t))).re - 0)
        (DifferentialGeometry.Geometry.Euclidean.twoCircle 0 (3 / 2) (σ.modThree (circ 0 z t)) (σ.modOne (circ 0 z t))
          (σ.wallSide 1 (circ 0 z t)) (σ.cofBridgeOne (circ 0 z t))).im := by
    funext t
    rw [Geometry.Euclidean.EuclidShape.angleOneAtThree, Geometry.Euclidean.EuclidShape.bridgeOne, sub_zero]
  rw [e]
  refine ⟨_, ?_, h⟩
  split_ifs with hw
  · have hr : 0 < (exp (-((σ.θ₃ : ℂ) * I)) * z).re := by
      apply DifferentialGeometry.Topology.ThreeManifold.Seifert.re_pos_of_im_eq_zero_sph
      · rw [norm_mul, show -((σ.θ₃ : ℂ) * I) = ((-σ.θ₃ : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I, one_mul, ← show -((σ.θ₃ : ℂ) * I) = ((-σ.θ₃ : ℝ) : ℂ) * I by
            push_cast; ring]
        exact hz.1
      · have := σ.wallSide_one_eq_rotThree z
        rw [hw] at this
        linarith
    have := Real.sqrt_pos.2 hP0
    have : 0 < (exp (-((σ.θ₃ : ℂ) * I)) * z).re * Real.sqrt (σ.cofBridgeOne z) /
        (2 * |3 / 2 - 0| * σ.modThree z) := by positivity
    have e : -(exp (-((σ.θ₃ : ℂ) * I)) * z).re * Real.sqrt (σ.cofBridgeOne z) /
        (2 * |3 / 2 - 0| * σ.modThree z) = -((exp (-((σ.θ₃ : ℂ) * I)) * z).re *
        Real.sqrt (σ.cofBridgeOne z) / (2 * |3 / 2 - 0| * σ.modThree z)) := by ring
    rw [e]
    linarith
  · apply DifferentialGeometry.Topology.ThreeManifold.Seifert.twoCircle_div_sqrt_neg_sph (by norm_num) hB0 hP0
    have hn : 0 < ‖z - σ.vertexOne‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
    have : 0 < Geometry.Euclidean.EuclidShape.profileSlope * Real.sin σ.θ₂ / ‖z - σ.vertexOne‖ := by
      have := σ.sin_θ₂_pos
      unfold Geometry.Euclidean.EuclidShape.profileSlope
      positivity
    rw [show (3 / 2 - 0 : ℝ) = 3 / 2 by norm_num, neg_div]
    have := div_pos this (by norm_num : (0 : ℝ) < 3 / 2)
    linarith

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_re_comp {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun u => (f u).re) z := reCLM.contDiff.contDiffAt.comp z hf

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_im_comp {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun u => (f u).im) z := imCLM.contDiff.contDiffAt.comp z hf

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_angleOneAtOne {z : ℂ} (hz : z ∈ σ.domOne)
    (hpos : 0 < σ.modOne z + ((σ.bridgeOne z).re - 3 / 2)) :
    ContDiffAt ℝ ∞ σ.angleOneAtOne z :=
  ConeShape.contDiffAt_halfArg_comp (σ.contDiffAt_modOne (σ.ne_vertexOne_of_mem_domOne hz))
    ((Geometry.Euclidean.EuclidShape.contDiffAt_re_comp (σ.contDiffAt_bridgeOne hz)).sub contDiffAt_const)
    (Geometry.Euclidean.EuclidShape.contDiffAt_im_comp (σ.contDiffAt_bridgeOne hz)) hpos

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_angleTwoAtOne {z : ℂ} (hz : z ∈ σ.domTwo)
    (hpos : 0 < σ.modOne z - ((σ.bridgeTwo z).re - 3 / 2)) :
    ContDiffAt ℝ ∞ σ.angleTwoAtOne z :=
  ConeShape.contDiffAt_negHalfArg_comp (σ.contDiffAt_modOne (σ.ne_vertexOne_of_mem_domTwo hz))
    ((Geometry.Euclidean.EuclidShape.contDiffAt_re_comp (σ.contDiffAt_bridgeTwo hz)).sub contDiffAt_const)
    (Geometry.Euclidean.EuclidShape.contDiffAt_im_comp (σ.contDiffAt_bridgeTwo hz)) hpos

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_angleTwoAtTwo {z : ℂ} (hz : z ∈ σ.domTwo)
    (hpos : 0 < σ.modTwo z + ((σ.bridgeTwo z).re + 3 / 2)) :
    ContDiffAt ℝ ∞ σ.angleTwoAtTwo z :=
  ConeShape.contDiffAt_halfArg_comp (σ.contDiffAt_modTwo (σ.ne_vertexTwo_of_mem_domTwo hz))
    ((Geometry.Euclidean.EuclidShape.contDiffAt_re_comp (σ.contDiffAt_bridgeTwo hz)).add contDiffAt_const)
    (Geometry.Euclidean.EuclidShape.contDiffAt_im_comp (σ.contDiffAt_bridgeTwo hz)) hpos

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_angleZeroAtTwo {z : ℂ} (hz : z ∈ σ.domZero)
    (hpos : 0 < σ.modTwo z - ((σ.bridgeZero z).re + 3 / 2)) :
    ContDiffAt ℝ ∞ σ.angleZeroAtTwo z :=
  ConeShape.contDiffAt_negHalfArg_comp (σ.contDiffAt_modTwo (σ.ne_vertexTwo_of_mem_domZero hz))
    ((Geometry.Euclidean.EuclidShape.contDiffAt_re_comp (σ.contDiffAt_bridgeZero hz)).add contDiffAt_const)
    (Geometry.Euclidean.EuclidShape.contDiffAt_im_comp (σ.contDiffAt_bridgeZero hz)) hpos

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_angleOneAtThree {z : ℂ} (hz : z ∈ σ.domOne)
    (hpos : 0 < σ.modThree z + (σ.bridgeOne z).re) :
    ContDiffAt ℝ ∞ σ.angleOneAtThree z :=
  ConeShape.contDiffAt_halfArg_comp (σ.contDiffAt_modThree (σ.ne_zero_of_mem_domOne hz))
    (Geometry.Euclidean.EuclidShape.contDiffAt_re_comp (σ.contDiffAt_bridgeOne hz))
    (Geometry.Euclidean.EuclidShape.contDiffAt_im_comp (σ.contDiffAt_bridgeOne hz)) hpos

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_angleZeroAtThree {z : ℂ} (hz : z ∈ σ.domZero)
    (hpos : 0 < σ.modThree z - (σ.bridgeZero z).re) :
    ContDiffAt ℝ ∞ σ.angleZeroAtThree z :=
  ConeShape.contDiffAt_negHalfArg_comp (σ.contDiffAt_modThree (σ.ne_zero_of_mem_domZero hz))
    (Geometry.Euclidean.EuclidShape.contDiffAt_re_comp (σ.contDiffAt_bridgeZero hz))
    (Geometry.Euclidean.EuclidShape.contDiffAt_im_comp (σ.contDiffAt_bridgeZero hz)) hpos

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.polar_of_norm_sub (u c : ℂ) {S : ℝ} (hc : c.im = 0) (h : ‖u - c‖ = S) :
    (u.re - c.re) ^ 2 + u.im ^ 2 = S ^ 2 := by
  have := ConeShape.sq_add_sq_eq_of_norm h
  simpa [hc] using this

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.eq_of_polar {u : ℂ} {c S θ : ℝ}
    (h : (⟨u.re - c, u.im⟩ : ℂ) = (S : ℂ) * exp ((θ : ℂ) * I)) :
    u = c + (S : ℂ) * exp ((θ : ℂ) * I) := by
  rw [← h]
  apply Complex.ext <;> simp

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.eq_of_polar_add {u : ℂ} {c S θ : ℝ}
    (h : (⟨u.re + c, u.im⟩ : ℂ) = (S : ℂ) * exp ((θ : ℂ) * I)) :
    u = ((-c : ℝ) : ℂ) + (S : ℂ) * exp ((θ : ℂ) * I) := by
  rw [← h]
  apply Complex.ext <;> simp

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.eq_of_polar_zero {u : ℂ} {S θ : ℝ}
    (h : (⟨u.re, u.im⟩ : ℂ) = (S : ℂ) * exp ((θ : ℂ) * I)) :
    u = ((0 : ℝ) : ℂ) + (S : ℂ) * exp ((θ : ℂ) * I) := by
  rw [← h]
  apply Complex.ext <;> simp

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.bridgeOne_eq_polar_one {z : ℂ} (hz : z ∈ σ.domOne)
    (hpos : 0 < σ.modOne z + ((σ.bridgeOne z).re - 3 / 2)) :
    σ.bridgeOne z = ((3 / 2 : ℝ) : ℂ) + (σ.modOne z : ℂ) * exp ((σ.angleOneAtOne z : ℂ) * I) := by
  have hn : ‖σ.bridgeOne z - ((3 / 2 : ℝ) : ℂ)‖ = σ.modOne z := by
    push_cast
    exact (σ.norm_bridgeOne hz).2
  have hsq := Geometry.Euclidean.EuclidShape.polar_of_norm_sub (σ.bridgeOne z) ((3 / 2 : ℝ) : ℂ) (by simp) hn
  rw [ofReal_re] at hsq
  exact Geometry.Euclidean.EuclidShape.eq_of_polar (DifferentialGeometry.Geometry.Euclidean.halfArg_polar (σ.modOne_pos z) hpos hsq)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.bridgeTwo_eq_polar_one {z : ℂ} (hz : z ∈ σ.domTwo)
    (hpos : 0 < σ.modOne z - ((σ.bridgeTwo z).re - 3 / 2)) :
    σ.bridgeTwo z = ((3 / 2 : ℝ) : ℂ) + (σ.modOne z : ℂ) * exp ((σ.angleTwoAtOne z : ℂ) * I) := by
  have hn : ‖σ.bridgeTwo z - ((3 / 2 : ℝ) : ℂ)‖ = σ.modOne z := by
    push_cast
    exact (σ.norm_bridgeTwo hz).1
  have hsq := Geometry.Euclidean.EuclidShape.polar_of_norm_sub (σ.bridgeTwo z) ((3 / 2 : ℝ) : ℂ) (by simp) hn
  rw [ofReal_re] at hsq
  exact Geometry.Euclidean.EuclidShape.eq_of_polar (negHalfArg_polar (σ.modOne_pos z) hpos hsq)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.bridgeTwo_eq_polar_two {z : ℂ} (hz : z ∈ σ.domTwo)
    (hpos : 0 < σ.modTwo z + ((σ.bridgeTwo z).re + 3 / 2)) :
    σ.bridgeTwo z = ((-(3 / 2) : ℝ) : ℂ) + (σ.modTwo z : ℂ) *
      exp ((σ.angleTwoAtTwo z : ℂ) * I) := by
  have hn : ‖σ.bridgeTwo z - ((-(3 / 2) : ℝ) : ℂ)‖ = σ.modTwo z := by
    push_cast
    rw [sub_neg_eq_add]
    exact (σ.norm_bridgeTwo hz).2
  have hsq := Geometry.Euclidean.EuclidShape.polar_of_norm_sub (σ.bridgeTwo z) ((-(3 / 2) : ℝ) : ℂ) (by simp) hn
  rw [ofReal_re, sub_neg_eq_add] at hsq
  exact Geometry.Euclidean.EuclidShape.eq_of_polar_add (DifferentialGeometry.Geometry.Euclidean.halfArg_polar (σ.modTwo_pos z) hpos hsq)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.bridgeZero_eq_polar_two {z : ℂ} (hz : z ∈ σ.domZero)
    (hpos : 0 < σ.modTwo z - ((σ.bridgeZero z).re + 3 / 2)) :
    σ.bridgeZero z = ((-(3 / 2) : ℝ) : ℂ) + (σ.modTwo z : ℂ) *
      exp ((σ.angleZeroAtTwo z : ℂ) * I) := by
  have hn : ‖σ.bridgeZero z - ((-(3 / 2) : ℝ) : ℂ)‖ = σ.modTwo z := by
    push_cast
    rw [sub_neg_eq_add]
    exact (σ.norm_bridgeZero hz).2
  have hsq := Geometry.Euclidean.EuclidShape.polar_of_norm_sub (σ.bridgeZero z) ((-(3 / 2) : ℝ) : ℂ) (by simp) hn
  rw [ofReal_re, sub_neg_eq_add] at hsq
  exact Geometry.Euclidean.EuclidShape.eq_of_polar_add (negHalfArg_polar (σ.modTwo_pos z) hpos hsq)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.bridgeOne_eq_polar_three {z : ℂ} (hz : z ∈ σ.domOne)
    (hpos : 0 < σ.modThree z + (σ.bridgeOne z).re) :
    σ.bridgeOne z = ((0 : ℝ) : ℂ) + (σ.modThree z : ℂ) * exp ((σ.angleOneAtThree z : ℂ) * I) := by
  have hn : ‖σ.bridgeOne z - ((0 : ℝ) : ℂ)‖ = σ.modThree z := by
    push_cast
    rw [sub_zero]
    exact (σ.norm_bridgeOne hz).1
  have hsq := Geometry.Euclidean.EuclidShape.polar_of_norm_sub (σ.bridgeOne z) ((0 : ℝ) : ℂ) (by simp) hn
  rw [ofReal_re, sub_zero] at hsq
  exact Geometry.Euclidean.EuclidShape.eq_of_polar_zero (DifferentialGeometry.Geometry.Euclidean.halfArg_polar (σ.modThree_pos hz.2.2) hpos hsq)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.bridgeZero_eq_polar_three {z : ℂ} (hz : z ∈ σ.domZero)
    (hpos : 0 < σ.modThree z - (σ.bridgeZero z).re) :
    σ.bridgeZero z = ((0 : ℝ) : ℂ) + (σ.modThree z : ℂ) *
      exp ((σ.angleZeroAtThree z : ℂ) * I) := by
  have hn : ‖σ.bridgeZero z - ((0 : ℝ) : ℂ)‖ = σ.modThree z := by
    push_cast
    rw [sub_zero]
    exact (σ.norm_bridgeZero hz).1
  have hsq := Geometry.Euclidean.EuclidShape.polar_of_norm_sub (σ.bridgeZero z) ((0 : ℝ) : ℂ) (by simp) hn
  rw [ofReal_re, sub_zero] at hsq
  exact Geometry.Euclidean.EuclidShape.eq_of_polar_zero (negHalfArg_polar (σ.modThree_pos hz.2.2) hpos hsq)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.halfArg_mem_Ico {S R J : ℝ} (hSR : 0 < S + R) (hJ : 0 ≤ J) :
    0 ≤ halfArg S R J ∧ halfArg S R J < Real.pi := by
  unfold halfArg
  have h1 := Real.arctan_lt_pi_div_two (J / (S + R))
  have h2 : 0 ≤ Real.arctan (J / (S + R)) := Real.arctan_nonneg.2 (div_nonneg hJ hSR.le)
  constructor <;> linarith

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.negHalfArg_mem_Ioc {S R J : ℝ} (hSR : 0 < S - R) (hJ : 0 ≤ J) :
    0 < negHalfArg S R J ∧ negHalfArg S R J ≤ Real.pi := by
  unfold negHalfArg
  have h1 := Real.arctan_lt_pi_div_two (J / (S - R))
  have h2 : 0 ≤ Real.arctan (J / (S - R)) := Real.arctan_nonneg.2 (div_nonneg hJ hSR.le)
  constructor <;> linarith

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.halfArg_le_negHalfArg {S R J R' J' : ℝ} (hS : 0 < S) (hSR : 0 < S + R)
    (hSR' : 0 < S - R') (h : R ^ 2 + J ^ 2 = S ^ 2) (h' : R' ^ 2 + J' ^ 2 = S ^ 2)
    (hJ : 0 ≤ J) (hJ' : 0 ≤ J') (hRR : R' ≤ R) : halfArg S R J ≤ negHalfArg S R' J' := by
  obtain ⟨a0, a1⟩ := Geometry.Euclidean.EuclidShape.halfArg_mem_Ico hSR hJ
  obtain ⟨b0, b1⟩ := Geometry.Euclidean.EuclidShape.negHalfArg_mem_Ioc hSR' hJ'
  by_contra hc
  have hlt : negHalfArg S R' J' < halfArg S R J := not_le.1 hc
  have := Real.cos_lt_cos_of_nonneg_of_le_pi b0.le a1.le hlt
  rw [halfArg_cos hS hSR h, negHalfArg_cos hS hSR' h'] at this
  rw [div_lt_div_iff_of_pos_right hS] at this
  linarith

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.im_nonneg_of_bridge {u : ℂ} {w P : ℝ} (hw : 0 ≤ w) (hu : u.im = w * Real.sqrt P / 3) :
    0 ≤ u.im := by
  rw [hu]
  have := Real.sqrt_nonneg P
  positivity

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.angleOneAtOne_le_angleTwoAtOne {z : ℂ} (hz1 : z ∈ σ.domOne) (hz2 : z ∈ σ.domTwo)
    (hpos1 : 0 < σ.modOne z + ((σ.bridgeOne z).re - 3 / 2))
    (hpos2 : 0 < σ.modOne z - ((σ.bridgeTwo z).re - 3 / 2))
    (hw1 : 0 ≤ σ.wallSide 1 z) (hw2 : 0 ≤ σ.wallSide 2 z)
    (hre : (σ.bridgeTwo z).re ≤ (σ.bridgeOne z).re) :
    σ.angleOneAtOne z ≤ σ.angleTwoAtOne z := by
  have hn1 := Geometry.Euclidean.EuclidShape.polar_of_norm_sub (σ.bridgeOne z) (3 / 2) (by simp) (σ.norm_bridgeOne hz1).2
  have hn2 := Geometry.Euclidean.EuclidShape.polar_of_norm_sub (σ.bridgeTwo z) (3 / 2) (by simp) (σ.norm_bridgeTwo hz2).1
  simp only [div_ofNat_re, Complex.re_ofNat] at hn1 hn2
  have hI1 : 0 ≤ (σ.bridgeOne z).im := by
    rw [Geometry.Euclidean.EuclidShape.bridgeOne, DifferentialGeometry.Geometry.Euclidean.twoCircle_im]
    have := Real.sqrt_nonneg (σ.cofBridgeOne z)
    positivity
  have hI2 : 0 ≤ (σ.bridgeTwo z).im := by
    rw [bridgeTwo, DifferentialGeometry.Geometry.Euclidean.twoCircle_im]
    have := Real.sqrt_nonneg (σ.cofBridgeTwo z)
    positivity
  exact Geometry.Euclidean.EuclidShape.halfArg_le_negHalfArg (σ.modOne_pos z) hpos1 hpos2 hn1 hn2 hI1 hI2 (by linarith)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.angleTwoAtTwo_le_angleZeroAtTwo {z : ℂ} (hz2 : z ∈ σ.domTwo) (hz0 : z ∈ σ.domZero)
    (hpos2 : 0 < σ.modTwo z + ((σ.bridgeTwo z).re + 3 / 2))
    (hpos0 : 0 < σ.modTwo z - ((σ.bridgeZero z).re + 3 / 2))
    (hw2 : 0 ≤ σ.wallSide 2 z) (hw0 : 0 ≤ σ.wallSide 0 z)
    (hre : (σ.bridgeZero z).re ≤ (σ.bridgeTwo z).re) :
    σ.angleTwoAtTwo z ≤ σ.angleZeroAtTwo z := by
  have e2 : ‖σ.bridgeTwo z - -(3 / 2)‖ = σ.modTwo z := by
    rw [sub_neg_eq_add]; exact (σ.norm_bridgeTwo hz2).2
  have e0 : ‖σ.bridgeZero z - -(3 / 2)‖ = σ.modTwo z := by
    rw [sub_neg_eq_add]; exact (σ.norm_bridgeZero hz0).2
  have hn2 := Geometry.Euclidean.EuclidShape.polar_of_norm_sub (σ.bridgeTwo z) (-(3 / 2)) (by simp) e2
  have hn0 := Geometry.Euclidean.EuclidShape.polar_of_norm_sub (σ.bridgeZero z) (-(3 / 2)) (by simp) e0
  simp only [neg_re, div_ofNat_re, Complex.re_ofNat, sub_neg_eq_add] at hn2 hn0
  have hI2 : 0 ≤ (σ.bridgeTwo z).im := by
    rw [bridgeTwo, DifferentialGeometry.Geometry.Euclidean.twoCircle_im]
    have := Real.sqrt_nonneg (σ.cofBridgeTwo z)
    positivity
  have hI0 : 0 ≤ (σ.bridgeZero z).im := by
    rw [bridgeZero, DifferentialGeometry.Geometry.Euclidean.twoCircle_im]
    have := Real.sqrt_nonneg (σ.cofBridgeZero z)
    positivity
  exact Geometry.Euclidean.EuclidShape.halfArg_le_negHalfArg (σ.modTwo_pos z) hpos2 hpos0 hn2 hn0 hI2 hI0 (by linarith)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.angleOneAtThree_le_angleZeroAtThree {z : ℂ} (hz1 : z ∈ σ.domOne) (hz0 : z ∈ σ.domZero)
    (hpos1 : 0 < σ.modThree z + (σ.bridgeOne z).re)
    (hpos0 : 0 < σ.modThree z - (σ.bridgeZero z).re)
    (hw1 : 0 ≤ σ.wallSide 1 z) (hw0 : 0 ≤ σ.wallSide 0 z)
    (hre : (σ.bridgeZero z).re ≤ (σ.bridgeOne z).re) :
    σ.angleOneAtThree z ≤ σ.angleZeroAtThree z := by
  have e1 : ‖σ.bridgeOne z - 0‖ = σ.modThree z := by
    rw [sub_zero]; exact (σ.norm_bridgeOne hz1).1
  have e0 : ‖σ.bridgeZero z - 0‖ = σ.modThree z := by
    rw [sub_zero]; exact (σ.norm_bridgeZero hz0).1
  have hn1 := Geometry.Euclidean.EuclidShape.polar_of_norm_sub (σ.bridgeOne z) 0 (by simp) e1
  have hn0 := Geometry.Euclidean.EuclidShape.polar_of_norm_sub (σ.bridgeZero z) 0 (by simp) e0
  simp only [zero_re, sub_zero] at hn1 hn0
  have hI1 : 0 ≤ (σ.bridgeOne z).im := by
    rw [Geometry.Euclidean.EuclidShape.bridgeOne, DifferentialGeometry.Geometry.Euclidean.twoCircle_im]
    have := Real.sqrt_nonneg (σ.cofBridgeOne z)
    positivity
  have hI0 : 0 ≤ (σ.bridgeZero z).im := by
    rw [bridgeZero, DifferentialGeometry.Geometry.Euclidean.twoCircle_im]
    have := Real.sqrt_nonneg (σ.cofBridgeZero z)
    positivity
  exact Geometry.Euclidean.EuclidShape.halfArg_le_negHalfArg (σ.modThree_pos hz1.2.2) hpos1 hpos0 hn1 hn0 hI1 hI0 hre

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.psiOne (z : ℂ) : ℝ := discAngle (σ.rotOne z)

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.psiTwo (z : ℂ) : ℝ := discAngle (σ.rotTwo z)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_discAngle_comp {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z)
    (h : 0 < ‖f z‖ + (f z).re) : ContDiffAt ℝ ∞ (fun u => discAngle (f u)) z :=
  ConeShape.contDiffAt_halfArg_comp (hf.norm ℝ (ne_zero_of_pos_norm_add_re_sph h))
    (Geometry.Euclidean.EuclidShape.contDiffAt_re_comp hf) (Geometry.Euclidean.EuclidShape.contDiffAt_im_comp hf) h

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiff_rotOne : ContDiff ℝ ∞ σ.rotOne := by
  have h : σ.rotOne = fun z => -(exp (-((σ.θ₃ : ℂ) * I)) * (z - σ.vertexOne)) := rfl
  rw [h]
  exact ((Geometry.Euclidean.EuclidShape.contDiff_mul_aux _).comp (contDiff_id.sub contDiff_const)).neg

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_psiOne {z : ℂ} (h : 0 < ‖σ.rotOne z‖ + (σ.rotOne z).re) :
    ContDiffAt ℝ ∞ σ.psiOne z :=
  Geometry.Euclidean.EuclidShape.contDiffAt_discAngle_comp σ.contDiff_rotOne.contDiffAt h

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_psiTwo {z : ℂ} (h : 0 < ‖σ.rotTwo z‖ + (σ.rotTwo z).re) :
    ContDiffAt ℝ ∞ σ.psiTwo z :=
  Geometry.Euclidean.EuclidShape.contDiffAt_discAngle_comp σ.contDiff_rotTwo.contDiffAt h

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiffAt_psiThree {z : ℂ} (h : 0 < ‖z‖ + z.re) :
    ContDiffAt ℝ ∞ (fun u : ℂ => discAngle u) z :=
  Geometry.Euclidean.EuclidShape.contDiffAt_discAngle_comp contDiffAt_id h

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_discAngle_mul_exp {w : ℂ} (h : 0 < ‖w‖ + w.re) :
    HasDerivAt (fun t : ℝ => discAngle (w * exp ((t : ℂ) * I))) 1 0 := by
  have hm : discAngle w ∈ Set.Ioo (-Real.pi) Real.pi := halfArg_mem _ _ _
  have hc : ContinuousAt (fun t : ℝ => discAngle w + t) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, -Real.pi < discAngle w + t :=
    hc.eventually (lt_mem_nhds (by simpa using hm.1))
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, discAngle w + t < Real.pi :=
    hc.eventually (gt_mem_nhds (by simpa using hm.2))
  have hev : ∀ᶠ t : ℝ in 𝓝 0, discAngle w + t = discAngle (w * exp ((t : ℂ) * I)) := by
    filter_upwards [h1, h2] with t ht1 ht2
    exact (discAngle_mul_exp (ne_zero_of_pos_norm_add_re_sph h) h ht1 ht2).symm
  have hlin : HasDerivAt (fun t : ℝ => discAngle w + t) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add (discAngle w)
  exact hlin.congr_of_eventuallyEq (hev.mono fun t ht => ht.symm)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.rotOne_circ (z : ℂ) (t : ℝ) :
    σ.rotOne (circ σ.vertexOne z t) = σ.rotOne z * exp ((t : ℂ) * I) := by
  simp only [Geometry.Euclidean.EuclidShape.rotOne, circ, add_sub_cancel_left]
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.rotTwo_circ (z : ℂ) (t : ℝ) :
    σ.rotTwo (circ σ.vertexTwo z t) = σ.rotTwo z * exp ((t : ℂ) * I) := by
  simp only [Geometry.Euclidean.EuclidShape.rotTwo, circ, add_sub_cancel_left]
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.circ_zero_eq (z : ℂ) (t : ℝ) : circ 0 z t = z * exp ((t : ℂ) * I) := by
  simp [circ]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_psiOne_circ {z : ℂ} (h : 0 < ‖σ.rotOne z‖ + (σ.rotOne z).re) :
    HasDerivAt (fun t => σ.psiOne (circ σ.vertexOne z t)) 1 0 := by
  have e : (fun t => σ.psiOne (circ σ.vertexOne z t)) =
      fun t : ℝ => discAngle (σ.rotOne z * exp ((t : ℂ) * I)) := by
    funext t
    rw [Geometry.Euclidean.EuclidShape.psiOne, Geometry.Euclidean.EuclidShape.rotOne_circ]
  rw [e]
  exact _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_discAngle_mul_exp h

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_psiTwo_circ {z : ℂ} (h : 0 < ‖σ.rotTwo z‖ + (σ.rotTwo z).re) :
    HasDerivAt (fun t => σ.psiTwo (circ σ.vertexTwo z t)) 1 0 := by
  have e : (fun t => σ.psiTwo (circ σ.vertexTwo z t)) =
      fun t : ℝ => discAngle (σ.rotTwo z * exp ((t : ℂ) * I)) := by
    funext t
    rw [Geometry.Euclidean.EuclidShape.psiTwo, Geometry.Euclidean.EuclidShape.rotTwo_circ]
  rw [e]
  exact _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_discAngle_mul_exp h

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_psiThree_circ {z : ℂ} (h : 0 < ‖z‖ + z.re) :
    HasDerivAt (fun t => discAngle (circ 0 z t)) 1 0 := by
  have e : (fun t => discAngle (circ 0 z t)) =
      fun t : ℝ => discAngle (z * exp ((t : ℂ) * I)) := by
    funext t
    rw [Geometry.Euclidean.EuclidShape.circ_zero_eq]
  rw [e]
  exact _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_discAngle_mul_exp h

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.discAngle_conj (w : ℂ) : discAngle (conj w) = -discAngle w := by
  simp only [discAngle, Complex.norm_conj, conj_re, conj_im, halfArg_neg]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.discAngle_exp_mul_conj {w : ℂ} (h : 0 < ‖w‖ + w.re) {θ : ℝ}
    (h1 : -Real.pi < θ - discAngle w) (h2 : θ - discAngle w < Real.pi) :
    discAngle (exp ((θ : ℂ) * I) * conj w) = θ - discAngle w := by
  have hc : 0 < ‖conj w‖ + (conj w).re := by rwa [Complex.norm_conj, conj_re]
  rw [mul_comm, discAngle_mul_exp (ne_zero_of_pos_norm_add_re_sph hc) hc
    (by rw [_root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.discAngle_conj]; linarith) (by rw [_root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.discAngle_conj]; linarith), _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.discAngle_conj]
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.two_mul_ofReal_mul_I (θ : ℝ) : 2 * (θ : ℂ) * I = ((2 * θ : ℝ) : ℂ) * I := by
  push_cast
  ring

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.psiOne_refl_one (z : ℂ) : σ.psiOne (σ.refl 1 z) = -σ.psiOne z := by
  rw [Geometry.Euclidean.EuclidShape.psiOne, Geometry.Euclidean.EuclidShape.rotOne_refl_one, _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.discAngle_conj, Geometry.Euclidean.EuclidShape.psiOne]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.psiOne_refl_two {z : ℂ} (h : 0 < ‖σ.rotOne z‖ + (σ.rotOne z).re)
    (h1 : -Real.pi < 2 * σ.θ₁ - σ.psiOne z) (h2 : 2 * σ.θ₁ - σ.psiOne z < Real.pi) :
    σ.psiOne (σ.refl 2 z) = 2 * σ.θ₁ - σ.psiOne z := by
  rw [Geometry.Euclidean.EuclidShape.psiOne, Geometry.Euclidean.EuclidShape.rotOne_refl_two, Geometry.Euclidean.EuclidShape.two_mul_ofReal_mul_I]
  exact _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.discAngle_exp_mul_conj h h1 h2

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.psiTwo_refl_two (z : ℂ) : σ.psiTwo (σ.refl 2 z) = -σ.psiTwo z := by
  rw [Geometry.Euclidean.EuclidShape.psiTwo, Geometry.Euclidean.EuclidShape.rotTwo_refl_two, _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.discAngle_conj, Geometry.Euclidean.EuclidShape.psiTwo]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.psiTwo_refl_zero {z : ℂ} (h : 0 < ‖σ.rotTwo z‖ + (σ.rotTwo z).re)
    (h1 : -Real.pi < 2 * σ.θ₂ - σ.psiTwo z) (h2 : 2 * σ.θ₂ - σ.psiTwo z < Real.pi) :
    σ.psiTwo (σ.refl 0 z) = 2 * σ.θ₂ - σ.psiTwo z := by
  rw [Geometry.Euclidean.EuclidShape.psiTwo, Geometry.Euclidean.EuclidShape.rotTwo_refl_zero, Geometry.Euclidean.EuclidShape.two_mul_ofReal_mul_I]
  exact _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.discAngle_exp_mul_conj h h1 h2

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.psiThree_refl_zero (z : ℂ) : discAngle (σ.refl 0 z) = -discAngle z :=
  _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.discAngle_conj z

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.psiThree_refl_one {z : ℂ} (h : 0 < ‖z‖ + z.re)
    (h1 : -Real.pi < 2 * σ.θ₃ - discAngle z) (h2 : 2 * σ.θ₃ - discAngle z < Real.pi) :
    discAngle (σ.refl 1 z) = 2 * σ.θ₃ - discAngle z := by
  change discAngle (exp (2 * (σ.θ₃ : ℂ) * I) * conj z) = _
  rw [Geometry.Euclidean.EuclidShape.two_mul_ofReal_mul_I]
  exact _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.discAngle_exp_mul_conj h h1 h2

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.angleOneAtOne_refl_one (z : ℂ) :
    σ.angleOneAtOne (σ.refl 1 z) = -σ.angleOneAtOne z := by
  have hm : σ.modOne (σ.refl 1 z) = σ.modOne z := by
    rw [Geometry.Euclidean.EuclidShape.modOne, Geometry.Euclidean.EuclidShape.modOne, σ.canon_zero_refl 1 z σ.wallSide_one_vertexOne]
  rw [Geometry.Euclidean.EuclidShape.angleOneAtOne, Geometry.Euclidean.EuclidShape.angleOneAtOne, hm, Geometry.Euclidean.EuclidShape.bridgeOne_refl_one, conj_re, conj_im, halfArg_neg]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.angleOneAtThree_refl_one (z : ℂ) :
    σ.angleOneAtThree (σ.refl 1 z) = -σ.angleOneAtThree z := by
  have hm : σ.modThree (σ.refl 1 z) = σ.modThree z := by
    rw [Geometry.Euclidean.EuclidShape.modThree, Geometry.Euclidean.EuclidShape.modThree, σ.canon_two_refl 1 z σ.wallSide_one_zero]
  rw [Geometry.Euclidean.EuclidShape.angleOneAtThree, Geometry.Euclidean.EuclidShape.angleOneAtThree, hm, Geometry.Euclidean.EuclidShape.bridgeOne_refl_one, conj_re, conj_im, halfArg_neg]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.angleTwoAtOne_refl_two (z : ℂ) :
    σ.angleTwoAtOne (σ.refl 2 z) = 2 * Real.pi - σ.angleTwoAtOne z := by
  have hm : σ.modOne (σ.refl 2 z) = σ.modOne z := by
    rw [Geometry.Euclidean.EuclidShape.modOne, Geometry.Euclidean.EuclidShape.modOne, σ.canon_zero_refl 2 z σ.wallSide_two_vertexOne]
  rw [Geometry.Euclidean.EuclidShape.angleTwoAtOne, Geometry.Euclidean.EuclidShape.angleTwoAtOne, hm, Geometry.Euclidean.EuclidShape.bridgeTwo_refl_two, conj_re, conj_im, negHalfArg_neg]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.angleTwoAtTwo_refl_two (z : ℂ) :
    σ.angleTwoAtTwo (σ.refl 2 z) = -σ.angleTwoAtTwo z := by
  have hm : σ.modTwo (σ.refl 2 z) = σ.modTwo z := by
    rw [Geometry.Euclidean.EuclidShape.modTwo, Geometry.Euclidean.EuclidShape.modTwo, σ.canon_one_refl 2 z σ.wallSide_two_vertexTwo]
  rw [Geometry.Euclidean.EuclidShape.angleTwoAtTwo, Geometry.Euclidean.EuclidShape.angleTwoAtTwo, hm, Geometry.Euclidean.EuclidShape.bridgeTwo_refl_two, conj_re, conj_im, halfArg_neg]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.angleZeroAtTwo_refl_zero (z : ℂ) :
    σ.angleZeroAtTwo (σ.refl 0 z) = 2 * Real.pi - σ.angleZeroAtTwo z := by
  have hm : σ.modTwo (σ.refl 0 z) = σ.modTwo z := by
    rw [Geometry.Euclidean.EuclidShape.modTwo, Geometry.Euclidean.EuclidShape.modTwo, σ.canon_one_refl 0 z σ.wallSide_zero_vertexTwo]
  rw [Geometry.Euclidean.EuclidShape.angleZeroAtTwo, Geometry.Euclidean.EuclidShape.angleZeroAtTwo, hm, Geometry.Euclidean.EuclidShape.bridgeZero_refl_zero, conj_re, conj_im,
    negHalfArg_neg]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.angleZeroAtThree_refl_zero (z : ℂ) :
    σ.angleZeroAtThree (σ.refl 0 z) = 2 * Real.pi - σ.angleZeroAtThree z := by
  have hm : σ.modThree (σ.refl 0 z) = σ.modThree z := by
    rw [Geometry.Euclidean.EuclidShape.modThree, Geometry.Euclidean.EuclidShape.modThree, σ.canon_two_refl 0 z σ.wallSide_zero_zero]
  rw [Geometry.Euclidean.EuclidShape.angleZeroAtThree, Geometry.Euclidean.EuclidShape.angleZeroAtThree, hm, Geometry.Euclidean.EuclidShape.bridgeZero_refl_zero, conj_re, conj_im,
    negHalfArg_neg]

end DifferentialGeometry.Geometry.Euclidean.EuclidShape

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

end DifferentialGeometry.Topology.ThreeManifold.Seifert
