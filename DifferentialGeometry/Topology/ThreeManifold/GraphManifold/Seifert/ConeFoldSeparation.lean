module

public import DifferentialGeometry.Analysis.Real.HeightIdentities
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldFermi

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeShape



variable (σ : ConeShape)

def etaTwo (z : ℂ) : ℝ := if σ.θ₂ = 0 then Geometry.Hyperbolic.cuspZeroHeight z else Geometry.Hyperbolic.coneHeight σ.vertexTwo z

def blendFn (z : ℂ) : ℝ :=
  2 * z.re / σ.width - 1 +
    42 * (σ.etaTwo z - Geometry.Hyperbolic.coneHeight σ.vertexOne z) / (σ.etaTwo z + Geometry.Hyperbolic.coneHeight σ.vertexOne z)

theorem vertexTwo_im_pos (hθ : 0 < σ.θ₂) : 0 < σ.vertexTwo.im := by
  rw [vertexTwo_im]
  have := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [σ.θ₂_le, Real.pi_pos])
  positivity

theorem tOne_mul_tTwo_lt_one : σ.tOne * σ.tTwo < 1 := by
  have h1 := σ.one_add_cos_θ₁_pos
  have h2 := σ.one_add_cos_θ₂_pos
  have hs := σ.cos_add_cos_pos
  rw [tOne, tTwo, div_mul_div_comm, div_lt_one (by positivity)]
  nlinarith

theorem etaTwo_pos {z : ℂ} (hz : 0 < z.im) : 0 < σ.etaTwo z := by
  unfold etaTwo
  split_ifs with h
  · have : 0 < normSq z := normSq_pos.2 (fun h0 => by rw [h0] at hz; simp at hz)
    unfold Geometry.Hyperbolic.cuspZeroHeight
    positivity
  · exact Geometry.Hyperbolic.coneHeight_pos (σ.vertexTwo_im_pos (lt_of_le_of_ne σ.θ₂_nonneg (Ne.symm h))) hz

theorem constK_le_coneHeight_mul (hθ : 0 < σ.θ₂) {z : ℂ} (hz : 0 < z.im) :
    σ.constK ≤ Geometry.Hyperbolic.coneHeight σ.vertexOne z * Geometry.Hyperbolic.coneHeight σ.vertexTwo z := by
  have hv₂ := σ.vertexTwo_im_pos hθ
  have hg₁ : σ.tOne * σ.constK ≤ Geometry.Hyperbolic.coneHeight σ.vertexOne z ^ 2 := by
    rw [← σ.vertexOne_im_sq]
    have := Geometry.Hyperbolic.le_coneHeight σ.vertexOne_im_pos hz
    nlinarith [σ.vertexOne_im_pos]
  have hg₂ : σ.tTwo * σ.constK ≤ Geometry.Hyperbolic.coneHeight σ.vertexTwo z ^ 2 := by
    rw [← σ.vertexTwo_im_sq]
    have := Geometry.Hyperbolic.le_coneHeight hv₂ hz
    nlinarith
  have I1 := σ.sqrt_constK_mul_coneHeight_one hz
  have I2 := σ.sqrt_constK_mul_coneHeight_two hθ hz
  rw [σ.vertexOne_im_sq] at I1
  rw [σ.vertexTwo_im_sq] at I2
  exact DifferentialGeometry.Analysis.le_mul_of_height_identities σ.sqrt_constK_pos (Real.sq_sqrt σ.constK_pos.le)
    (Geometry.Hyperbolic.coneHeight_pos σ.vertexOne_im_pos hz) (Geometry.Hyperbolic.coneHeight_pos hv₂ hz) (σ.fermiChart_im_pos hz)
    (by simpa [sq] using Complex.im_sq_le_normSq _) σ.tOne_pos.le σ.tOne_mul_tTwo_lt_one hg₁ hg₂ I1 I2

theorem constK_le_coneHeight_mul_cuspZero (hθ : σ.θ₂ = 0) {z : ℂ} (hz : 0 < z.im) :
    σ.constK ≤ Geometry.Hyperbolic.coneHeight σ.vertexOne z * Geometry.Hyperbolic.cuspZeroHeight z := by
  have h0 : 0 < Geometry.Hyperbolic.cuspZeroHeight z := by
    have := σ.etaTwo_pos hz
    simpa [etaTwo, hθ] using this
  have hg₁ : σ.tOne * σ.constK ≤ Geometry.Hyperbolic.coneHeight σ.vertexOne z ^ 2 := by
    rw [← σ.vertexOne_im_sq]
    have := Geometry.Hyperbolic.le_coneHeight σ.vertexOne_im_pos hz
    nlinarith [σ.vertexOne_im_pos]
  have I1 := σ.sqrt_constK_mul_coneHeight_one hz
  rw [σ.vertexOne_im_sq] at I1
  have I2' := σ.sqrt_constK_mul_normSq_fermiChart hθ hz
  have I2 : Real.sqrt σ.constK * Geometry.Hyperbolic.cuspZeroHeight z * (normSq (σ.fermiChart z) + 0) =
      (σ.fermiChart z).im * (Geometry.Hyperbolic.cuspZeroHeight z ^ 2 + 0 * σ.constK) := by
    linear_combination Geometry.Hyperbolic.cuspZeroHeight z * I2'
  exact DifferentialGeometry.Analysis.le_mul_of_height_identities σ.sqrt_constK_pos (Real.sq_sqrt σ.constK_pos.le)
    (Geometry.Hyperbolic.coneHeight_pos σ.vertexOne_im_pos hz) h0 (σ.fermiChart_im_pos hz)
    (by simpa [sq] using Complex.im_sq_le_normSq _) σ.tOne_pos.le (by simp) hg₁ (by rw [zero_mul]; positivity) I1 I2

theorem constK_le_coneHeight_mul_etaTwo {z : ℂ} (hz : 0 < z.im) :
    σ.constK ≤ Geometry.Hyperbolic.coneHeight σ.vertexOne z * σ.etaTwo z := by
  unfold etaTwo
  split_ifs with h
  · exact σ.constK_le_coneHeight_mul_cuspZero h hz
  · exact σ.constK_le_coneHeight_mul (lt_of_le_of_ne σ.θ₂_nonneg (Ne.symm h)) hz

theorem ratio_le_of_etaTwo_le {z : ℂ} (hz : 0 < z.im)
    (h : σ.etaTwo z ≤ Real.sqrt σ.constK / (21 / 20)) :
    441 / 400 * σ.etaTwo z ≤ Geometry.Hyperbolic.coneHeight σ.vertexOne z := by
  have hK := σ.constK_le_coneHeight_mul_etaTwo hz
  have h2 := σ.etaTwo_pos hz
  have hs := σ.sqrt_constK_pos
  have hss : Real.sqrt σ.constK ^ 2 = σ.constK := Real.sq_sqrt σ.constK_pos.le
  have h' : 21 / 20 * σ.etaTwo z ≤ Real.sqrt σ.constK := by
    rw [le_div_iff₀ (by norm_num)] at h
    linarith
  have : (21 / 20 * σ.etaTwo z) ^ 2 ≤ σ.constK := by
    rw [← hss]
    exact pow_le_pow_left₀ (by positivity) h' 2
  nlinarith

theorem ratio_le_of_etaOne_le {z : ℂ} (hz : 0 < z.im)
    (h : Geometry.Hyperbolic.coneHeight σ.vertexOne z ≤ Real.sqrt σ.constK / (21 / 20)) :
    441 / 400 * Geometry.Hyperbolic.coneHeight σ.vertexOne z ≤ σ.etaTwo z := by
  have hK := σ.constK_le_coneHeight_mul_etaTwo hz
  have h1 := Geometry.Hyperbolic.coneHeight_pos σ.vertexOne_im_pos hz
  have hs := σ.sqrt_constK_pos
  have hss : Real.sqrt σ.constK ^ 2 = σ.constK := Real.sq_sqrt σ.constK_pos.le
  have h' : 21 / 20 * Geometry.Hyperbolic.coneHeight σ.vertexOne z ≤ Real.sqrt σ.constK := by
    rw [le_div_iff₀ (by norm_num)] at h
    linarith
  have : (21 / 20 * Geometry.Hyperbolic.coneHeight σ.vertexOne z) ^ 2 ≤ σ.constK := by
    rw [← hss]
    exact pow_le_pow_left₀ (by positivity) h' 2
  nlinarith

theorem blendFn_le_of_etaTwo_le {z : ℂ} (hz : 0 < z.im) (hx : z.re ≤ σ.width)
    (h : σ.etaTwo z ≤ Real.sqrt σ.constK / (21 / 20)) : σ.blendFn z ≤ -1 := by
  have hr := σ.ratio_le_of_etaTwo_le hz h
  have h1 := Geometry.Hyperbolic.coneHeight_pos σ.vertexOne_im_pos hz
  have h2 := σ.etaTwo_pos hz
  have hW := σ.width_pos
  have hxW : 2 * z.re / σ.width ≤ 2 := by
    rw [div_le_iff₀ hW]
    linarith
  have hg : 42 * (σ.etaTwo z - Geometry.Hyperbolic.coneHeight σ.vertexOne z) /
      (σ.etaTwo z + Geometry.Hyperbolic.coneHeight σ.vertexOne z) ≤ -2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  unfold blendFn
  linarith

theorem one_le_blendFn_of_etaOne_le {z : ℂ} (hz : 0 < z.im) (hx : 0 ≤ z.re)
    (h : Geometry.Hyperbolic.coneHeight σ.vertexOne z ≤ Real.sqrt σ.constK / (21 / 20)) : 1 ≤ σ.blendFn z := by
  have hr := σ.ratio_le_of_etaOne_le hz h
  have h1 := Geometry.Hyperbolic.coneHeight_pos σ.vertexOne_im_pos hz
  have h2 := σ.etaTwo_pos hz
  have hW := σ.width_pos
  have hxW : 0 ≤ 2 * z.re / σ.width := by positivity
  have hg : 2 ≤ 42 * (σ.etaTwo z - Geometry.Hyperbolic.coneHeight σ.vertexOne z) /
      (σ.etaTwo z + Geometry.Hyperbolic.coneHeight σ.vertexOne z) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  unfold blendFn
  linarith

theorem blendFn_le_of_wallZero {z : ℂ} (hz : 0 < z.im) (hx : z.re ≤ 0)
    (h : σ.etaTwo z ≤ Geometry.Hyperbolic.coneHeight σ.vertexOne z) : σ.blendFn z ≤ -1 := by
  have h1 := Geometry.Hyperbolic.coneHeight_pos σ.vertexOne_im_pos hz
  have h2 := σ.etaTwo_pos hz
  have hW := σ.width_pos
  have hxW : 2 * z.re / σ.width ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hW.le
  have hg : 42 * (σ.etaTwo z - Geometry.Hyperbolic.coneHeight σ.vertexOne z) /
      (σ.etaTwo z + Geometry.Hyperbolic.coneHeight σ.vertexOne z) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  unfold blendFn
  linarith

theorem one_le_blendFn_of_wallOne {z : ℂ} (hz : 0 < z.im) (hx : σ.width ≤ z.re)
    (h : Geometry.Hyperbolic.coneHeight σ.vertexOne z ≤ σ.etaTwo z) : 1 ≤ σ.blendFn z := by
  have h1 := Geometry.Hyperbolic.coneHeight_pos σ.vertexOne_im_pos hz
  have h2 := σ.etaTwo_pos hz
  have hW := σ.width_pos
  have hxW : 2 ≤ 2 * z.re / σ.width := by
    rw [le_div_iff₀ hW]
    linarith
  have hg : 0 ≤ 42 * (σ.etaTwo z - Geometry.Hyperbolic.coneHeight σ.vertexOne z) /
      (σ.etaTwo z + Geometry.Hyperbolic.coneHeight σ.vertexOne z) := by
    apply div_nonneg <;> linarith
  unfold blendFn
  linarith



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeShape
