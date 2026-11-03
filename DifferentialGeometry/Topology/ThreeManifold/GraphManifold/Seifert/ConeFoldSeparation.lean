module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldFermi

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem le_mul_of_height_identities {s K e₁ e₂ Y N t₁ t₂ : ℝ} (hs : 0 < s) (hsK : s ^ 2 = K)
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hY : 0 < Y) (hN : Y ^ 2 ≤ N) (ht₁ : 0 ≤ t₁)
    (htt : t₁ * t₂ < 1) (hg₁ : t₁ * K ≤ e₁ ^ 2) (hg₂ : t₂ * K ≤ e₂ ^ 2)
    (I1 : s * e₁ * (1 + t₁ * N) = Y * (e₁ ^ 2 + t₁ * K))
    (I2 : s * e₂ * (N + t₂) = Y * (e₂ ^ 2 + t₂ * K)) : K ≤ e₁ * e₂ := by
  subst hsK
  have step1 : s * Y ≤ e₂ := by
    by_contra hc
    have hlt : e₂ < s * Y := not_le.1 hc
    have key : e₂ * (s ^ 2 * Y * (Y ^ 2 - N)) =
        Y * (s * Y - e₂) * (e₂ * s * Y - t₂ * s ^ 2) := by
      linear_combination (-(s * Y)) * I2
    have h1 : e₂ * (s ^ 2 * Y * (Y ^ 2 - N)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos he₂.le
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg s) hY.le)
          (sub_nonpos.mpr hN))
    have h2 : 0 < e₂ * s * Y - t₂ * s ^ 2 := by
      have hsq : t₂ * s ^ 2 < e₂ * (s * Y) :=
        lt_of_le_of_lt (by simpa only [pow_two] using hg₂)
          (mul_lt_mul_of_pos_left hlt he₂)
      exact sub_pos.mpr (by simpa only [mul_assoc] using hsq)
    have h3 : 0 < Y * (s * Y - e₂) * (e₂ * s * Y - t₂ * s ^ 2) :=
      mul_pos (mul_pos hY (sub_pos.mpr hlt)) h2
    exact (not_lt_of_ge (key ▸ h1)) h3
  have hG : Y * s ^ 4 - s ^ 3 * (1 + t₁ * N) * e₂ + t₁ * s ^ 2 * Y * e₂ ^ 2 =
      s ^ 3 * (1 - t₁ * t₂) * (Y * s - e₂) := by
    linear_combination (-(s ^ 2 * t₁)) * I2
  have hGle : Y * s ^ 4 - s ^ 3 * (1 + t₁ * N) * e₂ + t₁ * s ^ 2 * Y * e₂ ^ 2 ≤ 0 := by
    rw [hG]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (pow_nonneg hs.le 3) (sub_pos.mpr htt).le)
      (sub_nonpos.mpr (by simpa only [mul_comm] using step1))
  by_contra hc
  have hlt : e₁ * e₂ < s ^ 2 := not_le.1 hc
  have key2 : e₁ * (Y * s ^ 4 - s ^ 3 * (1 + t₁ * N) * e₂ + t₁ * s ^ 2 * Y * e₂ ^ 2) =
      Y * (s ^ 2 - e₁ * e₂) * (e₁ * s ^ 2 - t₁ * s ^ 2 * e₂) := by
    linear_combination (-(e₂ * s ^ 2)) * I1
  have h4 : 0 < e₁ * s ^ 2 - t₁ * s ^ 2 * e₂ := by
    have hs2 : 0 < s ^ 2 := pow_pos hs 2
    rcases ht₁.lt_or_eq with ht | ht
    · have h5 : t₁ * (e₁ * e₂) < t₁ * s ^ 2 := mul_lt_mul_of_pos_left hlt ht
      have hprod : e₁ * (t₁ * e₂) < e₁ * e₁ := by
        calc
          e₁ * (t₁ * e₂) = t₁ * (e₁ * e₂) := by ring
          _ < t₁ * s ^ 2 := h5
          _ ≤ e₁ * e₁ := by simpa only [pow_two] using hg₁
      have h6 : t₁ * e₂ < e₁ := (mul_lt_mul_iff_right₀ he₁).mp hprod
      calc
        0 < (e₁ - t₁ * e₂) * s ^ 2 := mul_pos (sub_pos.mpr h6) hs2
        _ = e₁ * s ^ 2 - t₁ * s ^ 2 * e₂ := by ring
    · rw [← ht]
      simpa only [zero_mul, sub_zero] using mul_pos he₁ hs2
  have h5 : 0 < Y * (s ^ 2 - e₁ * e₂) * (e₁ * s ^ 2 - t₁ * s ^ 2 * e₂) :=
    mul_pos (mul_pos hY (sub_pos.mpr hlt)) h4
  have h6 : e₁ * (Y * s ^ 4 - s ^ 3 * (1 + t₁ * N) * e₂ + t₁ * s ^ 2 * Y * e₂ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos he₁.le hGle
  exact (not_lt_of_ge (key2 ▸ h6)) h5

namespace ConeShape

variable (σ : ConeShape)

def etaTwo (z : ℂ) : ℝ := if σ.θ₂ = 0 then cuspZeroHeight z else coneHeight σ.vertexTwo z

def blendFn (z : ℂ) : ℝ :=
  2 * z.re / σ.width - 1 +
    42 * (σ.etaTwo z - coneHeight σ.vertexOne z) / (σ.etaTwo z + coneHeight σ.vertexOne z)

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

theorem im_sq_le_normSq (ζ : ℂ) : ζ.im ^ 2 ≤ normSq ζ := by
  rw [normSq_apply]
  nlinarith [sq_nonneg ζ.re]

theorem etaTwo_pos {z : ℂ} (hz : 0 < z.im) : 0 < σ.etaTwo z := by
  unfold etaTwo
  split_ifs with h
  · have : 0 < normSq z := normSq_pos.2 (fun h0 => by rw [h0] at hz; simp at hz)
    unfold cuspZeroHeight
    positivity
  · exact coneHeight_pos (σ.vertexTwo_im_pos (lt_of_le_of_ne σ.θ₂_nonneg (Ne.symm h))) hz

theorem constK_le_coneHeight_mul (hθ : 0 < σ.θ₂) {z : ℂ} (hz : 0 < z.im) :
    σ.constK ≤ coneHeight σ.vertexOne z * coneHeight σ.vertexTwo z := by
  have hv₂ := σ.vertexTwo_im_pos hθ
  have hg₁ : σ.tOne * σ.constK ≤ coneHeight σ.vertexOne z ^ 2 := by
    rw [← σ.vertexOne_im_sq]
    have := coneHeight_ge σ.vertexOne_im_pos hz
    nlinarith [σ.vertexOne_im_pos]
  have hg₂ : σ.tTwo * σ.constK ≤ coneHeight σ.vertexTwo z ^ 2 := by
    rw [← σ.vertexTwo_im_sq]
    have := coneHeight_ge hv₂ hz
    nlinarith
  have I1 := σ.sqrt_constK_mul_coneHeight_one hz
  have I2 := σ.sqrt_constK_mul_coneHeight_two hθ hz
  rw [σ.vertexOne_im_sq] at I1
  rw [σ.vertexTwo_im_sq] at I2
  exact le_mul_of_height_identities σ.sqrt_constK_pos (Real.sq_sqrt σ.constK_pos.le)
    (coneHeight_pos σ.vertexOne_im_pos hz) (coneHeight_pos hv₂ hz) (σ.fermiChart_im_pos hz)
    (im_sq_le_normSq _) σ.tOne_pos.le σ.tOne_mul_tTwo_lt_one hg₁ hg₂ I1 I2

theorem constK_le_coneHeight_mul_cuspZero (hθ : σ.θ₂ = 0) {z : ℂ} (hz : 0 < z.im) :
    σ.constK ≤ coneHeight σ.vertexOne z * cuspZeroHeight z := by
  have h0 : 0 < cuspZeroHeight z := by
    have := σ.etaTwo_pos hz
    simpa [etaTwo, hθ] using this
  have hg₁ : σ.tOne * σ.constK ≤ coneHeight σ.vertexOne z ^ 2 := by
    rw [← σ.vertexOne_im_sq]
    have := coneHeight_ge σ.vertexOne_im_pos hz
    nlinarith [σ.vertexOne_im_pos]
  have I1 := σ.sqrt_constK_mul_coneHeight_one hz
  rw [σ.vertexOne_im_sq] at I1
  have I2' := σ.sqrt_constK_mul_normSq_fermiChart hθ hz
  have I2 : Real.sqrt σ.constK * cuspZeroHeight z * (normSq (σ.fermiChart z) + 0) =
      (σ.fermiChart z).im * (cuspZeroHeight z ^ 2 + 0 * σ.constK) := by
    linear_combination cuspZeroHeight z * I2'
  exact le_mul_of_height_identities σ.sqrt_constK_pos (Real.sq_sqrt σ.constK_pos.le)
    (coneHeight_pos σ.vertexOne_im_pos hz) h0 (σ.fermiChart_im_pos hz)
    (im_sq_le_normSq _) σ.tOne_pos.le (by simp) hg₁ (by rw [zero_mul]; positivity) I1 I2

theorem constK_le_coneHeight_mul_etaTwo {z : ℂ} (hz : 0 < z.im) :
    σ.constK ≤ coneHeight σ.vertexOne z * σ.etaTwo z := by
  unfold etaTwo
  split_ifs with h
  · exact σ.constK_le_coneHeight_mul_cuspZero h hz
  · exact σ.constK_le_coneHeight_mul (lt_of_le_of_ne σ.θ₂_nonneg (Ne.symm h)) hz

theorem ratio_le_of_etaTwo_le {z : ℂ} (hz : 0 < z.im)
    (h : σ.etaTwo z ≤ Real.sqrt σ.constK / (21 / 20)) :
    441 / 400 * σ.etaTwo z ≤ coneHeight σ.vertexOne z := by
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
    (h : coneHeight σ.vertexOne z ≤ Real.sqrt σ.constK / (21 / 20)) :
    441 / 400 * coneHeight σ.vertexOne z ≤ σ.etaTwo z := by
  have hK := σ.constK_le_coneHeight_mul_etaTwo hz
  have h1 := coneHeight_pos σ.vertexOne_im_pos hz
  have hs := σ.sqrt_constK_pos
  have hss : Real.sqrt σ.constK ^ 2 = σ.constK := Real.sq_sqrt σ.constK_pos.le
  have h' : 21 / 20 * coneHeight σ.vertexOne z ≤ Real.sqrt σ.constK := by
    rw [le_div_iff₀ (by norm_num)] at h
    linarith
  have : (21 / 20 * coneHeight σ.vertexOne z) ^ 2 ≤ σ.constK := by
    rw [← hss]
    exact pow_le_pow_left₀ (by positivity) h' 2
  nlinarith

theorem blendFn_le_of_etaTwo_le {z : ℂ} (hz : 0 < z.im) (hx : z.re ≤ σ.width)
    (h : σ.etaTwo z ≤ Real.sqrt σ.constK / (21 / 20)) : σ.blendFn z ≤ -1 := by
  have hr := σ.ratio_le_of_etaTwo_le hz h
  have h1 := coneHeight_pos σ.vertexOne_im_pos hz
  have h2 := σ.etaTwo_pos hz
  have hW := σ.width_pos
  have hxW : 2 * z.re / σ.width ≤ 2 := by
    rw [div_le_iff₀ hW]
    linarith
  have hg : 42 * (σ.etaTwo z - coneHeight σ.vertexOne z) /
      (σ.etaTwo z + coneHeight σ.vertexOne z) ≤ -2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  unfold blendFn
  linarith

theorem one_le_blendFn_of_etaOne_le {z : ℂ} (hz : 0 < z.im) (hx : 0 ≤ z.re)
    (h : coneHeight σ.vertexOne z ≤ Real.sqrt σ.constK / (21 / 20)) : 1 ≤ σ.blendFn z := by
  have hr := σ.ratio_le_of_etaOne_le hz h
  have h1 := coneHeight_pos σ.vertexOne_im_pos hz
  have h2 := σ.etaTwo_pos hz
  have hW := σ.width_pos
  have hxW : 0 ≤ 2 * z.re / σ.width := by positivity
  have hg : 2 ≤ 42 * (σ.etaTwo z - coneHeight σ.vertexOne z) /
      (σ.etaTwo z + coneHeight σ.vertexOne z) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  unfold blendFn
  linarith

theorem blendFn_le_of_wallZero {z : ℂ} (hz : 0 < z.im) (hx : z.re ≤ 0)
    (h : σ.etaTwo z ≤ coneHeight σ.vertexOne z) : σ.blendFn z ≤ -1 := by
  have h1 := coneHeight_pos σ.vertexOne_im_pos hz
  have h2 := σ.etaTwo_pos hz
  have hW := σ.width_pos
  have hxW : 2 * z.re / σ.width ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hW.le
  have hg : 42 * (σ.etaTwo z - coneHeight σ.vertexOne z) /
      (σ.etaTwo z + coneHeight σ.vertexOne z) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  unfold blendFn
  linarith

theorem one_le_blendFn_of_wallOne {z : ℂ} (hz : 0 < z.im) (hx : σ.width ≤ z.re)
    (h : coneHeight σ.vertexOne z ≤ σ.etaTwo z) : 1 ≤ σ.blendFn z := by
  have h1 := coneHeight_pos σ.vertexOne_im_pos hz
  have h2 := σ.etaTwo_pos hz
  have hW := σ.width_pos
  have hxW : 2 ≤ 2 * z.re / σ.width := by
    rw [le_div_iff₀ hW]
    linarith
  have hg : 0 ≤ 42 * (σ.etaTwo z - coneHeight σ.vertexOne z) /
      (σ.etaTwo z + coneHeight σ.vertexOne z) := by
    apply div_nonneg <;> linarith
  unfold blendFn
  linarith

end ConeShape

end DifferentialGeometry.Topology.ThreeManifold.Seifert
