import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.RicciFlow.LongTime

def riccatiSat_P6LD (C R₀ t : ℝ) (v : ℝ) : ℝ := R₀ / (1 - C * R₀ * (t - v))

def riccatiBlowup_P6LD (C R₀ t : ℝ) : ℝ := t - 1 / (C * R₀)

theorem riccatiSat_at_t_P6LD (C R₀ t : ℝ) : riccatiSat_P6LD C R₀ t t = R₀ := by
  simp [riccatiSat_P6LD]

theorem riccatiSat_den_pos_P6LD {C R₀ t v : ℝ} (hC : 0 < C) (hR₀ : 0 < R₀)
    (hv : riccatiBlowup_P6LD C R₀ t < v) : 0 < 1 - C * R₀ * (t - v) := by
  have hCR : 0 < C * R₀ := mul_pos hC hR₀
  unfold riccatiBlowup_P6LD at hv
  have h1 : t - v < 1 / (C * R₀) := by linarith
  have h2 : C * R₀ * (t - v) < C * R₀ * (1 / (C * R₀)) := mul_lt_mul_of_pos_left h1 hCR
  rw [mul_one_div_cancel hCR.ne'] at h2
  linarith

theorem riccatiSat_hasDerivAt_P6LD {C R₀ t v : ℝ} (hC : 0 < C) (hR₀ : 0 < R₀)
    (hv : riccatiBlowup_P6LD C R₀ t < v) :
    HasDerivAt (riccatiSat_P6LD C R₀ t) (-(C * riccatiSat_P6LD C R₀ t v ^ 2)) v := by
  have hden := riccatiSat_den_pos_P6LD hC hR₀ hv
  have hd : HasDerivAt (fun w : ℝ => 1 - C * R₀ * (t - w)) (C * R₀) v := by
    have h := (HasDerivAt.const_mul (C * R₀) (hasDerivAt_id v)).add_const (1 - C * R₀ * t)
    have hfun : (fun w : ℝ => 1 - C * R₀ * (t - w)) =
        (fun w : ℝ => C * R₀ * id w + (1 - C * R₀ * t)) := by
      funext w
      simp only [id]
      ring
    rw [hfun]
    simpa using h
  have hq := (hasDerivAt_const v R₀).div hd hden.ne'
  unfold riccatiSat_P6LD
  convert hq using 1
  field_simp
  ring

theorem riccatiSat_pos_P6LD {C R₀ t v : ℝ} (hC : 0 < C) (hR₀ : 0 < R₀)
    (hv : riccatiBlowup_P6LD C R₀ t < v) : 0 < riccatiSat_P6LD C R₀ t v :=
  div_pos hR₀ (riccatiSat_den_pos_P6LD hC hR₀ hv)

theorem riccatiSat_tendsto_atTop_P6LD {C R₀ t : ℝ} (hC : 0 < C) (hR₀ : 0 < R₀) :
    Tendsto (riccatiSat_P6LD C R₀ t) (𝓝[>] riccatiBlowup_P6LD C R₀ t) atTop := by
  have hCR : 0 < C * R₀ := mul_pos hC hR₀
  set d : ℝ → ℝ := fun w => 1 - C * R₀ * (t - w) with hd_def
  have hd0 : d (riccatiBlowup_P6LD C R₀ t) = 0 := by
    simp only [hd_def, riccatiBlowup_P6LD]
    field_simp
    ring
  have hcont : Continuous d := by
    simp only [hd_def]
    fun_prop
  have hlim : Tendsto d (𝓝[>] riccatiBlowup_P6LD C R₀ t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h := hcont.tendsto (riccatiBlowup_P6LD C R₀ t)
      rw [hd0] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact riccatiSat_den_pos_P6LD hC hR₀ hw
  have hinv := (tendsto_inv_nhdsGT_zero).comp hlim
  have hmul := hinv.const_mul_atTop hR₀
  refine hmul.congr ?_
  intro w
  simp [riccatiSat_P6LD, hd_def, div_eq_mul_inv]

theorem riccati_no_uniform_bound_P6LD {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 0 < R₀) (t B : ℝ) :
    ∃ v : ℝ, v < t ∧ (t - v) * R₀ < 1 / C ∧ B < riccatiSat_P6LD C R₀ t v ∧
      riccatiSat_P6LD C R₀ t t = R₀ ∧
      ∀ w ∈ Icc v t, 0 < riccatiSat_P6LD C R₀ t w ∧
        HasDerivAt (riccatiSat_P6LD C R₀ t) (-(C * riccatiSat_P6LD C R₀ t w ^ 2)) w := by
  have hCR : 0 < C * R₀ := mul_pos hC hR₀
  set v₀ := riccatiBlowup_P6LD C R₀ t with hv₀
  have hv₀t : v₀ < t := by
    simp only [hv₀, riccatiBlowup_P6LD]
    have : 0 < 1 / (C * R₀) := by positivity
    linarith
  have hev := (riccatiSat_tendsto_atTop_P6LD (t := t) hC hR₀).eventually_gt_atTop B
  have hev2 : ∀ᶠ w in 𝓝[>] v₀, w ∈ Ioo v₀ t := Ioo_mem_nhdsGT hv₀t
  obtain ⟨v, hvB, hvI⟩ := (hev.and hev2).exists
  refine ⟨v, hvI.2, ?_, hvB, riccatiSat_at_t_P6LD C R₀ t, ?_⟩
  · have h1 : t - v < 1 / (C * R₀) := by
      have := hvI.1
      simp only [hv₀, riccatiBlowup_P6LD] at this
      linarith
    have h2 : (t - v) * R₀ < 1 / (C * R₀) * R₀ := mul_lt_mul_of_pos_right h1 hR₀
    have h3 : 1 / (C * R₀) * R₀ = 1 / C := by field_simp
    linarith
  · intro w hw
    have hw0 : v₀ < w := hvI.1.trans_le hw.1
    exact ⟨riccatiSat_pos_P6LD hC hR₀ hw0, riccatiSat_hasDerivAt_P6LD hC hR₀ hw0⟩

end DifferentialGeometry.RicciFlow.LongTime
