module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryHypScrews
public import DifferentialGeometry.Analysis.Complex.Cayley
public import DifferentialGeometry.Analysis.Complex.UnitDisc
import all DifferentialGeometry.Geometry.Thurston.Models.ConeModel
import all DifferentialGeometry.Geometry.Thurston.Models.CoordinateHomogeneity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace ClosedTriangle

namespace Hyp

open DifferentialGeometry.Geometry

def gam (Z : ℂ) : ℝ := 2 * Real.arctan (Z.re / (Z.im + 1))

theorem uhp_re (x : ModelCoordinates) : (uhp x).re = hyperboloidInv 0 x 0 := by
  simp [uhp]

theorem uhp_im (x : ModelCoordinates) : (uhp x).im = Real.exp (hyperboloidInv 0 x 1) := by
  simp [uhp, Complex.exp_ofReal_re]

theorem hyperboloidInv_one_two (x : ModelCoordinates) :
    hyperboloidInv 1 x 2 = x 2 - gam (uhp x) := by
  have hd := hyperboloidHeight_sub_pos x
  have hre : (uhp x).re = x 0 / (hyperboloidHeight x - x 1) := by
    rw [uhp_re]; simp [hyperboloidInv]
  have him : (uhp x).im = 1 / (hyperboloidHeight x - x 1) := by
    rw [uhp_im]
    simp [hyperboloidInv, Real.exp_neg, Real.exp_log hd]
  rw [gam, hre, him]
  have : x 0 / (hyperboloidHeight x - x 1) / (1 / (hyperboloidHeight x - x 1) + 1) =
      x 0 / (1 + (hyperboloidHeight x - x 1)) := by
    field_simp
  rw [this]
  simp [hyperboloidInv]

theorem hyperboloidMap_one_two (g : ModelCoordinates) :
    hyperboloidMap 1 g 2 = g 2 + gam ((g 0 : ℂ) + I * (Real.exp (g 1) : ℂ)) := by
  simp [hyperboloidMap, gam, Complex.exp_ofReal_re]

theorem uhp_hyperboloidMap (l : ℝ) (g : ModelCoordinates) :
    uhp (hyperboloidMap l g) = (g 0 : ℂ) + I * (Real.exp (g 1) : ℂ) := by
  have h := hyperboloidInv_hyperboloidMap l g
  have h0 : hyperboloidInv 0 (hyperboloidMap l g) 0 = g 0 := by
    rw [(hyperboloidInv_base l _).1.symm, h]
  have h1 : hyperboloidInv 0 (hyperboloidMap l g) 1 = g 1 := by
    rw [(hyperboloidInv_base l _).2.symm, h]
  rw [uhp, h0, h1]

theorem hyperboloidInv_one_base (v : ModelCoordinates) :
    hyperboloidInv 1 v 0 = hypShiftB v ∧ Real.exp (hyperboloidInv 1 v 1) = hypShiftA v := by
  have h := hyperboloidInv_base 1 v
  exact ⟨h.1, by rw [h.2]; rfl⟩

theorem uhp_recentre_universalSL2 (hm : ConnectionModel.universalSL2.baseCurvature ≤ 0)
    (v x : ModelCoordinates) :
    uhp (recentre .universalSL2 hm v x) = hypShiftA v * uhp x + hypShiftB v := by
  rw [recentre_universalSL2_apply, uhp_hyperboloidMap, hyperboloidInv_zero]
  obtain ⟨hb0, hb1⟩ := hyperboloidInv_one_base v
  have hx := hyperboloidInv_base 1 x
  simp only [coordinateShift, coordinateShiftLinear, PiLp.add_apply, sub_zero]
  simp [hx.1, hx.2, uhp, Real.exp_add, ← hb0, ← hb1]
  ring

theorem recentre_universalSL2_two (hm : ConnectionModel.universalSL2.baseCurvature ≤ 0)
    (v x : ModelCoordinates) :
    recentre .universalSL2 hm v x 2 = x 2 + v 2 - gam (uhp v) - gam (uhp x) +
      gam (hypShiftA v * uhp x + hypShiftB v) := by
  have hu := uhp_recentre_universalSL2 hm v x
  rw [recentre_universalSL2_apply] at hu ⊢
  rw [hyperboloidMap_one_two, ← uhp_hyperboloidMap 1, hu, hyperboloidInv_zero]
  have hv := hyperboloidInv_one_two v
  have hx := hyperboloidInv_one_two x
  simp only [coordinateShift, coordinateShiftLinear, PiLp.add_apply, sub_zero]
  simp [hv, hx]
  ring

def gaugeU (v : ModelCoordinates) (Z : ℂ) : ℝ :=
  gam Z - gam ((Z - hypShiftB v) / hypShiftA v) - gam (uhp v) + v 2

theorem hypShiftA_pos (v : ModelCoordinates) : 0 < hypShiftA v := Real.exp_pos _

theorem recentre_symm_universalSL2_two (hm : ConnectionModel.universalSL2.baseCurvature ≤ 0)
    (v y : ModelCoordinates) :
    (recentre .universalSL2 hm v).symm y 2 = y 2 - gaugeU v (uhp y) := by
  set x := (recentre .universalSL2 hm v).symm y with hx
  have hy : recentre .universalSL2 hm v x = y := (recentre .universalSL2 hm v).apply_symm_apply y
  have h2 := recentre_universalSL2_two hm v x
  have hu := uhp_recentre_universalSL2 hm v x
  rw [hy] at h2 hu
  have hA := (hypShiftA_pos v).ne'
  have hZ : uhp x = (uhp y - hypShiftB v) / hypShiftA v := by
    rw [hu, add_sub_cancel_right, mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hA)]
  rw [gaugeU, ← hZ]
  rw [← hu] at h2
  linarith

theorem screwAt_universalSL2_two_gaugeU (hm : ConnectionModel.universalSL2.baseCurvature ≤ 0)
    (v : ModelCoordinates) (p : ℕ+) (q : ℤ) (ℓ : ℝ) (x : ModelCoordinates) :
    screwAt .universalSL2 hm v p q ℓ x 2 = x 2 - ℓ * q / p +
      gaugeU v (uhp (screwAt .universalSL2 hm v p q ℓ x)) - gaugeU v (uhp x) := by
  have h1 := recentre_symm_universalSL2_two hm v (screwAt .universalSL2 hm v p q ℓ x)
  have h2 := recentre_symm_universalSL2_two hm v x
  have hS : (recentre .universalSL2 hm v).symm (screwAt .universalSL2 hm v p q ℓ x) =
      screwDiffeomorph (-2 * Real.pi / p) (-ℓ * q / p)
        ((recentre .universalSL2 hm v).symm x) := by
    change (recentre .universalSL2 hm v).symm (recentre .universalSL2 hm v
      (screwDiffeomorph (-2 * Real.pi / p) (-ℓ * q / p) ((recentre .universalSL2 hm v).symm x))) =
        _
    exact (recentre .universalSL2 hm v).symm_apply_apply _
  have h3 : ∀ y : ModelCoordinates, screwDiffeomorph (-2 * Real.pi / p) (-ℓ * q / p) y 2 =
      y 2 + -ℓ * q / p := fun y => by
    rw [screwDiffeomorph_apply]
    simp [fibreShift]
  rw [hS, h3, h2] at h1
  have e : -ℓ * q / ((p : ℕ) : ℝ) = -(ℓ * q / ((p : ℕ) : ℝ)) := by ring
  linarith

def cayInv (w : ℂ) : ℂ := Complex.cayleyInv w

theorem cayInv_cay {Z : ℂ} (hZ : 0 < Z.im) : cayInv (cay Z) = Z :=
  Complex.cayleyInv_cayley (add_I_ne_zero hZ)

theorem cayInv_im {w : ℂ} (hw : w ≠ I) :
    (cayInv w).im = (1 - normSq w) / normSq (w - I) :=
  Complex.cayleyInv_im hw

theorem cayInv_im_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (cayInv w).im :=
  Complex.cayleyInv_im_pos hw

protected def gauge (v : ModelCoordinates) (w : ℂ) : ℝ := gaugeU v (cayInv w)

theorem gauge_hb (v x : ModelCoordinates) : Hyp.gauge v (hb x) = gaugeU v (uhp x) := by
  rw [Hyp.gauge, hb_eq_cay_uhp 0 x, cayInv_cay (uhp_im_pos x)]

theorem recentre_symm_universalSL2_two_gauge
    (hm : ConnectionModel.universalSL2.baseCurvature ≤ 0)
    (v y : ModelCoordinates) :
    (recentre .universalSL2 hm v).symm y 2 = y 2 - Hyp.gauge v (hb y) := by
  rw [gauge_hb]
  exact recentre_symm_universalSL2_two hm v y

theorem screwAt_universalSL2_two_gauge (hm : ConnectionModel.universalSL2.baseCurvature ≤ 0)
    (v : ModelCoordinates) (p : ℕ+) (q : ℤ) (ℓ : ℝ) (x : ModelCoordinates) :
    screwAt .universalSL2 hm v p q ℓ x 2 = x 2 - ℓ * q / p +
      Hyp.gauge v (hb (screwAt .universalSL2 hm v p q ℓ x)) - Hyp.gauge v (hb x) := by
  rw [gauge_hb, gauge_hb]
  exact screwAt_universalSL2_two_gaugeU hm v p q ℓ x

theorem gaugeU_uhp_self (v : ModelCoordinates) (hv : v 2 = 0) : gaugeU v (uhp v) = 0 := by
  have hA := (hypShiftA_pos v).ne'
  have h : (uhp v - hypShiftB v) / hypShiftA v = I := by
    rw [uhp_eq_shift, add_sub_cancel_left, mul_div_right_comm, div_self (ofReal_ne_zero.mpr hA),
      one_mul]
  rw [gaugeU, h, hv]
  simp [gam]

theorem gauge_hb_self (v : ModelCoordinates) (hv : v 2 = 0) : Hyp.gauge v (hb v) = 0 := by
  rw [gauge_hb, gaugeU_uhp_self v hv]

theorem contDiffAt_gam {Z : ℂ} (hZ : Z.im + 1 ≠ 0) : ContDiffAt ℝ ∞ gam Z := by
  have h : ContDiffAt ℝ ∞ (fun W : ℂ => W.re / (W.im + 1)) Z :=
    reCLM.contDiff.contDiffAt.div (imCLM.contDiff.contDiffAt.add contDiffAt_const) hZ
  exact contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp Z h)

theorem contDiffAt_cayInv {w : ℂ} (hw : w ≠ I) : ContDiffAt ℝ ∞ cayInv w :=
  Complex.contDiffAt_cayleyInv hw

theorem contDiffOn_gauge (v : ModelCoordinates) :
    ContDiffOn ℝ ∞ (Hyp.gauge v) {w | ‖w‖ < 1} := by
  intro w hw
  have hw' : ‖w‖ < 1 := hw
  have hZ := cayInv_im_pos hw'
  have hA := hypShiftA_pos v
  have hc := contDiffAt_cayInv (DifferentialGeometry.Analysis.Complex.ne_I_of_norm_lt_one hw')
  have g1 := (contDiffAt_gam (Z := cayInv w) (by linarith)).comp w hc
  have him : ((cayInv w - hypShiftB v) / hypShiftA v).im + 1 ≠ 0 := by
    have : ((cayInv w - hypShiftB v) / hypShiftA v).im = (cayInv w).im / hypShiftA v := by
      rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]
    rw [this]
    have := div_pos hZ hA
    linarith
  have hlin : ContDiffAt ℝ ∞ (fun u : ℂ => (cayInv u - hypShiftB v) / hypShiftA v) w :=
    (hc.sub contDiffAt_const).div_const _
  have g2 := (contDiffAt_gam him).comp w hlin
  exact ((g1.sub g2).sub contDiffAt_const |>.add contDiffAt_const).contDiffWithinAt

end Hyp

end ClosedTriangle

end DifferentialGeometry.Topology.ThreeManifold.Seifert
