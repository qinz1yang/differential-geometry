module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryHypScrews
public import DifferentialGeometry.Analysis.Complex.Cayley
public import DifferentialGeometry.Topology.LoopSpace.RadialLoopExtension
public import DifferentialGeometry.Analysis.Complex.Basic
public import DifferentialGeometry.Analysis.Complex.Argument
public import DifferentialGeometry.Geometry.Hyperbolic.CanonicalCoordinates
public import DifferentialGeometry.Analysis.Complex.UnitDisc
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.Angle
import all DifferentialGeometry.Geometry.Thurston.Models.ConeModel
import all DifferentialGeometry.Geometry.Thurston.Models.CoordinateHomogeneity

@[expose] public section

section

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
end
end

set_option autoImplicit false

noncomputable section

open Complex Set
open scoped ComplexConjugate ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace ClosedTriangle

namespace Hyp

open DifferentialGeometry.Geometry

def hypGauge (c w : ℂ) : ℝ := 2 * arg (1 - conj c * w)

section GaugeD

theorem abs_hypGauge_lt {c w : ℂ} (hc : ‖c‖ < 1) (hw : ‖w‖ < 1) : |hypGauge c w| < Real.pi := by
  have := Complex.abs_arg_lt_pi_div_two_of_re_pos (DifferentialGeometry.Analysis.Complex.re_one_sub_conj_mul_pos hc hw)
  rw [hypGauge, abs_mul, abs_two]
  linarith only [this]

theorem hypGauge_self {c : ℂ} (hc : ‖c‖ < 1) : hypGauge c c = 0 := by
  have h : 1 - conj c * c = ((1 - normSq c : ℝ) : ℂ) := by
    rw [mul_comm, mul_conj]; push_cast; ring
  have hpos : 0 < 1 - normSq c := by
    have := Geometry.Hyperbolic.normSq_lt_one_of_norm_lt hc
    linarith
  rw [hypGauge, h, arg_ofReal_of_nonneg hpos.le, mul_zero]

theorem hypGauge_zero_right (c : ℂ) : hypGauge c 0 = 0 := by simp [hypGauge]

theorem hypGauge_zero_left (w : ℂ) : hypGauge 0 w = 0 := by simp [hypGauge]

theorem hypGauge_odd {c z z' : ℂ} (hz : 0 < (1 - conj c * z).re)
    (h : conj c * z' = conj (conj c * z)) : hypGauge c z' = -hypGauge c z := by
  have e : 1 - conj c * z' = conj (1 - conj c * z) := by rw [h, map_sub, map_one]
  have hne : arg (1 - conj c * z) ≠ Real.pi := by
    have hlt := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_of_re_pos hz)
    intro h'; linarith only [hlt.1, hlt.2, Real.pi_pos, h']
  rw [hypGauge, hypGauge, e, arg_conj, ite_eq_right_iff.mpr (fun h' => absurd h' hne)]
  ring

theorem hypGauge_conj {c w : ℂ} (hw : 0 < (1 - conj c * w).re) :
    hypGauge (conj c) (conj w) = -hypGauge c w := by
  have e : 1 - conj (conj c) * conj w = conj (1 - conj c * w) := by
    simp only [map_sub, map_mul, map_one]
  have hne : arg (1 - conj c * w) ≠ Real.pi := by
    have hlt := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_of_re_pos hw)
    intro h'; linarith only [hlt.1, hlt.2, Real.pi_pos, h']
  rw [hypGauge, hypGauge, e, arg_conj, ite_eq_right_iff.mpr (fun h' => absurd h' hne)]
  ring

theorem hypGauge_rot {u : ℂ} (hu : ‖u‖ = 1) (c w : ℂ) :
    hypGauge (u * c) (u * w) = hypGauge c w := by
  have h : conj (u * c) * (u * w) = conj c * w := by
    rw [map_mul]
    have hn : conj u * u = 1 := by
      rw [mul_comm, mul_conj, normSq_eq_norm_sq, hu]; norm_num
    calc (conj u * conj c) * (u * w) = (conj u * u) * (conj c * w) := by ring
      _ = 1 * (conj c * w) := by rw [hn]
      _ = conj c * w := by rw [one_mul]
  rw [hypGauge, hypGauge, h]

theorem contDiffOn_hypGauge (c : ℂ) (hc : ‖c‖ < 1) :
    ContDiffOn ℝ ∞ (hypGauge c) (Metric.ball 0 1) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  have hre := DifferentialGeometry.Analysis.Complex.re_one_sub_conj_mul_pos hc hw
  have hs : 1 - conj c * w ∈ slitPlane := Or.inl hre
  have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => 1 - conj c * u) w :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  exact (contDiffAt_const.mul ((DifferentialGeometry.Topology.contDiffAt_arg_of_mem_slitPlane hs).comp w h1)).contDiffWithinAt

end GaugeD

section Formula

theorem gam_eq_neg_arg {Z : ℂ} (hZ : 0 < Z.im + 1) : gam Z = -2 * arg (1 - I * Z) := by
  have hre : (1 - I * Z).re = Z.im + 1 := by simp; ring
  have him : (1 - I * Z).im = -Z.re := by simp
  rw [DifferentialGeometry.Analysis.arg_eq_arctan_of_re_pos (by rw [hre]; exact hZ), hre, him, neg_div, Real.arctan_neg, gam]
  ring

theorem cay_cayInv {w : ℂ} (hw : w ≠ I) : cay (cayInv w) = w :=
  Complex.cayley_cayleyInv hw

theorem gauge_ratio (v : ModelCoordinates) {Z : ℂ} (hZ : 0 < Z.im) :
    (1 - I * ((Z - hypShiftB v) / hypShiftA v)) * (1 - I * uhp v) =
      ((normSq (uhp v + I) / (2 * hypShiftA v) : ℝ) : ℂ) *
        ((1 - conj (cay (uhp v)) * cay Z) * (1 - I * Z)) := by
  have hA := hypShiftA_pos v
  have hA' : (hypShiftA v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hA.ne'
  set V := uhp v with hV
  have hVim := uhp_im_pos v
  have hV1 := add_I_ne_zero hVim
  have hV2 := conj_sub_I_ne_zero hVim
  have hZ1 := add_I_ne_zero hZ
  have hVs : V = hypShiftB v + hypShiftA v * I := uhp_eq_shift v
  have hcV : conj V = hypShiftB v - hypShiftA v * I := by rw [hVs]; simp; ring
  have hn : ((normSq (V + I) : ℝ) : ℂ) = (V + I) * (conj V - I) := by
    rw [← mul_conj, map_add, conj_I, sub_eq_add_neg]
  have e1 : 1 - I * ((Z - hypShiftB v) / hypShiftA v) = (-I * (Z - conj V)) / hypShiftA v := by
    have : (1 : ℂ) - I * ((Z - hypShiftB v) / hypShiftA v) =
        (hypShiftA v - I * (Z - hypShiftB v)) / hypShiftA v := by field_simp
    rw [this, hcV]
    congr 1
    linear_combination (hypShiftA v : ℂ) * I_sq
  have e2 : 1 - I * V = -I * (V + I) := by linear_combination I_sq
  have e3 : 1 - I * Z = -I * (Z + I) := by linear_combination I_sq
  rw [one_sub_conj_cay_mul hV2 hZ1, e1, e2, e3]
  push_cast
  rw [hn]
  field_simp
  ring

theorem gaugeU_eq_hypGauge (v : ModelCoordinates) (hv : v 2 = 0) {Z : ℂ} (hZ : 0 < Z.im) :
    gaugeU v Z = hypGauge (hb v) (cay Z) := by
  have hA := hypShiftA_pos v
  have hVim := uhp_im_pos v
  have hZ' : 0 < ((Z - hypShiftB v) / hypShiftA v).im := by
    rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]; exact div_pos hZ hA
  have hc : hb v = cay (uhp v) := hb_eq_cay_uhp 0 v
  have hr : 0 < normSq (uhp v + I) / (2 * hypShiftA v) :=
    div_pos (normSq_pos.mpr (add_I_ne_zero hVim)) (by positivity)
  have hreU : ∀ W : ℂ, 0 < W.im → 0 < (1 - I * W).re := fun W hW => by
    simp only [sub_re, one_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
    linarith only [hW]
  have hW : 0 < (1 - conj (cay (uhp v)) * cay Z).re :=
    DifferentialGeometry.Analysis.Complex.re_one_sub_conj_mul_pos (DifferentialGeometry.Analysis.norm_cay_lt_one hVim) (DifferentialGeometry.Analysis.norm_cay_lt_one hZ)
  have key := DifferentialGeometry.Analysis.arg_add_arg_eq hr (hreU _ hZ') (hreU _ hVim) hW (hreU _ hZ) (gauge_ratio v hZ)
  have h1 : 0 < Z.im + 1 := by linarith only [hZ]
  have h2 : 0 < ((Z - hypShiftB v) / hypShiftA v).im + 1 := by linarith only [hZ']
  have h3 : 0 < (uhp v).im + 1 := by linarith only [hVim]
  rw [gaugeU, hv, gam_eq_neg_arg h1, gam_eq_neg_arg h2, gam_eq_neg_arg h3, hypGauge, hc]
  linarith only [key]

theorem gauge_eq_hypGauge (v : ModelCoordinates) (hv : v 2 = 0) {w : ℂ} (hw : ‖w‖ < 1) :
    Hyp.gauge v w = hypGauge (hb v) w := by
  rw [Hyp.gauge, gaugeU_eq_hypGauge v hv (cayInv_im_pos hw), cay_cayInv (DifferentialGeometry.Analysis.Complex.ne_I_of_norm_lt_one hw)]

theorem screwAt_universalSL2_two_centre
    (hm : ConnectionModel.universalSL2.baseCurvature ≤ 0)
    (v : ModelCoordinates) (hv : v 2 = 0) (p : ℕ+) (q : ℤ) (ℓ : ℝ) (x : ModelCoordinates) :
    screwAt .universalSL2 hm v p q ℓ x 2 = x 2 - ℓ * q / p +
      hypGauge (hb v) (hb (screwAt .universalSL2 hm v p q ℓ x)) - hypGauge (hb v) (hb x) := by
  have h1 : ‖hb (screwAt .universalSL2 hm v p q ℓ x)‖ < 1 := Complex.norm_poincareDisk_lt_one _
  have h2 : ‖hb x‖ < 1 := Complex.norm_poincareDisk_lt_one _
  rw [screwAt_universalSL2_two_gauge hm v p q ℓ x, gauge_eq_hypGauge v hv h1,
    gauge_eq_hypGauge v hv h2]

theorem screwAt_universalSL2_two (hm : ConnectionModel.universalSL2.baseCurvature ≤ 0) {c : ℂ}
    (hc : ‖c‖ < 1) (p : ℕ+) (q : ℤ) (ℓ : ℝ) (x : ModelCoordinates) :
    screwAt .universalSL2 hm (hypVertex c) p q ℓ x 2 =
      x 2 - ℓ * q / p + hypGauge c (hb (screwAt .universalSL2 hm (hypVertex c) p q ℓ x)) -
        hypGauge c (hb x) := by
  have h := screwAt_universalSL2_two_centre hm (hypVertex c) (by simp [hypVertex]) p q ℓ x
  rwa [hb_hypVertex hc] at h

theorem coordinateShift_add_fibreShift (k : CoordinateModel)
    (hk : k = .hyperbolicProduct ∨ k = .universalSL2) (a b y : ModelCoordinates) (s : ℝ) :
    coordinateShift k a b (y + fibreShift s) = coordinateShift k a b y + fibreShift s := by
  rcases hk with rfl | rfl <;>
  · ext i
    fin_cases i <;> simp [coordinateShift, coordinateShiftLinear, fibreShift]
    ring

theorem recentre_add_fibreShift_hyp (m : ConnectionModel) (hm : m.baseCurvature ≤ 0)
    (hmm : m = .hyperbolicProduct ∨ m = .universalSL2) (v x : ModelCoordinates) (s : ℝ) :
    recentre m hm v (x + fibreShift s) = recentre m hm v x + fibreShift s := by
  rcases hmm with rfl | rfl
  · calc recentre .hyperbolicProduct hm v (x + fibreShift s)
        = hyperboloidMap 0 (coordinateShift .hyperbolicProduct (hyperboloidInv 0 0)
            (hyperboloidInv 0 v) (hyperboloidInv 0 (x + fibreShift s))) :=
          recentre_hyperbolicProduct_apply hm v (x + fibreShift s)
      _ = hyperboloidMap 0 (coordinateShift .hyperbolicProduct (hyperboloidInv 0 0)
            (hyperboloidInv 0 v) (hyperboloidInv 0 x + fibreShift s)) :=
          congrArg (hyperboloidMap 0)
            (congrArg (fun y => coordinateShift .hyperbolicProduct (hyperboloidInv 0 0)
              (hyperboloidInv 0 v) y) (hyperboloidInv_add_fibreShift 0 x s))
      _ = hyperboloidMap 0 (coordinateShift .hyperbolicProduct (hyperboloidInv 0 0)
            (hyperboloidInv 0 v) (hyperboloidInv 0 x)) + fibreShift s :=
          (congrArg (hyperboloidMap 0)
            (coordinateShift_add_fibreShift .hyperbolicProduct (Or.inl rfl)
              (hyperboloidInv 0 0) (hyperboloidInv 0 v) (hyperboloidInv 0 x) s)).trans
            (hyperboloidMap_add_fibreShift 0 (coordinateShift .hyperbolicProduct (hyperboloidInv 0 0)
              (hyperboloidInv 0 v) (hyperboloidInv 0 x)) s)
      _ = recentre .hyperbolicProduct hm v x + fibreShift s :=
          (congrArg (fun z => z + fibreShift s) (recentre_hyperbolicProduct_apply hm v x)).symm
  · calc recentre .universalSL2 hm v (x + fibreShift s)
        = hyperboloidMap 1 (coordinateShift .universalSL2 (hyperboloidInv 1 0)
            (hyperboloidInv 1 v) (hyperboloidInv 1 (x + fibreShift s))) :=
          recentre_universalSL2_apply hm v (x + fibreShift s)
      _ = hyperboloidMap 1 (coordinateShift .universalSL2 (hyperboloidInv 1 0)
            (hyperboloidInv 1 v) (hyperboloidInv 1 x + fibreShift s)) :=
          congrArg (hyperboloidMap 1)
            (congrArg (fun y => coordinateShift .universalSL2 (hyperboloidInv 1 0)
              (hyperboloidInv 1 v) y) (hyperboloidInv_add_fibreShift 1 x s))
      _ = hyperboloidMap 1 (coordinateShift .universalSL2 (hyperboloidInv 1 0)
            (hyperboloidInv 1 v) (hyperboloidInv 1 x)) + fibreShift s :=
          (congrArg (hyperboloidMap 1)
            (coordinateShift_add_fibreShift .universalSL2 (Or.inr rfl)
              (hyperboloidInv 1 0) (hyperboloidInv 1 v) (hyperboloidInv 1 x) s)).trans
            (hyperboloidMap_add_fibreShift 1 (coordinateShift .universalSL2 (hyperboloidInv 1 0)
              (hyperboloidInv 1 v) (hyperboloidInv 1 x)) s)
      _ = recentre .universalSL2 hm v x + fibreShift s :=
          (congrArg (fun z => z + fibreShift s) (recentre_universalSL2_apply hm v x)).symm

end Formula

end Hyp

end ClosedTriangle

end DifferentialGeometry.Topology.ThreeManifold.Seifert
