module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldOneConeLayout
public import DifferentialGeometry.Analysis.Complex.ConformalJacobian
public import DifferentialGeometry.Geometry.Hyperbolic.UpperHalfPlane
public import DifferentialGeometry.Analysis.Complex.Circle

public import DifferentialGeometry.Geometry.Hyperbolic.PoincareDisc
public import DifferentialGeometry.Geometry.Hyperbolic.ConeCoordinates
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter Set Metric
open scoped ComplexConjugate ContDiff Topology

open Complex Filter Set Metric
open DifferentialGeometry.Geometry.Hyperbolic.UpperHalfPlane
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace ConeShape

variable (σ : ConeShape)

def chartInv (ζ : ℂ) : ℂ :=
  ((σ.rightFoot : ℂ) * ζ + σ.chartScale * σ.leftFoot) / (ζ + σ.chartScale)

theorem rightFoot_sub_leftFoot : σ.rightFoot - σ.leftFoot = 1 / 2 := by
  unfold rightFoot leftFoot; ring

theorem add_chartScale_ne {ζ : ℂ} (hζ : 0 < ζ.im) : ζ + σ.chartScale ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem chartInv_im {ζ : ℂ} (hζ : 0 < ζ.im) :
    (σ.chartInv ζ).im = σ.chartScale * (1 / 2) * ζ.im / normSq (ζ + σ.chartScale) := by
  have h := σ.add_chartScale_ne hζ
  have hn : normSq (ζ + σ.chartScale) ≠ 0 := normSq_eq_zero.not.2 h
  rw [chartInv, div_im]
  simp only [add_im, add_re, mul_im, mul_re, ofReal_re, ofReal_im]
  rw [← σ.rightFoot_sub_leftFoot]
  rw [normSq_apply] at hn ⊢
  field_simp
  ring

theorem chartInv_im_pos {ζ : ℂ} (hζ : 0 < ζ.im) : 0 < (σ.chartInv ζ).im := by
  rw [σ.chartInv_im hζ]
  have := σ.chartScale_pos
  have := normSq_pos.2 (σ.add_chartScale_ne hζ)
  positivity

theorem fermiChart_chartInv {ζ : ℂ} (hζ : 0 < ζ.im) : σ.fermiChart (σ.chartInv ζ) = ζ := by
  have h := σ.add_chartScale_ne hζ
  have hk : (σ.chartScale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 σ.chartScale_pos.ne'
  have hd : ((σ.rightFoot : ℂ) - σ.leftFoot) ≠ 0 := by
    rw [← Complex.ofReal_sub, σ.rightFoot_sub_leftFoot]; norm_num
  unfold fermiChart chartInv
  have e1 : ((σ.rightFoot : ℂ) * ζ + σ.chartScale * σ.leftFoot) / (ζ + σ.chartScale) - σ.leftFoot =
      ζ * ((σ.rightFoot : ℂ) - σ.leftFoot) / (ζ + σ.chartScale) := by field_simp; ring
  have e2 : (σ.rightFoot : ℂ) - ((σ.rightFoot : ℂ) * ζ + σ.chartScale * σ.leftFoot) /
      (ζ + σ.chartScale) =
        σ.chartScale * ((σ.rightFoot : ℂ) - σ.leftFoot) / (ζ + σ.chartScale) := by
    field_simp; ring
  rw [e1, e2]
  field_simp

theorem chartInv_fermiChart {z : ℂ} (hz : 0 < z.im) : σ.chartInv (σ.fermiChart z) = z := by
  have h1 := σ.rightFoot_sub_ne hz
  have hk : (σ.chartScale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 σ.chartScale_pos.ne'
  have hd : ((σ.rightFoot : ℂ) - σ.leftFoot) ≠ 0 := by
    rw [← Complex.ofReal_sub, σ.rightFoot_sub_leftFoot]; norm_num
  unfold fermiChart chartInv
  have e1 : (σ.chartScale : ℂ) * (z - σ.leftFoot) / (σ.rightFoot - z) + σ.chartScale =
      σ.chartScale * ((σ.rightFoot : ℂ) - σ.leftFoot) / (σ.rightFoot - z) := by field_simp; ring
  rw [e1]
  field_simp
  ring

theorem hasDerivAt_fermiChart {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt σ.fermiChart
      (σ.chartScale * ((σ.rightFoot : ℂ) - σ.leftFoot) / ((σ.rightFoot : ℂ) - z) ^ 2) z := by
  have h1 := σ.rightFoot_sub_ne hz
  have hn : HasDerivAt (fun x : ℂ => (σ.chartScale : ℂ) * (x - σ.leftFoot))
      (σ.chartScale * (1 - 0)) z :=
    ((hasDerivAt_id' z).sub (hasDerivAt_const z (σ.leftFoot : ℂ))).const_mul _
  have hd : HasDerivAt (fun x : ℂ => (σ.rightFoot : ℂ) - x) (0 - 1) z :=
    (hasDerivAt_const z (σ.rightFoot : ℂ)).sub (hasDerivAt_id' z)
  have h := hn.div hd h1
  unfold fermiChart
  convert h using 1
  field_simp
  ring

theorem hasDerivAt_chartInv {ζ : ℂ} (hζ : 0 < ζ.im) :
    HasDerivAt σ.chartInv
      (σ.chartScale * ((σ.rightFoot : ℂ) - σ.leftFoot) / (ζ + σ.chartScale) ^ 2) ζ := by
  have h1 := σ.add_chartScale_ne hζ
  have hn : HasDerivAt (fun x : ℂ => (σ.rightFoot : ℂ) * x + σ.chartScale * σ.leftFoot)
      (σ.rightFoot * 1 + 0) ζ :=
    ((hasDerivAt_id' ζ).const_mul _).add (hasDerivAt_const ζ _)
  have hd : HasDerivAt (fun x : ℂ => x + σ.chartScale) (1 + 0) ζ :=
    (hasDerivAt_id' ζ).add (hasDerivAt_const ζ _)
  have h := hn.div hd h1
  unfold chartInv
  convert h using 1
  field_simp
  ring

end ConeShape



def coreHyp : ℂ := ⟨-(201 / 1000), 49 / 50⟩

theorem coreHyp_im_pos : 0 < coreHyp.im := by
  simp [coreHyp]




namespace ConeShape

variable (σ : ConeShape)

def coreMap (z : ℂ) : ℂ := Geometry.Hyperbolic.coneDisc coreHyp (σ.fermiChart z)

def coreInv (w : ℂ) : ℂ := σ.chartInv (DifferentialGeometry.Geometry.Hyperbolic.discInv coreHyp w)

theorem norm_coreMap_lt_one {z : ℂ} (hz : 0 < z.im) : ‖σ.coreMap z‖ < 1 :=
  Geometry.Hyperbolic.norm_coneDisc_lt_one coreHyp_im_pos (σ.fermiChart_im_pos hz)

theorem coreInv_im_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (σ.coreInv w).im :=
  σ.chartInv_im_pos (DifferentialGeometry.Geometry.Hyperbolic.discInv_im_pos coreHyp_im_pos hw)

theorem coreMap_coreInv {w : ℂ} (hw : ‖w‖ < 1) : σ.coreMap (σ.coreInv w) = w := by
  rw [coreMap, coreInv, σ.fermiChart_chartInv (DifferentialGeometry.Geometry.Hyperbolic.discInv_im_pos coreHyp_im_pos hw),
    cayleyTransform_circleMap coreHyp_im_pos hw]

theorem coreInv_coreMap {z : ℂ} (hz : 0 < z.im) : σ.coreInv (σ.coreMap z) = z := by
  rw [coreMap, coreInv, DifferentialGeometry.Geometry.Hyperbolic.discInv_coneDisc coreHyp_im_pos (σ.fermiChart_im_pos hz),
    σ.chartInv_fermiChart hz]

theorem hasDerivAt_coreMap {z : ℂ} (hz : 0 < z.im) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt σ.coreMap d z := by
  have hY := σ.fermiChart_im_pos hz
  have h1 := σ.hasDerivAt_fermiChart hz
  have h2 := Geometry.Hyperbolic.hasDerivAt_coneDisc coreHyp_im_pos hY
  refine ⟨_, ?_, h2.comp z h1⟩
  have hk : (σ.chartScale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 σ.chartScale_pos.ne'
  have hd : ((σ.rightFoot : ℂ) - σ.leftFoot) ≠ 0 := by
    rw [← Complex.ofReal_sub, σ.rightFoot_sub_leftFoot]; norm_num
  apply mul_ne_zero
  · exact div_ne_zero (DifferentialGeometry.Analysis.Complex.sub_conj_ne_zero_of_im_pos coreHyp_im_pos)
      (pow_ne_zero 2 (Geometry.Hyperbolic.sub_conj_ne_zero coreHyp_im_pos hY))
  · exact div_ne_zero (mul_ne_zero hk hd) (pow_ne_zero 2 (σ.rightFoot_sub_ne hz))

theorem hasDerivAt_coreInv {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt σ.coreInv d w := by
  have hζ := DifferentialGeometry.Geometry.Hyperbolic.discInv_im_pos coreHyp_im_pos hw
  have h1 := DifferentialGeometry.Geometry.Hyperbolic.hasDerivAt_discInv coreHyp hw
  have h2 := σ.hasDerivAt_chartInv hζ
  refine ⟨_, ?_, h2.comp w h1⟩
  have hk : (σ.chartScale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 σ.chartScale_pos.ne'
  have hd : ((σ.rightFoot : ℂ) - σ.leftFoot) ≠ 0 := by
    rw [← Complex.ofReal_sub, σ.rightFoot_sub_leftFoot]; norm_num
  apply mul_ne_zero
  · exact div_ne_zero (mul_ne_zero hk hd) (pow_ne_zero 2 (σ.add_chartScale_ne hζ))
  · exact div_ne_zero (DifferentialGeometry.Analysis.Complex.sub_conj_ne_zero_of_im_pos coreHyp_im_pos)
      (pow_ne_zero 2 (Complex.one_sub_ne_zero_of_norm_lt_one hw))

theorem contDiffAt_coreMap {z : ℂ} (hz : 0 < z.im) : ContDiffAt ℝ ∞ σ.coreMap z := by
  have hY := σ.fermiChart_im_pos hz
  have h1 : ContDiffAt ℂ ∞ σ.fermiChart z := by
    have h1 := σ.rightFoot_sub_ne hz
    unfold fermiChart
    exact (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).div
      (contDiffAt_const.sub contDiffAt_id) h1
  exact ((Geometry.Hyperbolic.contDiffAt_coneDisc coreHyp_im_pos hY).comp z h1).restrict_scalars ℝ

theorem contDiffAt_coreInv {w : ℂ} (hw : ‖w‖ < 1) : ContDiffAt ℝ ∞ σ.coreInv w := by
  have hζ := DifferentialGeometry.Geometry.Hyperbolic.discInv_im_pos coreHyp_im_pos hw
  have h1 : ContDiffAt ℂ ∞ (DifferentialGeometry.Geometry.Hyperbolic.discInv coreHyp) w := by
    unfold DifferentialGeometry.Geometry.Hyperbolic.discInv
    exact (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).div
      (contDiffAt_const.sub contDiffAt_id) (Complex.one_sub_ne_zero_of_norm_lt_one hw)
  have h2 : ContDiffAt ℂ ∞ σ.chartInv (DifferentialGeometry.Geometry.Hyperbolic.discInv coreHyp w) := by
    unfold chartInv
    exact ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).div
      (contDiffAt_id.add contDiffAt_const) (σ.add_chartScale_ne hζ)
  exact (h2.comp w h1).restrict_scalars ℝ

theorem continuousOn_coreInv : ContinuousOn σ.coreInv (ball 0 1) := fun w hw =>
  (σ.contDiffAt_coreInv (by simpa using hw)).continuousAt.continuousWithinAt

theorem det_fderiv_coreMap_pos {z : ℂ} (hz : 0 < z.im) : 0 < (fderiv ℝ σ.coreMap z).det := by
  obtain ⟨d, hd, h⟩ := σ.hasDerivAt_coreMap hz
  rw [det_fderiv_of_hasDerivAt h]
  exact normSq_pos.2 hd

theorem det_fderiv_coreInv_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (fderiv ℝ σ.coreInv w).det := by
  obtain ⟨d, hd, h⟩ := σ.hasDerivAt_coreInv hw
  rw [det_fderiv_of_hasDerivAt h]
  exact normSq_pos.2 hd

theorem coreInv_injOn : InjOn σ.coreInv (ball 0 1) := by
  intro w hw w' hw' h
  have := congrArg σ.coreMap h
  rwa [σ.coreMap_coreInv (by simpa using hw), σ.coreMap_coreInv (by simpa using hw')] at this

theorem coreMap_injOn {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im)
    (h : σ.coreMap z = σ.coreMap z') : z = z' := by
  have := congrArg σ.coreInv h
  rwa [σ.coreInv_coreMap hz, σ.coreInv_coreMap hz'] at this

end ConeShape



theorem normSq_coneDisc_coreHyp (ζ : ℂ) :
    normSq (Geometry.Hyperbolic.coneDisc coreHyp ζ) =
      ((ζ.re + 201 / 1000) ^ 2 + (ζ.im - 49 / 50) ^ 2) /
        ((ζ.re + 201 / 1000) ^ 2 + (ζ.im + 49 / 50) ^ 2) := by
  rw [Geometry.Hyperbolic.normSq_coneDisc, normSq_apply, normSq_apply]
  simp [coreHyp]
  ring_nf

theorem denom_pos {ζ : ℂ} (hζ : 0 < ζ.im) :
    0 < (ζ.re + 201 / 1000) ^ 2 + (ζ.im + 49 / 50) ^ 2 := by positivity

theorem norm_lt_of_inner_core {ζ : ℂ} (hζ : 0 < ζ.im)
    (h : normSq (ζ - coreCentre) < coreInner ^ 2) : ‖Geometry.Hyperbolic.coneDisc coreHyp ζ‖ < 17 / 200 := by
  rw [normSq_sub_coreCentre, coreInner] at h
  have hsq : normSq (Geometry.Hyperbolic.coneDisc coreHyp ζ) < (17 / 200) ^ 2 := by
    rw [normSq_coneDisc_coreHyp, div_lt_iff₀ (denom_pos hζ)]
    have hY : 828 / 1000 < ζ.im := by nlinarith [sq_nonneg (-ζ.re - 201 / 1000)]
    nlinarith [sq_nonneg (ζ.re + 201 / 1000)]
  rw [← Complex.sq_norm] at hsq
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

theorem le_norm_of_inner_core {ζ : ℂ} (hζ : 0 < ζ.im)
    (h : 17 / 200 ≤ ‖Geometry.Hyperbolic.coneDisc coreHyp ζ‖) : coreInner ^ 2 ≤ normSq (ζ - coreCentre) := by
  by_contra hlt
  push Not at hlt
  have := norm_lt_of_inner_core hζ hlt
  linarith

theorem outer_core_of_norm_le {ζ : ℂ} (hζ : 0 < ζ.im) (h : ‖Geometry.Hyperbolic.coneDisc coreHyp ζ‖ ≤ 89 / 1000) :
    normSq (ζ - coreCentre) ≤ coreOuter ^ 2 := by
  have hsq : normSq (Geometry.Hyperbolic.coneDisc coreHyp ζ) ≤ (89 / 1000) ^ 2 := by
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [normSq_coneDisc_coreHyp, div_le_iff₀ (denom_pos hζ)] at hsq
  rw [normSq_sub_coreCentre, coreOuter]
  have hY : ζ.im ≤ 6 / 5 := by nlinarith [sq_nonneg (ζ.re + 201 / 1000)]
  nlinarith [sq_nonneg (ζ.re + 201 / 1000)]



namespace ConeShape

variable (σ : ConeShape)

theorem outer_core_of_coreMap_le {z : ℂ} (hz : 0 < z.im) (h : ‖σ.coreMap z‖ ≤ 89 / 1000) :
    normSq (σ.fermiChart z - coreCentre) ≤ coreOuter ^ 2 :=
  outer_core_of_norm_le (σ.fermiChart_im_pos hz) h

theorem inner_core_of_coreMap {z : ℂ} (hz : 0 < z.im) (h : 17 / 200 ≤ ‖σ.coreMap z‖) :
    coreInner ^ 2 ≤ normSq (σ.fermiChart z - coreCentre) :=
  le_norm_of_inner_core (σ.fermiChart_im_pos hz) h

theorem mem_triangle_of_coreMap_le (h₁ : Real.cos σ.θ₁ = 0 ∨ 1 / 2 ≤ Real.cos σ.θ₁)
    (h₂ : Real.cos σ.θ₂ = 0 ∨ 1 / 2 ≤ Real.cos σ.θ₂) {z : ℂ} (hz : 0 < z.im)
    (h : ‖σ.coreMap z‖ ≤ 89 / 1000) :
    z ∈ σ.triangle ∧ 0 < σ.wallSide 0 z ∧ 0 < σ.wallSide 1 z ∧ 0 < σ.wallSide 2 z := by
  obtain ⟨h0, h1, h2⟩ := σ.wallSide_pos_of_outer_core h₁ h₂ hz (σ.outer_core_of_coreMap_le hz h)
  have h2' : 0 < σ.wallSide 2 z := by
    have h3 : 0 < σ.sinhN z := by linarith
    unfold sinhN at h3
    have h4 := mul_pos h3 hz
    rw [div_mul_cancel₀ _ hz.ne'] at h4
    linarith
  refine ⟨⟨hz, fun i => ?_⟩, h0, h1, h2'⟩
  fin_cases i
  · exact h0.le
  · exact h1.le
  · exact h2'.le

end ConeShape

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert


namespace ConeShape

variable (σ : ConeShape)

theorem coreHyp_mem_outer : normSq (coreHyp - coreCentre) ≤ coreOuter ^ 2 := by
  rw [normSq_sub_coreCentre, coreOuter]
  simp [coreHyp]
  norm_num

theorem wallOneChart_eq (ζ : ℂ) :
    σ.wallOneChart ζ = (-(1 - Real.cos σ.θ₁)) * normSq ζ +
      (2 * σ.chartScale * Real.cos σ.θ₁) * ζ.re + (1 + Real.cos σ.θ₂) := by
  unfold wallOneChart; ring

theorem wallZeroChart_eq (ζ : ℂ) :
    σ.wallZeroChart ζ = (1 + Real.cos σ.θ₂) * normSq ζ +
      (2 * σ.chartScale * Real.cos σ.θ₂) * ζ.re + (-(σ.chartScale ^ 2 * (1 - Real.cos σ.θ₂))) := by
  unfold wallZeroChart; ring

theorem wallSide_two_nonneg_iff {z : ℂ} (hz : 0 < z.im) :
    0 ≤ σ.wallSide 2 z ↔ 0 ≤ -(σ.fermiChart z).re := by
  have hN := σ.normSq_sub_rightFoot_pos hz
  have hk := σ.chartScale_pos
  rw [σ.fermiChart_re, neg_neg]
  constructor
  · intro h; positivity
  · intro h
    have := mul_nonneg h hN.le
    rw [div_mul_cancel₀ _ hN.ne'] at this
    exact nonneg_of_mul_nonneg_right this hk

theorem wallSide_one_nonneg_iff {z : ℂ} (hz : 0 < z.im) :
    0 ≤ σ.wallSide 1 z ↔ 0 ≤ σ.wallOneChart (σ.fermiChart z) := by
  have hN := σ.normSq_sub_rightFoot_pos hz
  have hk := σ.chartScale_pos
  rw [σ.wallOneChart_fermiChart hz]
  constructor
  · intro h; positivity
  · intro h
    have := mul_nonneg h hN.le
    rw [div_mul_cancel₀ _ hN.ne'] at this
    exact nonneg_of_mul_nonneg_right this (by positivity)

theorem wallSide_zero_nonneg_iff {z : ℂ} (hz : 0 < z.im) :
    0 ≤ σ.wallSide 0 z ↔ 0 ≤ σ.wallZeroChart (σ.fermiChart z) := by
  have hN := σ.normSq_sub_rightFoot_pos hz
  have hk := σ.chartScale_pos
  rw [σ.wallZeroChart_fermiChart hz]
  constructor
  · intro h; positivity
  · intro h
    have := mul_nonneg h hN.le
    rw [div_mul_cancel₀ _ hN.ne'] at this
    exact nonneg_of_mul_nonneg_right this (by positivity)

theorem coreInv_smul_mem_triangle (h₁ : Real.cos σ.θ₁ = 0 ∨ 1 / 2 ≤ Real.cos σ.θ₁)
    (h₂ : Real.cos σ.θ₂ = 0 ∨ 1 / 2 ≤ Real.cos σ.θ₂) {z : ℂ} (hz : z ∈ σ.triangle) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : σ.coreInv ((t : ℂ) * σ.coreMap z) ∈ σ.triangle := by
  have ha := coreHyp_im_pos
  have hY := σ.fermiChart_im_pos hz.1
  have hw := σ.norm_coreMap_lt_one hz.1
  have htw : ‖(t : ℂ) * σ.coreMap z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    nlinarith [norm_nonneg (σ.coreMap z)]
  have hζt := DifferentialGeometry.Geometry.Hyperbolic.discInv_im_pos ha htw
  have hzt := σ.coreInv_im_pos htw
  have hchart : σ.fermiChart (σ.coreInv ((t : ℂ) * σ.coreMap z)) =
      DifferentialGeometry.Geometry.Hyperbolic.discInv coreHyp ((t : ℂ) * σ.coreMap z) := σ.fermiChart_chartInv hζt
  have hback : DifferentialGeometry.Geometry.Hyperbolic.discInv coreHyp (σ.coreMap z) = σ.fermiChart z := DifferentialGeometry.Geometry.Hyperbolic.discInv_coneDisc ha hY
  refine ⟨hzt, fun i => ?_⟩
  fin_cases i
  · change 0 ≤ σ.wallSide 0 _
    rw [σ.wallSide_zero_nonneg_iff hzt, hchart, wallZeroChart_eq]
    refine DifferentialGeometry.Geometry.Hyperbolic.wall_quadratic_discInv_nonneg ?_ hw ?_ ht0 ht1
    · rw [← wallZeroChart_eq]; exact core_wallZero_pos σ h₁ h₂ coreHyp_mem_outer
    · rw [← wallZeroChart_eq, hback, ← σ.wallSide_zero_nonneg_iff hz.1]; exact hz.2 0
  · change 0 ≤ σ.wallSide 1 _
    rw [σ.wallSide_one_nonneg_iff hzt, hchart, wallOneChart_eq]
    refine DifferentialGeometry.Geometry.Hyperbolic.wall_quadratic_discInv_nonneg ?_ hw ?_ ht0 ht1
    · rw [← wallOneChart_eq]; exact core_wallOne_pos σ h₁ h₂ coreHyp_mem_outer
    · rw [← wallOneChart_eq, hback, ← σ.wallSide_one_nonneg_iff hz.1]; exact hz.2 1
  · change 0 ≤ σ.wallSide 2 _
    rw [σ.wallSide_two_nonneg_iff hzt, hchart]
    have e : ∀ ζ : ℂ, -ζ.re = 0 * normSq ζ + (-1) * ζ.re + 0 := fun ζ => by ring
    rw [e]
    refine DifferentialGeometry.Geometry.Hyperbolic.wall_quadratic_discInv_nonneg ?_ hw ?_ ht0 ht1
    · simp [coreHyp]
    · rw [← e, hback, ← σ.wallSide_two_nonneg_iff hz.1]; exact hz.2 2

def coreOut : Set ℂ := {z | z ∈ σ.triangle ∧ 87 / 1000 < ‖σ.coreMap z‖}

theorem isPreconnected_coreOut (h₁ : Real.cos σ.θ₁ = 0 ∨ 1 / 2 ≤ Real.cos σ.θ₁)
    (h₂ : Real.cos σ.θ₂ = 0 ∨ 1 / 2 ≤ Real.cos σ.θ₂) : IsPreconnected σ.coreOut := by
  obtain ⟨ρ₂, hρ₂⟩ : ∃ ρ₂ : ℝ, ρ₂ = 89 / 1000 := ⟨_, rfl⟩
  set C := σ.coreInv '' sphere (0 : ℂ) ρ₂ with hC
  have hball : ∀ w : ℂ, ‖w‖ ≤ ρ₂ → ‖w‖ < 1 := fun w hw => by rw [hρ₂] at hw; linarith
  have hinT : ∀ w : ℂ, ‖w‖ ≤ ρ₂ → σ.coreInv w ∈ σ.triangle := by
    intro w hw
    have h1 := hball w hw
    have hz := σ.coreInv_im_pos h1
    refine (σ.mem_triangle_of_coreMap_le h₁ h₂ hz ?_).1
    rw [σ.coreMap_coreInv h1, ← hρ₂]
    exact hw
  have hCsub : C ⊆ σ.coreOut := by
    rintro _ ⟨q, hq, rfl⟩
    have hq' : ‖q‖ = ρ₂ := by simpa using hq
    refine ⟨hinT q hq'.le, ?_⟩
    rw [σ.coreMap_coreInv (hball q hq'.le), hq', hρ₂]
    norm_num
  have hCc : IsPreconnected C :=
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 ρ₂).image _
      (σ.continuousOn_coreInv.mono fun q hq => by
        have : ‖q‖ = ρ₂ := by simpa using hq
        simp only [mem_ball, dist_zero_right]
        rw [this, hρ₂]; norm_num)
  have hx₀ : σ.coreInv (ρ₂ : ℂ) ∈ C := ⟨(ρ₂ : ℂ), by simp [hρ₂], rfl⟩
  refine isPreconnected_of_forall (σ.coreInv (ρ₂ : ℂ)) fun z hz => ?_
  obtain ⟨hzT, hzr⟩ := hz
  set w := σ.coreMap z with hw
  set r := ‖w‖ with hr
  have hr1 : r < 1 := σ.norm_coreMap_lt_one hzT.1
  have hr0 : 0 < r := by linarith
  set seg := (fun s : ℝ => σ.coreInv ((s : ℂ) * w)) '' uIcc 1 (ρ₂ / r) with hseg
  have hnorm : ∀ s ∈ uIcc 1 (ρ₂ / r), ‖(s : ℂ) * w‖ = s * r ∧ 0 ≤ s := by
    intro s hs
    have hs0 : 0 ≤ s := by
      rcases le_total 1 (ρ₂ / r) with h | h
      · rw [uIcc_of_le h] at hs; linarith [hs.1]
      · rw [uIcc_of_ge h] at hs; linarith [hs.1, div_pos (by rw [hρ₂]; norm_num : (0 : ℝ) < ρ₂) hr0]
    refine ⟨?_, hs0⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
  have hsr : ∀ s ∈ uIcc 1 (ρ₂ / r), (87 / 1000 < s * r ∧ s * r ≤ max r ρ₂) := by
    intro s hs
    have hρr : ρ₂ / r * r = ρ₂ := div_mul_cancel₀ _ hr0.ne'
    rcases le_total 1 (ρ₂ / r) with h | h
    · rw [uIcc_of_le h] at hs
      have h1 := mul_le_mul_of_nonneg_right hs.2 hr0.le
      have h2 := mul_le_mul_of_nonneg_right hs.1 hr0.le
      rw [hρr] at h1
      constructor <;> nlinarith [le_max_right r ρ₂]
    · rw [uIcc_of_ge h] at hs
      have h1 := mul_le_mul_of_nonneg_right hs.2 hr0.le
      have h2 := mul_le_mul_of_nonneg_right hs.1 hr0.le
      rw [hρr] at h2
      constructor <;> nlinarith [le_max_left r ρ₂]
  have hsegsub : seg ⊆ σ.coreOut := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hn, hs0⟩ := hnorm s hs
    obtain ⟨hlo, hhi⟩ := hsr s hs
    have h1 : ‖(s : ℂ) * w‖ < 1 := by
      rw [hn]; exact lt_of_le_of_lt hhi (max_lt hr1 (by rw [hρ₂]; norm_num))
    refine ⟨?_, by rw [σ.coreMap_coreInv h1, hn]; exact hlo⟩
    rcases le_or_gt s 1 with hs1 | hs1
    · rw [hw]; exact σ.coreInv_smul_mem_triangle h₁ h₂ hzT hs0 hs1
    · apply hinT
      rw [hn]
      have hle : ρ₂ / r ≥ s := by
        rcases le_total 1 (ρ₂ / r) with h | h
        · rw [uIcc_of_le h] at hs; exact hs.2
        · rw [uIcc_of_ge h] at hs; linarith [hs.2]
      have := (le_div_iff₀ hr0).1 hle
      linarith
  have hsegc : IsPreconnected seg := by
    refine isPreconnected_uIcc.image _ fun s hs => ?_
    obtain ⟨hn, -⟩ := hnorm s hs
    obtain ⟨-, hhi⟩ := hsr s hs
    have h1 : ‖(s : ℂ) * w‖ < 1 := by
      rw [hn]; exact lt_of_le_of_lt hhi (max_lt hr1 (by rw [hρ₂]; norm_num))
    have hc := (σ.contDiffAt_coreInv h1).continuousAt
    have hf : ContinuousAt (fun s : ℝ => (s : ℂ) * w) s := by fun_prop
    exact (ContinuousAt.comp (g := σ.coreInv) (f := fun s : ℝ => (s : ℂ) * w) hc
      hf).continuousWithinAt
  have hzseg : z ∈ seg := ⟨1, left_mem_uIcc, by
    simp only [ofReal_one, one_mul, hw]; exact σ.coreInv_coreMap hzT.1⟩
  have hcseg : σ.coreInv (((ρ₂ / r : ℝ) : ℂ) * w) ∈ seg := ⟨ρ₂ / r, right_mem_uIcc, rfl⟩
  have hcC : σ.coreInv (((ρ₂ / r : ℝ) : ℂ) * w) ∈ C := by
    refine ⟨((ρ₂ / r : ℝ) : ℂ) * w, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (by rw [hρ₂]; norm_num) hr0), ← hr, div_mul_cancel₀ _ hr0.ne']
  refine ⟨seg ∪ C, union_subset hsegsub hCsub, Or.inr hx₀, Or.inl hzseg,
    hsegc.union _ hcseg hcC hCc⟩

end ConeShape

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
