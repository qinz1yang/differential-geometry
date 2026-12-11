module

public import DifferentialGeometry.Analysis.Parabolic.Energy.TimeCutoff
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldCornerInfMap
public import DifferentialGeometry.Geometry.Hyperbolic.PoincareDisc
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldSeparation
public import DifferentialGeometry.Analysis.Calculus.PolarJacobian
open DifferentialGeometry.Analysis.Parabolic.Energy (timeCutoff_eq_zero_of_le timeCutoff_eq_one_of_le timeCutoff_mem_Icc)

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeShape



variable (σ : ConeShape)

def angleInfW (ν : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1 - ν z) * σ.angleZeroInf z + ν z * σ.angleOneInf z

def cornerInfW (ν : ℂ → ℝ) (Y₁ Y₂ : ℝ) (z : ℂ) : ℂ :=
  (outerProfile σ.constK Y₁ Y₂ z.im : ℂ) * exp ((σ.angleInfW ν z : ℂ) * I)

def blendWeight (z : ℂ) : ℝ := Analysis.Parabolic.Energy.timeCutoff (-1 / 2) (1 / 2) (σ.blendFn z)

theorem contDiffAt_angleInfW {ν : ℂ → ℝ} {z : ℂ} (hz : z ∈ σ.domOne)
    (hν : ContDiffAt ℝ ∞ ν z) : ContDiffAt ℝ ∞ (σ.angleInfW ν) z :=
  ((contDiffAt_const.sub hν).mul (σ.contDiffAt_angleZeroInf hz.1)).add
    (hν.mul (σ.contDiffAt_angleOneInf hz))

theorem exists_hasDerivAt_angleInfW {ν : ℂ → ℝ} {ν' : ℝ} {z : ℂ} (hz : z ∈ σ.domOne)
    (hν : HasDerivAt (fun t : ℝ => ν (z + t)) ν' 0) (hν' : 0 ≤ ν') (h0 : 0 ≤ ν z)
    (h1 : ν z ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ HasDerivAt (fun t : ℝ => σ.angleInfW ν (z + t)) D 0 := by
  obtain ⟨a, ha, had⟩ := σ.exists_hasDerivAt_angleZeroInf hz.1
  obtain ⟨b, hb, hbd⟩ := σ.exists_hasDerivAt_angleOneInf hz
  have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hν).mul had).add (hν.mul hbd)
  refine ⟨_, ?_, h⟩
  have hm1 := σ.angleZeroInf_mem hz.1
  have hm2 := σ.angleOneInf_mem hz
  simp only [Pi.sub_apply, ofReal_zero, add_zero]
  have hc := Analysis.Real.convex_comb_pos h0 h1 ha hb
  have hd : 0 ≤ ν' * (σ.angleOneInf z - σ.angleZeroInf z) :=
    mul_nonneg hν' (by linarith [hm1.2, hm2.1])
  nlinarith

theorem contDiffAt_cornerInfW {ν : ℂ → ℝ} (Y₁ Y₂ : ℝ) {z : ℂ} (hz : z ∈ σ.domOne)
    (hν : ContDiffAt ℝ ∞ ν z) : ContDiffAt ℝ ∞ (σ.cornerInfW ν Y₁ Y₂) z := by
  have hR : ContDiffAt ℝ ∞ (outerProfile σ.constK Y₁ Y₂) z.im := by
    have h := (contDiff_outerReparam σ.constK Y₁ Y₂).contDiffAt
      (Ioi_mem_nhds (show (-1 : ℝ) < z.im by linarith [hz.1]))
    exact contDiffAt_const.add ((contDiff_coneProfile σ.constK_pos).contDiffAt.comp _ h)
  have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => (outerProfile σ.constK Y₁ Y₂ u.im : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (hR.comp z imCLM.contDiff.contDiffAt)
  have h2 : ContDiffAt ℝ ∞ (fun u : ℂ => exp ((σ.angleInfW ν u : ℂ) * I)) z :=
    (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp z
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (σ.contDiffAt_angleInfW hz hν)).mul
        contDiffAt_const)
  exact h1.mul h2

theorem det_fderiv_cornerInfW_ne_zero {ν : ℂ → ℝ} {ν' Y₁ Y₂ : ℝ} (hY₁ : 0 ≤ Y₁) (hY : Y₁ < Y₂)
    (hY₂ : Y₂ < Real.sqrt σ.constK) (hK : Real.sqrt σ.constK ≤ 1 / 2) {z : ℂ}
    (hz : z ∈ σ.domOne) (hνc : ContDiffAt ℝ ∞ ν z)
    (hν : HasDerivAt (fun t : ℝ => ν (z + t)) ν' 0) (hν' : 0 ≤ ν') (h0 : 0 ≤ ν z)
    (h1 : ν z ≤ 1) : (fderiv ℝ (σ.cornerInfW ν Y₁ Y₂) z).det ≠ 0 := by
  obtain ⟨S', hS', hSd⟩ := exists_hasDerivAt_outerProfile σ.constK_pos hK hY₁ hY hY₂ hz.1
  obtain ⟨a, ha, had⟩ := σ.exists_hasDerivAt_angleInfW hz hν hν' h0 h1
  have hΘd := (σ.contDiffAt_angleInfW hz hνc).differentiableAt (by simp)
  have hρd : DifferentiableAt ℝ (fun u : ℂ => u.im) z := imCLM.differentiableAt
  have hγ : HasDerivAt (fun t : ℝ => z + t) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
  have hργ : ∀ᶠ t : ℝ in 𝓝 0, (z + t).im = z.im := Eventually.of_forall fun t => by simp
  have hρN : HasDerivAt (fun t : ℝ => (z + t * I).im) 1 0 := by
    have : (fun t : ℝ => (z + t * I).im) = fun t => z.im + t := by
      funext t
      simp
    rw [this]
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add z.im
  have hΘN' : HasDerivAt (fun t : ℝ => σ.angleInfW ν (z + t * I))
      (fderiv ℝ (σ.angleInfW ν) z I) 0 := by
    have hl : HasDerivAt (fun t : ℝ => z + (t : ℂ) * I) I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).const_add z
    have hF' : HasFDerivAt (σ.angleInfW ν) (fderiv ℝ (σ.angleInfW ν) z)
        (z + ((0 : ℝ) : ℂ) * I) := by simpa using hΘd.hasFDerivAt
    exact hF'.comp_hasDerivAt 0 hl
  have hfun : (fun u => (0 : ℂ) + ((outerProfile σ.constK Y₁ Y₂ u.im : ℝ) : ℂ) *
      exp ((σ.angleInfW ν u : ℂ) * I)) = σ.cornerInfW ν Y₁ Y₂ := by
    funext u
    simp [cornerInfW]
  have hprod_pos : 0 < outerProfile σ.constK Y₁ Y₂ z.im * S' * a * 1 := by
    have := two_lt_outerProfile σ.constK_pos hK (by linarith) hY₂ (Y₁ := Y₁) hz.1
    positivity
  have hdet := DifferentialGeometry.Analysis.det_fderiv_polar_ne_zero (c := 0)
    (S := outerProfile σ.constK Y₁ Y₂) (ρ := fun u : ℂ => u.im)
    (Θ := σ.angleInfW ν) (V := 1) (N := I) hSd hρd hΘd hγ (by simp) hργ had hρN hΘN'
    (ne_of_gt hprod_pos)
  rwa [hfun] at hdet

theorem cornerInfW_eq_bridgeZero {ν : ℂ → ℝ} {Y₁ Y₂ : ℝ} (hY : Y₁ < Y₂) {z : ℂ}
    (hz : 0 < z.im) (hν : ν z = 0) (hy : z.im ≤ Y₁) : σ.cornerInfW ν Y₁ Y₂ z = σ.bridgeZero z := by
  rw [cornerInfW, angleInfW, hν, outerProfile_of_le hY hy, σ.bridgeZero_polar hz]
  simp

theorem cornerInfW_eq_bridgeOne {ν : ℂ → ℝ} {Y₁ Y₂ : ℝ} (hY : Y₁ < Y₂) {z : ℂ}
    (hz : z ∈ σ.domOne) (hν : ν z = 1) (hy : z.im ≤ Y₁) :
    σ.cornerInfW ν Y₁ Y₂ z = σ.bridgeOne z := by
  rw [cornerInfW, angleInfW, hν, outerProfile_of_le hY hy, σ.bridgeOne_polar hz]
  simp

theorem cornerInfW_refl_zero {ν : ℂ → ℝ} (Y₁ Y₂ : ℝ) {z : ℂ} (hν : ν z = 0)
    (hν' : ν (σ.refl 0 z) = 0) :
    σ.cornerInfW ν Y₁ Y₂ (σ.refl 0 z) = conj (σ.cornerInfW ν Y₁ Y₂ z) := by
  have e2 : (σ.refl 0 z).im = z.im := by simp [ConeShape.refl]
  rw [cornerInfW, cornerInfW, angleInfW, angleInfW, e2, hν, hν', angleZeroInf_refl_zero]
  simp only [sub_zero, one_mul, zero_mul, add_zero, map_mul, Complex.conj_ofReal]
  rw [← Complex.exp_conj]
  congr 2
  simp

theorem cornerInfW_refl_one {ν : ℂ → ℝ} (Y₁ Y₂ : ℝ) {z : ℂ} (hν : ν z = 1)
    (hν' : ν (σ.refl 1 z) = 1) :
    σ.cornerInfW ν Y₁ Y₂ (σ.refl 1 z) = conj (σ.cornerInfW ν Y₁ Y₂ z) := by
  rw [cornerInfW, cornerInfW, angleInfW, angleInfW, σ.refl_one_im, hν, hν', angleOneInf_refl_one]
  simp only [sub_self, zero_mul, zero_add, one_mul, map_mul, Complex.conj_ofReal]
  rw [Complex.exp_two_pi_sub_mul_I]

theorem blendWeight_nonneg (z : ℂ) : 0 ≤ σ.blendWeight z := (timeCutoff_mem_Icc _ _ _).1

theorem blendWeight_le_one (z : ℂ) : σ.blendWeight z ≤ 1 := (timeCutoff_mem_Icc _ _ _).2

theorem blendWeight_eq_zero {z : ℂ} (h : σ.blendFn z ≤ -1 / 2) : σ.blendWeight z = 0 :=
  timeCutoff_eq_zero_of_le (by norm_num) h

theorem blendWeight_eq_one {z : ℂ} (h : 1 / 2 ≤ σ.blendFn z) : σ.blendWeight z = 1 :=
  timeCutoff_eq_one_of_le (by norm_num) h

theorem exists_hasDerivAt_etaTwo_nonneg {z : ℂ} (hz : 0 < z.im)
    (h2 : σ.θ₂ ≠ 0 → z ≠ σ.vertexTwo) (hx : 0 ≤ z.re) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun t : ℝ => σ.etaTwo (z + t)) d 0 := by
  by_cases hθ : σ.θ₂ = 0
  · refine ⟨2 * z.re / z.im, by positivity, ?_⟩
    have := Geometry.Hyperbolic.hasDerivAt_cuspZeroHeight_horizontal z
    simpa [etaTwo, hθ] using this
  · have hθ' : 0 < σ.θ₂ := lt_of_le_of_ne σ.θ₂_nonneg (Ne.symm hθ)
    obtain ⟨d, hd, hdd⟩ := DifferentialGeometry.Geometry.Hyperbolic.exists_hasDerivAt_coneHeight_horizontal_nonneg (σ.vertexTwo_im_pos hθ') hz
      (h2 hθ) (by rw [vertexTwo_re]; exact hx)
    exact ⟨d, hd, by simpa [etaTwo, hθ] using hdd⟩

theorem exists_hasDerivAt_blendFn {z : ℂ} (hz : 0 < z.im) (h1 : z ≠ σ.vertexOne)
    (h2 : σ.θ₂ ≠ 0 → z ≠ σ.vertexTwo) (hx0 : 0 ≤ z.re) (hxW : z.re ≤ σ.width) :
    ∃ D : ℝ, 0 < D ∧ HasDerivAt (fun t : ℝ => σ.blendFn (z + t)) D 0 := by
  obtain ⟨d₁, hd₁, h₁⟩ := DifferentialGeometry.Geometry.Hyperbolic.exists_hasDerivAt_coneHeight_horizontal_nonpos σ.vertexOne_im_pos hz h1
    (by rw [vertexOne_re]; exact hxW)
  obtain ⟨d₂, hd₂, h₂⟩ := σ.exists_hasDerivAt_etaTwo_nonneg hz h2 hx0
  have e1 := Geometry.Hyperbolic.coneHeight_pos σ.vertexOne_im_pos hz
  have e2 := σ.etaTwo_pos hz
  have hW := σ.width_pos
  have hlin : HasDerivAt (fun t : ℝ => 2 * (z + t).re / σ.width - 1) (2 / σ.width) 0 := by
    have : (fun t : ℝ => 2 * (z + t).re / σ.width - 1) =
        fun t => 2 / σ.width * t + (2 * z.re / σ.width - 1) := by
      funext t
      simp
      ring
    rw [this]
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 / σ.width)).add_const
      (2 * z.re / σ.width - 1)
  have hne : σ.etaTwo (z + ((0 : ℝ) : ℂ)) + Geometry.Hyperbolic.coneHeight σ.vertexOne (z + ((0 : ℝ) : ℂ)) ≠ 0 := by
    simp only [ofReal_zero, add_zero]
    linarith
  have hq := ((h₂.sub h₁).div (h₂.add h₁) hne).const_mul 42
  have h := hlin.add hq
  have h' : HasDerivAt (fun t : ℝ => σ.blendFn (z + t)) (2 / σ.width + 42 *
      (((d₂ - d₁) * (σ.etaTwo z + Geometry.Hyperbolic.coneHeight σ.vertexOne z) -
        (σ.etaTwo z - Geometry.Hyperbolic.coneHeight σ.vertexOne z) * (d₂ + d₁)) /
        (σ.etaTwo z + Geometry.Hyperbolic.coneHeight σ.vertexOne z) ^ 2)) 0 := by
    convert h using 1
    · funext t
      simp only [blendFn, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
      ring
    · simp
  refine ⟨_, ?_, h'⟩
  have hnum : 0 ≤ (d₂ - d₁) * (σ.etaTwo z + Geometry.Hyperbolic.coneHeight σ.vertexOne z) -
      (σ.etaTwo z - Geometry.Hyperbolic.coneHeight σ.vertexOne z) * (d₂ + d₁) := by
    nlinarith [mul_nonneg e1.le hd₂, mul_nonneg e2.le (neg_nonneg.2 hd₁)]
  have : 0 ≤ 42 * (((d₂ - d₁) * (σ.etaTwo z + Geometry.Hyperbolic.coneHeight σ.vertexOne z) -
      (σ.etaTwo z - Geometry.Hyperbolic.coneHeight σ.vertexOne z) * (d₂ + d₁)) /
      (σ.etaTwo z + Geometry.Hyperbolic.coneHeight σ.vertexOne z) ^ 2) := by positivity
  have : 0 < 2 / σ.width := by positivity
  linarith

theorem exists_hasDerivAt_blendWeight {z : ℂ} (hz : 0 < z.im) (h1 : z ≠ σ.vertexOne)
    (h2 : σ.θ₂ ≠ 0 → z ≠ σ.vertexTwo) (hx0 : 0 ≤ z.re) (hxW : z.re ≤ σ.width) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun t : ℝ => σ.blendWeight (z + t)) d 0 := by
  obtain ⟨D, hD, hDd⟩ := σ.exists_hasDerivAt_blendFn hz h1 h2 hx0 hxW
  have hs := Analysis.Parabolic.Energy.hasDerivAt_timeCutoff_deriv (-1 / 2) (1 / 2) (σ.blendFn z)
  have hc := hs.comp_of_eq (0 : ℝ) hDd (by simp)
  have hn : 0 ≤ deriv (Analysis.Parabolic.Energy.timeCutoff (-1 / 2) (1 / 2)) (σ.blendFn z) :=
    Analysis.Parabolic.Energy.deriv_timeCutoff_nonneg (a := -1 / 2) (b := 1 / 2) (by norm_num) _
  exact ⟨_, mul_nonneg hn hD.le, hc⟩



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeShape
