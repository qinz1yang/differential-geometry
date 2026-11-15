module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Data.Int.Star
public import DifferentialGeometry.Geometry.Thurston.Models.HyperbolicProduct
public import DifferentialGeometry.Geometry.Thurston.Models.CoordinateMetrics

@[expose] public section

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry UpperHalfPlane Matrix
open scoped Manifold ContDiff MatrixGroups UpperHalfPlane

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

def logPoint (p : ModelCoordinates) : ℍ :=
  ⟨(p 0 : ℂ) + (Real.exp (p 1) : ℂ) * Complex.I, by simp [-Complex.ofReal_exp, Real.exp_pos]⟩

@[simp] theorem logPoint_re (p : ModelCoordinates) : (logPoint p).re = p 0 := by
  have hcoe : (logPoint p : ℂ) = (p 0 : ℂ) + (Real.exp (p 1) : ℂ) * Complex.I :=
    UpperHalfPlane.coe_mk _ _
  rw [← coe_re, hcoe]
  simp

@[simp] theorem logPoint_im (p : ModelCoordinates) : (logPoint p).im = Real.exp (p 1) := by
  have hcoe : (logPoint p : ℂ) = (p 0 : ℂ) + (Real.exp (p 1) : ℂ) * Complex.I :=
    UpperHalfPlane.coe_mk _ _
  rw [← coe_im, hcoe]
  simp [-Complex.ofReal_exp]

def logCoords (z : ℍ) (t : ℝ) : ModelCoordinates :=
  !₂[z.re, Real.log z.im, t]

@[simp] theorem logCoords_zero (z : ℍ) (t : ℝ) : logCoords z t 0 = z.re := by
  simp [logCoords]

@[simp] theorem logCoords_one (z : ℍ) (t : ℝ) : logCoords z t 1 = Real.log z.im := by
  simp [logCoords]

@[simp] theorem logCoords_two (z : ℍ) (t : ℝ) : logCoords z t 2 = t := by
  simp [logCoords]

@[simp] theorem logPoint_logCoords (z : ℍ) (t : ℝ) : logPoint (logCoords z t) = z :=
  ext_re_im (by simp) (by simp [Real.exp_log z.im_pos])

@[simp] theorem logCoords_logPoint (p : ModelCoordinates) : logCoords (logPoint p) (p 2) = p := by
  ext i
  fin_cases i <;> simp

def mobiusLogMap (g : GL (Fin 2) ℝ) (t : ℝ) (p : ModelCoordinates) : ModelCoordinates :=
  logCoords (g • logPoint p) (p 2 + t)

theorem mobiusLogMap_mobiusLogMap (g h : GL (Fin 2) ℝ) (s t : ℝ) (p : ModelCoordinates) :
    mobiusLogMap g s (mobiusLogMap h t p) = mobiusLogMap (g * h) (t + s) p := by
  simp only [mobiusLogMap, logPoint_logCoords, logCoords_two, mul_smul, add_assoc]

theorem mobiusLogMap_one (p : ModelCoordinates) : mobiusLogMap 1 0 p = p := by
  simp [mobiusLogMap]

theorem contDiff_coe_logPoint :
    ContDiff ℝ ∞ (fun p : ModelCoordinates => (logPoint p : ℂ)) := by
  have hc (j : Fin 3) : ContDiff ℝ ∞ (fun q : ModelCoordinates => q j) := (DifferentialGeometry.Geometry.CoordinateMetrics.coord j).contDiff
  have hof : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  exact (hof.comp (hc 0)).add ((hof.comp (hc 1).exp).mul contDiff_const)

theorem continuous_logPoint : Continuous logPoint :=
  isEmbedding_coe.continuous_iff.mpr contDiff_coe_logPoint.continuous

theorem contDiff_mobiusLogMap {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (t : ℝ) :
    ContDiff ℝ ∞ (mobiusLogMap g t) := by
  have hc (j : Fin 3) : ContDiff ℝ ∞ (fun q : ModelCoordinates => q j) := (DifferentialGeometry.Geometry.CoordinateMetrics.coord j).contDiff
  have hw := contDiff_coe_logPoint
  have hfun : (fun p : ModelCoordinates => ((g • logPoint p : ℍ) : ℂ)) =
      fun p => num g (logPoint p) * (denom g (logPoint p))⁻¹ := by
    funext p
    rw [coe_smul_of_det_pos hg, div_eq_mul_inv]
  have hM : ContDiff ℝ ∞ (fun p : ModelCoordinates => ((g • logPoint p : ℍ) : ℂ)) := by
    rw [hfun]
    exact ((contDiff_const.mul hw).add contDiff_const).mul
      (((contDiff_const.mul hw).add contDiff_const).inv fun p => denom_ne_zero g (logPoint p))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · change ContDiff ℝ ∞ (fun p : ModelCoordinates => (g • logPoint p).re)
    have h := Complex.reCLM.contDiff.comp hM
    simp only [Function.comp_def, Complex.reCLM_apply, coe_re] at h
    exact h
  · change ContDiff ℝ ∞ (fun p : ModelCoordinates => Real.log (g • logPoint p).im)
    have h := Complex.imCLM.contDiff.comp hM
    simp only [Function.comp_def, Complex.imCLM_apply, coe_im] at h
    exact h.log fun p => (g • logPoint p).im_pos.ne'
  · change ContDiff ℝ ∞ (fun p : ModelCoordinates => p 2 + t)
    exact (hc 2).add contDiff_const

def logPointDeriv (q : ModelCoordinates) : ModelCoordinates →L[ℝ] ℂ :=
  Complex.ofRealCLM ∘L DifferentialGeometry.Geometry.CoordinateMetrics.coord 0 + Complex.I • (Complex.ofRealCLM ∘L (Real.exp (q 1) • DifferentialGeometry.Geometry.CoordinateMetrics.coord 1))

theorem logPointDeriv_apply (q v : ModelCoordinates) :
    logPointDeriv q v = (v 0 : ℂ) + ((Real.exp (q 1) * v 1 : ℝ) : ℂ) * Complex.I := by
  simp only [logPointDeriv, _root_.add_apply, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, Complex.ofRealCLM_apply, PiLp.proj_apply, smul_eq_mul,
    Complex.ofReal_mul]
  ring

theorem hasFDerivAt_logPoint (q : ModelCoordinates) :
    HasFDerivAt (fun p : ModelCoordinates => (logPoint p : ℂ)) (logPointDeriv q) q := by
  have h0 : HasFDerivAt (fun p : ModelCoordinates => ((p 0 : ℝ) : ℂ))
      (Complex.ofRealCLM ∘L DifferentialGeometry.Geometry.CoordinateMetrics.coord 0) q :=
    Complex.ofRealCLM.hasFDerivAt.comp q (DifferentialGeometry.Geometry.CoordinateMetrics.coord 0).hasFDerivAt
  have h1 : HasFDerivAt (fun p : ModelCoordinates => ((Real.exp (p 1) : ℝ) : ℂ))
      (Complex.ofRealCLM ∘L (Real.exp (q 1) • DifferentialGeometry.Geometry.CoordinateMetrics.coord 1)) q :=
    Complex.ofRealCLM.hasFDerivAt.comp q (DifferentialGeometry.Geometry.CoordinateMetrics.coord 1).hasFDerivAt.exp
  have hfun : (fun p : ModelCoordinates => (logPoint p : ℂ)) =
      fun p => ((p 0 : ℝ) : ℂ) + Complex.I * ((Real.exp (p 1) : ℝ) : ℂ) :=
    funext fun p => by
      rw [show (logPoint p : ℂ) = (p 0 : ℂ) + (Real.exp (p 1) : ℂ) * Complex.I from
        UpperHalfPlane.coe_mk _ _, mul_comm]
  rw [hfun]
  exact h0.add (h1.const_mul Complex.I)

theorem logPointDeriv_mobiusLogMap {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (t : ℝ)
    (p v : ModelCoordinates) :
    logPointDeriv (mobiusLogMap g t p) (fderiv ℝ (mobiusLogMap g t) p v) =
      ((g.det.val : ℂ) / denom g (logPoint p) ^ 2) * logPointDeriv p v := by
  have hd : DifferentiableAt ℝ (mobiusLogMap g t) p :=
    (contDiff_mobiusLogMap hg t).differentiable (by decide) p
  have h1 := (hasFDerivAt_logPoint (mobiusLogMap g t p)).comp p hd.hasFDerivAt
  have h2 := (hasStrictFDerivAt_smul g (logPoint p)).hasFDerivAt.comp p (hasFDerivAt_logPoint p)
  have h2' : HasFDerivAt ((fun q : ModelCoordinates => (logPoint q : ℂ)) ∘ mobiusLogMap g t)
      ((smulFDeriv g (logPoint p)).comp (logPointDeriv p)) p :=
    h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
      simp [mobiusLogMap, ofComplex_apply])
  have h := congrArg (fun L : ModelCoordinates →L[ℝ] ℂ => L v) (h1.unique h2')
  simp only [ContinuousLinearMap.comp_apply] at h
  have hg' : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rwa [← Matrix.GeneralLinearGroup.val_det_apply]
  rw [h]
  simp [smulFDeriv, σ, hg']
  ring

theorem fderiv_mobiusLogMap_two {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (t : ℝ)
    (p v : ModelCoordinates) : fderiv ℝ (mobiusLogMap g t) p v 2 = v 2 := by
  have hd : DifferentiableAt ℝ (mobiusLogMap g t) p :=
    (contDiff_mobiusLogMap hg t).differentiable (by decide) p
  have h := (DifferentialGeometry.Geometry.CoordinateMetrics.coord 2).hasFDerivAt.comp p hd.hasFDerivAt
  have hfun : (DifferentialGeometry.Geometry.CoordinateMetrics.coord 2 ∘ mobiusLogMap g t) = fun q : ModelCoordinates => q 2 + t :=
    funext fun q => by simp [mobiusLogMap]
  rw [hfun] at h
  have h' : HasFDerivAt (fun q : ModelCoordinates => q 2 + t) (DifferentialGeometry.Geometry.CoordinateMetrics.coord 2) p :=
    (DifferentialGeometry.Geometry.CoordinateMetrics.coord 2).hasFDerivAt.add_const t
  have := congrArg (fun L : ModelCoordinates →L[ℝ] ℝ => L v) (h.unique h')
  simpa using this

private theorem inner_algebra {α β s E δ N v0 v1 w0 w1 a0 a1 b0 b1 : ℝ} (hs : 0 < s)
    (hδ : 0 < δ) (hN : 0 < N) (hE : E = δ * s / N) (hA : α ^ 2 + β ^ 2 = δ ^ 2 / N ^ 2)
    (ha0 : a0 = α * v0 - β * (s * v1)) (ha1 : E * a1 = β * v0 + α * (s * v1))
    (hb0 : b0 = α * w0 - β * (s * w1)) (hb1 : E * b1 = β * w0 + α * (s * w1)) :
    E⁻¹ * a0 * (E⁻¹ * b0) + a1 * b1 = s⁻¹ * v0 * (s⁻¹ * w0) + v1 * w1 := by
  have hE0 : E ≠ 0 := by rw [hE]; positivity
  have h1 : E⁻¹ * a0 * (E⁻¹ * b0) + a1 * b1 = (a0 * b0 + (E * a1) * (E * b1)) / E ^ 2 := by
    field_simp
  have h2 : a0 * b0 + (E * a1) * (E * b1) =
      (α ^ 2 + β ^ 2) * (v0 * w0 + s ^ 2 * (v1 * w1)) := by
    rw [ha0, ha1, hb0, hb1]
    ring
  rw [h1, h2, hA, hE]
  field_simp

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry
open DifferentialGeometry.Topology.ThreeManifold.Seifert

private theorem mobiusLogMap_fderiv_inner {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (t : ℝ)
    (p v w : ModelCoordinates) :
    coordinateInner .hyperbolicProduct (mobiusLogMap g t p) (fderiv ℝ (mobiusLogMap g t) p v)
      (fderiv ℝ (mobiusLogMap g t) p w) = coordinateInner .hyperbolicProduct p v w := by
  have hv := logPointDeriv_mobiusLogMap hg t p v
  have hw := logPointDeriv_mobiusLogMap hg t p w
  set A : ℂ := (g.det.val : ℂ) / denom g (logPoint p) ^ 2 with hAdef
  rw [logPointDeriv_apply, logPointDeriv_apply] at hv hw
  have hv0 := congrArg Complex.re hv
  have hv1 := congrArg Complex.im hv
  have hw0 := congrArg Complex.re hw
  have hw1 := congrArg Complex.im hw
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at hv0 hv1 hw0 hw1
  have hN : 0 < Complex.normSq (denom g (logPoint p)) :=
    normSq_denom_pos g (by simp [(Real.exp_pos (p 1)).ne'])
  have hE : Real.exp (mobiusLogMap g t p 1) =
      g.det.val * Real.exp (p 1) / Complex.normSq (denom g (logPoint p)) := by
    rw [show mobiusLogMap g t p 1 = Real.log (g • logPoint p).im by simp [mobiusLogMap],
      Real.exp_log (g • logPoint p).im_pos, im_smul_eq_div_normSq, abs_of_pos hg, logPoint_im]
  have hA : A.re ^ 2 + A.im ^ 2 = g.det.val ^ 2 / Complex.normSq (denom g (logPoint p)) ^ 2 := by
    calc A.re ^ 2 + A.im ^ 2 = Complex.normSq A := by rw [Complex.normSq_apply]; ring
      _ = _ := by rw [hAdef, map_div₀, map_pow, Complex.normSq_ofReal]; ring
  have hv2 := fderiv_mobiusLogMap_two hg t p v
  have hw2 := fderiv_mobiusLogMap_two hg t p w
  have key := inner_algebra (Real.exp_pos (p 1)) hg hN hE hA
    (a0 := fderiv ℝ (mobiusLogMap g t) p v 0)
    (a1 := fderiv ℝ (mobiusLogMap g t) p v 1) (b0 := fderiv ℝ (mobiusLogMap g t) p w 0)
    (b1 := fderiv ℝ (mobiusLogMap g t) p w 1) (v0 := v 0) (v1 := v 1) (w0 := w 0) (w1 := w 1)
    (by linear_combination hv0) (by linear_combination hv1) (by linear_combination hw0)
    (by linear_combination hw1)
  simp only [coordinateInner, coordinateCoframe, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.exp_neg]
  rw [hv2, hw2]
  linear_combination key

theorem mobiusLogMap_isometry {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (t : ℝ)
    (p : ModelCoordinates) (v w : TangentSpace (𝓡 3) p) :
    (coordinateModelMetric .hyperbolicProduct).inner (mobiusLogMap g t p)
      (mfderiv (𝓡 3) (𝓡 3) (mobiusLogMap g t) p v)
      (mfderiv (𝓡 3) (𝓡 3) (mobiusLogMap g t) p w) =
      (coordinateModelMetric .hyperbolicProduct).inner p v w := by
  rw [mfderiv_eq_fderiv]
  change (coordinateModelMetric .hyperbolicProduct).inner (mobiusLogMap g t p)
    (fderiv ℝ (mobiusLogMap g t) p (show ModelCoordinates from v))
    (fderiv ℝ (mobiusLogMap g t) p (show ModelCoordinates from w)) =
    (coordinateModelMetric .hyperbolicProduct).inner p v w
  exact (coordinateModelMetric_inner _ _ _ _).trans
    ((mobiusLogMap_fderiv_inner hg t p (show ModelCoordinates from v)
      (show ModelCoordinates from w)).trans (coordinateModelMetric_inner _ p v w).symm)

end DifferentialGeometry.Geometry.Hyperbolic
