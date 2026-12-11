module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Topology.MetricSpace.HolderNorm
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.Lp
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Potential
public import DifferentialGeometry.Topology.Compactness.Product
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

noncomputable section

open Complex MeasureTheory Real Set
open scoped ContDiff Convolution FourierTransform LineDeriv RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

def spaceDir (v : V) : WithLp 2 (ℝ × V) :=
  WithLp.toLp 2 (0, v)

private noncomputable def sourceSch (f : ℝ × V → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    SchwartzMap (WithLp 2 (ℝ × V)) ℂ := by
  let g : WithLp 2 (ℝ × V) → ℂ := fun z => (f (WithLp.ofLp z) : ℂ)
  have hg_smooth : ContDiff ℝ ∞ g := by
    exact Complex.ofRealCLM.contDiff.comp
      (hf.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).contDiff)
  have hg_compact : HasCompactSupport g := by
    have hraw : HasCompactSupport (fun z : WithLp 2 (ℝ × V) =>
        f (WithLp.ofLp z)) := by
      have hcomp := hfc.comp_homeomorph (WithLp.homeomorphProd 2 ℝ V)
      have heq : f ∘ (WithLp.homeomorphProd 2 ℝ V) =
          fun z : WithLp 2 (ℝ × V) => f (WithLp.ofLp z) := by
        funext z
        rfl
      rw [heq] at hcomp
      exact hcomp
    have hcomp := hraw.comp_left (map_zero Complex.ofRealCLM)
    have heq : Complex.ofRealCLM ∘ (fun z : WithLp 2 (ℝ × V) => f (WithLp.ofLp z)) =
        g := by
      funext z
      rfl
    rw [heq] at hcomp
    exact hcomp
  exact hg_compact.toSchwartzMap hg_smooth

private noncomputable def sourceD2Sch (v w : V) (f : ℝ × V → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    SchwartzMap (WithLp 2 (ℝ × V)) ℂ :=
  ∂_{spaceDir v} (∂_{spaceDir w} (sourceSch f hf hfc))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
private theorem sourceD2_apply (v w : V) (f : ℝ × V → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (s : ℝ) (y : V) :
    sourceD2Sch v w f hf hfc (WithLp.toLp 2 (s, y)) =
      ((fderiv ℝ (fun z : V =>
        fderiv ℝ (fun q : V => f (s, q)) z w) y v : ℝ) : ℂ) := by
  rw [sourceD2Sch, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hinner : (∂_{spaceDir w} (sourceSch f hf hfc) :
      SchwartzMap (WithLp 2 (ℝ × V)) ℂ) = fun x =>
        fderiv ℝ (sourceSch f hf hfc) x (spaceDir w) := by
    funext x
    exact SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
  rw [hinner]
  let x : WithLp 2 (ℝ × V) := WithLp.toLp 2 (s, y)
  let mW : Fin 2 → WithLp 2 (ℝ × V) := ![spaceDir v, spaceDir w]
  let slice : V → ℝ := fun q => f (s, q)
  let mV : Fin 2 → V := ![v, w]
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have h1inf : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
    rw [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num]
    decide
  have hsrcD : DifferentiableAt ℝ (fderiv ℝ (sourceSch f hf hfc)) x :=
    ((((sourceSch f hf hfc).smooth 2).fderiv_right
      (m := (1 : WithTop ℕ∞)) h12).differentiable (by norm_num)) x
  have hsliceS : ContDiff ℝ ∞ slice := by
    exact hf.comp (contDiff_const.prodMk contDiff_id)
  have hsliceD : DifferentiableAt ℝ (fderiv ℝ slice) y :=
    ((hsliceS.fderiv_right (m := (1 : WithTop ℕ∞)) h1inf).differentiable
      (by norm_num)) y
  have hleft :
      fderiv ℝ (fun z => fderiv ℝ (sourceSch f hf hfc) z (spaceDir w)) x
          (spaceDir v) =
        iteratedFDeriv ℝ 2 (sourceSch f hf hfc) x mW := by
    rw [fderiv_clm_apply hsrcD (differentiableAt_const (spaceDir w))]
    simp [ContinuousLinearMap.flip_apply, iteratedFDeriv_two_apply, mW]
  have hright :
      fderiv ℝ (fun z => fderiv ℝ slice z w) y v =
        iteratedFDeriv ℝ 2 slice y mV := by
    rw [fderiv_clm_apply hsliceD (differentiableAt_const w)]
    simp [ContinuousLinearMap.flip_apply, iteratedFDeriv_two_apply, mV]
  change fderiv ℝ (fun z => fderiv ℝ (sourceSch f hf hfc) z (spaceDir w)) x
      (spaceDir v) = (fderiv ℝ (fun z => fderiv ℝ slice z w) y v : ℂ)
  rw [hleft, hright]
  let P : WithLp 2 (ℝ × V) ≃L[ℝ] ℝ × V :=
    WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V
  have hsrcfun : (sourceSch f hf hfc : WithLp 2 (ℝ × V) → ℂ) =
      Complex.ofRealCLM ∘ (f ∘ P.toContinuousLinearMap) := by
    rfl
  have hfp : ContDiff ℝ ∞ (f ∘ P.toContinuousLinearMap) :=
    hf.comp P.toContinuousLinearMap.contDiff
  have hout := Complex.ofRealCLM.iteratedFDeriv_comp_left
    (x := x) hfp.contDiffAt (i := 2)
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have hin := P.toContinuousLinearMap.iteratedFDeriv_comp_right hf x
    (i := 2) (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  rw [hsrcfun, hout, hin]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let J : V →L[ℝ] ℝ × V := ContinuousLinearMap.inr ℝ ℝ V
  let shift : ℝ × V → ℝ := fun p => f (p + (s, 0))
  have hshift : ContDiff ℝ ∞ shift := by
    exact hf.comp (by fun_prop)
  have hslicefun : slice = shift ∘ J := by
    funext z
    simp [slice, shift, J]
  have hJ := J.iteratedFDeriv_comp_right hshift y (i := 2)
    (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  rw [hslicefun, hJ]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change ofRealCLM ((iteratedFDeriv ℝ 2 f (P x)) fun i => P (mW i)) =
    ((iteratedFDeriv ℝ 2 (fun p : ℝ × V => f (p + (s, 0))) (J y))
      fun i => J (mV i) : ℂ)
  rw [iteratedFDeriv_comp_add_right]
  simp only [ofRealCLM_apply, ofReal_inj]
  suffices h :
    ((iteratedFDeriv ℝ 2 f (s, y))
      fun i => (![WithLp.toLp 2 (0, v), WithLp.toLp 2 (0, w)] i).ofLp) =
        (iteratedFDeriv ℝ 2 f (s, y)) fun i => (0, ![v, w] i)
    by simpa [x, mW, mV, P, J, spaceDir] using h
  congr 1
  funext i
  fin_cases i <;> rfl

omit [Nontrivial V] in
private theorem sourceD2_fourier (v w : V) (f : ℝ × V → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (q : WithLp 2 (ℝ × V)) :
    𝓕 (sourceD2Sch v w f hf hfc) q =
      -(((4 * π ^ 2 * inner ℝ v q.snd * inner ℝ w q.snd : ℝ) : ℂ)) *
        𝓕 (sourceSch f hf hfc) q := by
  rw [sourceD2Sch, SchwartzMap.fourier_lineDerivOp_eq,
    SchwartzMap.fourier_lineDerivOp_eq]
  have hv : (fun x : WithLp 2 (ℝ × V) =>
      inner ℝ x (spaceDir v)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (spaceDir v)).hasTemperateGrowth
  have hw : (fun x : WithLp 2 (ℝ × V) =>
      inner ℝ x (spaceDir w)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (spaceDir w)).hasTemperateGrowth
  rw [← SchwartzMap.smulLeftCLM_ofReal ℂ hv,
    ← SchwartzMap.smulLeftCLM_ofReal ℂ hw]
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    smul_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp only [smul_eq_mul]
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [spaceDir, WithLp.ofLp_toLp, inner_zero_right, zero_add,
    real_inner_comm, WithLp.ofLp_snd]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring_nf
  rw [neg_inj]
  simp [mul_assoc, mul_left_comm, mul_comm]

omit [Nontrivial V] in
private theorem fourier_convergence_l1
    {g h : WithLp 2 (ℝ × V) → ℂ}
    (hg : Integrable g) (hh : Integrable h)
    (q : WithLp 2 (ℝ × V)) :
    𝓕 (g ⋆[ContinuousLinearMap.mul ℂ ℂ] h) q =
      𝓕 g q * 𝓕 h q := by
  let tg : WithLp 2 (ℝ × V) → ℂ := fun x =>
    𝐞 (-inner ℝ x q) • g x
  let th : WithLp 2 (ℝ × V) → ℂ := fun x =>
    𝐞 (-inner ℝ x q) • h x
  have htg : Integrable tg := by
    simpa only [tg] using
      (Real.fourierIntegral_convergent_iff (f := g) q).2 hg
  have hth : Integrable th := by
    simpa only [th] using
      (Real.fourierIntegral_convergent_iff (f := h) q).2 hh
  have hpoint (x : WithLp 2 (ℝ × V)) :
      (tg ⋆[ContinuousLinearMap.mul ℂ ℂ] th) x =
        𝐞 (-inner ℝ x q) •
          (g ⋆[ContinuousLinearMap.mul ℂ ℂ] h) x := by
    rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def,
      Circle.smul_def, ← MeasureTheory.integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [tg, th, ContinuousLinearMap.mul_apply']
    rw [smul_mul_smul, ← AddChar.map_add_eq_mul, Circle.smul_def]
    congr 1
    rw [inner_sub_left]
    ring_nf
  calc
    𝓕 (g ⋆[ContinuousLinearMap.mul ℂ ℂ] h) q =
        ∫ x, 𝐞 (-inner ℝ x q) •
          (g ⋆[ContinuousLinearMap.mul ℂ ℂ] h) x :=
      Real.fourier_eq _ _
    _ = ∫ x, (tg ⋆[ContinuousLinearMap.mul ℂ ℂ] th) x := by
      exact integral_congr_ae
        (Filter.Eventually.of_forall fun x => (hpoint x).symm)
    _ = ContinuousLinearMap.mul ℂ ℂ (∫ x, tg x) (∫ x, th x) :=
      MeasureTheory.integral_convolution
        (L := ContinuousLinearMap.mul ℂ ℂ)
        (μ := volume) (ν := volume) htg hth
    _ = 𝓕 g q * 𝓕 h q := by
      simp only [ContinuousLinearMap.mul_apply', tg, th, Real.fourier_eq]

private def dampD2Past (δ : ℝ) (v w : V) (f : ℝ × V → ℝ)
    (z : WithLp 2 (ℝ × V)) : ℂ :=
  ∫ s : ℝ, if s < z.fst then
    Complex.exp (((-δ * (z.fst - s) : ℝ) : ℂ)) *
      ∫ y : V,
        ((heatD2 (z.fst - s) v w (z.snd - y) * f (s, y) : ℝ) : ℂ)
  else 0

end DifferentialGeometry.Analysis.Parabolic.Euclidean

noncomputable section

open MeasureTheory SchwartzMap
open scoped FourierTransform RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Hessian

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem fourier_toLp_two (f : E → ℂ) (hf₁ : Integrable f)
    (hf₂ : MemLp f 2) (hF₂ : MemLp (𝓕 f) 2) :
    Lp.fourierTransformₗᵢ E ℂ (hf₂.toLp f) = hF₂.toLp (𝓕 f) := by
  have hinj : Function.Injective
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2) :=
    LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot
        (E := E) (F := ℂ) (μ := (volume : Measure E)) (p := 2))
  apply hinj
  change
    ((Lp.fourierTransformₗᵢ E ℂ (hf₂.toLp f) :
        Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
      ((hF₂.toLp (𝓕 f) : Lp ℂ 2 volume) : 𝓢'(E, ℂ))
  calc
    _ = 𝓕 ((hf₂.toLp f : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := by
      exact (Lp.fourier_toTemperedDistribution_eq (hf₂.toLp f)).symm
    _ = ((hF₂.toLp (𝓕 f) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := by
      ext g
      rw [TemperedDistribution.fourier_apply]
      simp only [Lp.toTemperedDistribution_apply]
      calc
        (∫ x, (𝓕 g) x • (hf₂.toLp f) x)
            = ∫ x, (𝓕 (g : E → ℂ)) x • f x := by
              apply integral_congr_ae
              filter_upwards [hf₂.coeFn_toLp] with x hx
              rw [hx, SchwartzMap.fourier_coe]
        _ = ∫ ξ, g ξ • 𝓕 f ξ := by
              change
                (∫ x, VectorFourier.fourierIntegral Real.fourierChar volume
                    (innerₗ E) (g : E → ℂ) x • f x) =
                  ∫ ξ, g ξ • VectorFourier.fourierIntegral Real.fourierChar volume
                    (innerₗ E) f ξ
              simpa only [flip_innerₗ] using
                (VectorFourier.integral_fourierIntegral_smul_eq_flip
                  (V := E) (W := E) (F := ℂ)
                  (μ := (volume : Measure E)) (ν := (volume : Measure E))
                  (e := Real.fourierChar) (L := innerₗ E)
                  Real.continuous_fourierChar
                  continuous_inner g.integrable hf₁)
        _ = ∫ ξ, g ξ • (hF₂.toLp (𝓕 f)) ξ := by
              apply integral_congr_ae
              filter_upwards [hF₂.coeFn_toLp] with ξ hξ
              rw [hξ]

end DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Hessian
end

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Nontrivial V] in
theorem slice_compact (f : ℝ × V → ℝ) (hfc : HasCompactSupport f) (s : ℝ) :
    HasCompactSupport (fun y : V ↦ f (s, y)) :=
  HasCompactSupport.comp_prodMk_right hfc s

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
private theorem heat_sub_fderiv {t : ℝ} (v x y : V) :
    fderiv ℝ (fun z : V ↦ heatKernel t (x - z)) y v =
      -heatD1 t v (x - y) := by
  have hsub : HasFDerivAt (fun z : V ↦ x - z)
      ((0 : V →L[ℝ] V) - ContinuousLinearMap.id ℝ V) y :=
    (hasFDerivAt_const (x := y) (c := x)).sub (hasFDerivAt_id y)
  have h := (heatKernel_hasFDeriv (t := t) (x - y)).comp y hsub
  have h' : HasFDerivAt (fun z : V ↦ heatKernel t (x - z))
      ((heatD1Map t (x - y)).comp
        ((0 : V →L[ℝ] V) - ContinuousLinearMap.id ℝ V)) y := by
    change HasFDerivAt (fun z : V ↦ heatKernel t (x - z))
      ((heatD1Map t (x - y)).comp
        ((0 : V →L[ℝ] V) - ContinuousLinearMap.id ℝ V)) y at h
    exact h
  rw [h'.fderiv]
  simp

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
omit [FiniteDimensional ℝ V] in
private theorem d1_sub_fderiv {t : ℝ} (v w x y : V) :
    fderiv ℝ (fun z : V ↦ heatD1 t v (x - z)) y w =
      -heatD2 t v w (x - y) := by
  have hsub : HasFDerivAt (fun z : V ↦ x - z)
      ((0 : V →L[ℝ] V) - ContinuousLinearMap.id ℝ V) y :=
    (hasFDerivAt_const (x := y) (c := x)).sub (hasFDerivAt_id y)
  have h := (heatD1_hasFDeriv (t := t) v (x - y)).comp y hsub
  have h' : HasFDerivAt (fun z : V ↦ heatD1 t v (x - z))
      ((heatD2Map t v (x - y)).comp
        ((0 : V →L[ℝ] V) - ContinuousLinearMap.id ℝ V)) y := by
    change HasFDerivAt (fun z : V ↦ heatD1 t v (x - z))
      ((heatD2Map t v (x - y)).comp
        ((0 : V →L[ℝ] V) - ContinuousLinearMap.id ℝ V)) y at h
    exact h
  rw [h'.fderiv]
  simp

omit [Nontrivial V] in
theorem heatD1_ibp {t : ℝ} (v x : V) (g : V → ℝ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ y : V, heatD1 t v (x - y) * g y =
      ∫ y : V, heatKernel t (x - y) * fderiv ℝ g y v := by
  have hK : Continuous (fun y : V ↦ heatKernel t (x - y)) := by
    unfold heatKernel baseHeat baseHeatMass heatScale
    fun_prop
  have hD1 : Continuous (fun y : V ↦ heatD1 t v (x - y)) := by
    unfold heatD1 baseD1 baseHeat baseHeatMass heatScale
    fun_prop
  have hdg : Continuous (fun y : V ↦ fderiv ℝ g y v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hf'g : Integrable
      (fun y : V ↦ fderiv ℝ g y v * heatKernel t (x - y)) :=
    (hdg.mul hK).integrable_of_hasCompactSupport
      ((hgc.fderiv_apply (𝕜 := ℝ) v).mul_right)
  have hraw : Integrable (fun y : V ↦ g y * heatD1 t v (x - y)) :=
    (hg.continuous.mul hD1).integrable_of_hasCompactSupport hgc.mul_right
  have hneg := hraw.neg
  have hfun : (-(fun y : V ↦ g y * heatD1 t v (x - y))) =
      fun y : V ↦ -(g y * heatD1 t v (x - y)) := by
    funext y
    rfl
  rw [hfun] at hneg
  have hfg' : Integrable (fun y : V ↦
      g y * fderiv ℝ (fun z : V ↦ heatKernel t (x - z)) y v) := by
    simpa only [heat_sub_fderiv (t := t) v x, mul_neg] using hneg
  have hfg : Integrable (fun y : V ↦ g y * heatKernel t (x - y)) :=
    (hg.continuous.mul hK).integrable_of_hasCompactSupport hgc.mul_right
  have hparts :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure V))
      (f := g) (g := fun y : V ↦ heatKernel t (x - y)) (v := v)
      hf'g hfg' hfg
      (fun y _ ↦ hg.differentiable (by simp) y)
      (fun y _ ↦
        ((heatKernel_hasFDeriv (x - y)).comp y
          ((hasFDerivAt_const (x := y) (c := x)).sub (hasFDerivAt_id y))).differentiableAt)
  simp only [heat_sub_fderiv (t := t) v x, mul_neg, integral_neg, neg_inj] at hparts
  simpa only [mul_comm] using hparts

omit [Nontrivial V] in
theorem heatD2_ibp {t : ℝ} (v w x : V) (g : V → ℝ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ y : V, heatD2 t v w (x - y) * g y =
      ∫ y : V, heatD1 t v (x - y) * fderiv ℝ g y w := by
  have hD1 : Continuous (fun y : V ↦ heatD1 t v (x - y)) := by
    unfold heatD1 baseD1 baseHeat baseHeatMass heatScale
    fun_prop
  have hD2 : Continuous (fun y : V ↦ heatD2 t v w (x - y)) := by
    unfold heatD2 baseD2 baseHeat baseHeatMass heatScale
    fun_prop
  have hdg : Continuous (fun y : V ↦ fderiv ℝ g y w) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hf'g : Integrable
      (fun y : V ↦ fderiv ℝ g y w * heatD1 t v (x - y)) :=
    (hdg.mul hD1).integrable_of_hasCompactSupport
      ((hgc.fderiv_apply (𝕜 := ℝ) w).mul_right)
  have hraw : Integrable (fun y : V ↦ g y * heatD2 t v w (x - y)) :=
    (hg.continuous.mul hD2).integrable_of_hasCompactSupport hgc.mul_right
  have hneg := hraw.neg
  have hfun : (-(fun y : V ↦ g y * heatD2 t v w (x - y))) =
      fun y : V ↦ -(g y * heatD2 t v w (x - y)) := by
    funext y
    rfl
  rw [hfun] at hneg
  have hfg' : Integrable (fun y : V ↦
      g y * fderiv ℝ (fun z : V ↦ heatD1 t v (x - z)) y w) := by
    simpa only [d1_sub_fderiv (t := t) v w x, mul_neg] using hneg
  have hfg : Integrable (fun y : V ↦ g y * heatD1 t v (x - y)) :=
    (hg.continuous.mul hD1).integrable_of_hasCompactSupport hgc.mul_right
  have hparts :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure V))
      (f := g) (g := fun y : V ↦ heatD1 t v (x - y)) (v := w)
      hf'g hfg' hfg
      (fun y _ ↦ hg.differentiable (by simp) y)
      (fun y _ ↦
        ((heatD1_hasFDeriv v (x - y)).comp y
          ((hasFDerivAt_const (x := y) (c := x)).sub (hasFDerivAt_id y))).differentiableAt)
  simp only [d1_sub_fderiv (t := t) v w x, mul_neg, integral_neg, neg_inj] at hparts
  simpa only [mul_comm] using hparts

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
private theorem dir_smooth (g : V → ℝ) (hg : ContDiff ℝ ∞ g) (v : V) :
    ContDiff ℝ ∞ (fun y : V ↦ fderiv ℝ g y v) := by
  exact (hg.contDiff_fderiv_apply (m := ∞) (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

omit [Nontrivial V] in
theorem heatD2_ibp2 {t : ℝ} (v w x : V) (g : V → ℝ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ y : V, heatD2 t v w (x - y) * g y =
      ∫ y : V, heatKernel t (x - y) *
        fderiv ℝ (fun z : V ↦ fderiv ℝ g z w) y v := by
  rw [heatD2_ibp v w x g hg hgc]
  exact heatD1_ibp v x (fun y : V ↦ fderiv ℝ g y w)
    (dir_smooth g hg w) (hgc.fderiv_apply (𝕜 := ℝ) w)

omit [Nontrivial V] in
theorem heatD1_slice_ibp {t : ℝ} (v x : V) (s : ℝ)
    (f : ℝ × V → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∫ y : V, heatD1 t v (x - y) * f (s, y) =
      ∫ y : V, heatKernel t (x - y) *
        fderiv ℝ (fun z : V ↦ f (s, z)) y v :=
  heatD1_ibp v x (fun y : V ↦ f (s, y))
    (hf.comp (contDiff_prodMk_right s)) (slice_compact f hfc s)

omit [Nontrivial V] in
theorem heatD2_slice_ibp {t : ℝ} (v w x : V) (s : ℝ)
    (f : ℝ × V → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∫ y : V, heatD2 t v w (x - y) * f (s, y) =
      ∫ y : V, heatD1 t v (x - y) *
        fderiv ℝ (fun z : V ↦ f (s, z)) y w :=
  heatD2_ibp v w x (fun y : V ↦ f (s, y))
    (hf.comp (contDiff_prodMk_right s)) (slice_compact f hfc s)

omit [Nontrivial V] in
theorem heatD2_slice2 {t : ℝ} (v w x : V) (s : ℝ)
    (f : ℝ × V → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∫ y : V, heatD2 t v w (x - y) * f (s, y) =
      ∫ y : V, heatKernel t (x - y) *
        fderiv ℝ (fun z : V ↦
          fderiv ℝ (fun q : V ↦ f (s, q)) z w) y v :=
  heatD2_ibp2 v w x (fun y : V ↦ f (s, y))
    (hf.comp (contDiff_prodMk_right s)) (slice_compact f hfc s)

def spaceDeriv (v : V) (f : ℝ × V → ℝ) (z : ℝ × V) : ℝ :=
  fderiv ℝ (fun y : V ↦ f (z.1, y)) z.2 v

omit [Nontrivial V] in
theorem heatPot1_eq_pot0 {t : ℝ} (ht : 0 < t) (w : V) (f : ℝ × V → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (x : V) :
    heatPot1 t w f x = heatPot0 t (spaceDeriv w f) x := by
  unfold heatPot1 heatPot0
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hne] with s hst
  intro hs
  rw [Set.uIoc_of_le ht.le] at hs
  have hstlt : s < t := lt_of_le_of_ne hs.2 hst
  simpa only [smul_eq_mul, spaceDeriv] using
    heatD1_slice_ibp w x s f hf hfc

omit [Nontrivial V] in
@[simp] theorem heatPot0_zero (f : ℝ × V → ℝ) (x : V) :
    heatPot0 0 f x = 0 := by
  simp [heatPot0]

omit [Nontrivial V] in
@[simp] theorem heatPot1_zero (w : V) (f : ℝ × V → ℝ) (x : V) :
    heatPot1 0 w f x = 0 := by
  simp [heatPot1]

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end

noncomputable section

open Complex MeasureTheory Real Set
open scoped FourierTransform RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

omit [Nontrivial V] in
theorem baseHeat_fourier (ξ : V) :
    𝓕 (fun x : V => (baseHeat x : ℂ)) ξ =
      Complex.exp ((-(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  let b : ℂ := ((4 : ℝ)⁻¹ : ℂ)
  let c : ℂ := (baseHeatMass V : ℂ)⁻¹
  have hG := fourier_gaussian_innerProductSpace
    (V := V) (b := b) (by simp [b]) ξ
  rw [fourier_eq'] at hG ⊢
  simp only [smul_eq_mul] at hG ⊢
  calc
    (∫ v : V, Complex.exp (((-2 * π * inner ℝ v ξ : ℝ) : ℂ) * I) *
        (baseHeat v : ℂ)) =
        c * ∫ v : V, Complex.exp (((-2 * π * inner ℝ v ξ : ℝ) : ℂ) * I) *
          Complex.exp (-b * ‖v‖ ^ 2) := by
      calc
        (∫ v : V, Complex.exp (((-2 * π * inner ℝ v ξ : ℝ) : ℂ) * I) *
            (baseHeat v : ℂ)) =
            ∫ v : V, c * (Complex.exp (((-2 * π * inner ℝ v ξ : ℝ) : ℂ) * I) *
              Complex.exp (-b * ‖v‖ ^ 2)) := by
          apply integral_congr_ae
          filter_upwards with v
          dsimp [c, b]
          unfold baseHeat
          push_cast
          ring
        _ = c * ∫ v : V, Complex.exp (((-2 * π * inner ℝ v ξ : ℝ) : ℂ) * I) *
            Complex.exp (-b * ‖v‖ ^ 2) := integral_const_mul c _
    _ = c * ((π / b) ^ (Module.finrank ℝ V / 2 : ℂ) *
          Complex.exp (-π ^ 2 * ‖ξ‖ ^ 2 / b)) := by rw [hG]
    _ = Complex.exp ((-(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
      have hmass :
          (π / b) ^ (Module.finrank ℝ V / 2 : ℂ) = (baseHeatMass V : ℂ) := by
        dsimp [b]
        unfold baseHeatMass
        rw [Complex.ofReal_cpow (by positivity)]
        push_cast
        rfl
      rw [hmass]
      dsimp [c]
      rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
        (baseHeatMass_pos (V := V)).ne')]
      simp only [one_mul]
      congr 1
      dsimp [b]
      push_cast
      ring

omit [Nontrivial V] in
theorem heatKernel_fourier {t : ℝ} (ht : 0 < t) (ξ : V) :
    𝓕 (fun x : V => (heatKernel t x : ℂ)) ξ =
      Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  let r : ℝ := heatScale t
  let n : ℕ := Module.finrank ℝ V
  let phase : V → V → ℂ := fun x η =>
    Complex.exp (((-2 * π * inner ℝ x η : ℝ) : ℂ) * I)
  let f : V → ℂ := fun x => (baseHeat x : ℂ)
  have hr : 0 < r := heatScale_pos ht
  have hphase (x : V) : phase (r⁻¹ • x) (r • ξ) = phase x ξ := by
    dsimp [phase]
    congr 1
    push_cast
    simp only [real_inner_smul_left, real_inner_smul_right]
    field_simp
  have hcv := Measure.integral_comp_inv_smul_of_nonneg
    (volume : Measure V) (fun y : V => phase y (r • ξ) * f y) hr.le
  have hcv' :
      (∫ x : V, phase (r⁻¹ • x) (r • ξ) * f (r⁻¹ • x)) =
        (((r ^ n : ℝ) : ℂ) * ∫ y : V, phase y (r • ξ) * f y) := by
    simpa only [Function.comp_apply, Complex.real_smul, n] using hcv
  rw [fourier_eq']
  simp only [smul_eq_mul, heatKernel, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow]
  calc
    _ = ∫ x : V, phase x ξ * ((((r ^ n)⁻¹ : ℝ) : ℂ) * f (r⁻¹ • x)) := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp [phase, r, n, f]
      push_cast
      ring
    _ =
        (((r ^ n)⁻¹ : ℝ) : ℂ) *
          ∫ x : V, phase x ξ * f (r⁻¹ • x) := by
      calc
        (∫ x : V, phase x ξ * ((((r ^ n)⁻¹ : ℝ) : ℂ) * f (r⁻¹ • x))) =
            ∫ x : V, (((r ^ n)⁻¹ : ℝ) : ℂ) *
              (phase x ξ * f (r⁻¹ • x)) := by
          apply integral_congr_ae
          filter_upwards with x
          ring
        _ = (((r ^ n)⁻¹ : ℝ) : ℂ) *
            ∫ x : V, phase x ξ * f (r⁻¹ • x) := integral_const_mul _ _
    _ = (((r ^ n)⁻¹ : ℝ) : ℂ) *
          ∫ x : V, phase (r⁻¹ • x) (r • ξ) * f (r⁻¹ • x) := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [hphase]
    _ = (((r ^ n)⁻¹ : ℝ) : ℂ) *
          (((r ^ n : ℝ) : ℂ) * ∫ y : V, phase y (r • ξ) * f y) := by
      rw [hcv']
    _ = ∫ y : V, phase y (r • ξ) * f y := by
      rw [← mul_assoc]
      push_cast
      have hrC : (r : ℂ) ^ n ≠ 0 :=
        pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr.ne')
      field_simp [hrC]
    _ = 𝓕 f (r • ξ) := by
      rw [fourier_eq']
      rfl
    _ = Complex.exp (-((4 : ℂ) * (π : ℂ) ^ 2 * (t : ℂ) * (‖ξ‖ : ℂ) ^ 2)) := by
      rw [baseHeat_fourier]
      congr 1
      have hr2 : r ^ 2 = t := by
        dsimp [r, heatScale]
        exact Real.sq_sqrt ht.le
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      push_cast
      rw [mul_pow, show (r : ℂ) ^ 2 = (t : ℂ) by exact_mod_cast hr2]
      ring

def dampHeat (δ : ℝ) (z : WithLp 2 (ℝ × V)) : ℂ :=
  if 0 < z.fst then
    Complex.exp (((-δ * z.fst : ℝ) : ℂ)) * (heatKernel z.fst z.snd : ℂ)
  else 0

theorem dampHeat_int {δ : ℝ} (hδ : 0 < δ) :
    Integrable (dampHeat (V := V) δ) := by
  rw [← (WithLp.volume_preserving_toLp (U := ℝ) (V := V)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (ℝ × V)).measurableEmbedding]
  rw [Measure.volume_eq_prod]
  have hmeas : AEStronglyMeasurable
      (dampHeat (V := V) δ ∘ WithLp.toLp 2)
      ((volume : Measure ℝ).prod (volume : Measure V)) := by
    apply Measurable.aestronglyMeasurable
    change Measurable (fun z : ℝ × V =>
      if 0 < z.fst then
        Complex.exp (((-δ * z.fst : ℝ) : ℂ)) * (heatKernel z.fst z.snd : ℂ)
      else 0)
    refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst) ?_ measurable_const
    unfold heatKernel heatScale baseHeat
    measurability
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards with t
    by_cases ht : 0 < t
    · simpa [dampHeat, ht] using
        ((heatKernel_int (V := V) ht).ofReal.const_mul
          (Complex.exp (((-δ * t : ℝ) : ℂ))))
    · simp [dampHeat, ht]
  · have hout : Integrable (fun t : ℝ =>
        if 0 < t then Real.exp (-δ * t) else 0) := by
      have hi := integrableOn_exp_mul_Ioi (a := -δ) (by linarith) 0
      have hi' := hi.integrable_indicator measurableSet_Ioi
      have hfun : (fun t : ℝ => if 0 < t then Real.exp (-δ * t) else 0) =
          Set.indicator (Ioi (0 : ℝ)) (fun t => Real.exp (-δ * t)) := by
        funext t
        simp only [Set.indicator, Set.mem_Ioi]
      rw [hfun]
      exact hi'
    convert hout using 1
    funext t
    by_cases ht : 0 < t
    · simp only [Function.comp_apply, dampHeat, WithLp.toLp_fst, WithLp.toLp_snd,
        ht, ↓reduceIte, norm_mul, Complex.norm_exp, Complex.ofReal_re, neg_mul,
        norm_real, Real.norm_eq_abs]
      simp_rw [abs_of_nonneg (heatKernel_nonneg (V := V) ht _)]
      rw [integral_const_mul, integral_heatKernel (V := V) ht]
      simp
    · simp [Function.comp_apply, dampHeat, ht]

theorem dampHeat_fourier {δ : ℝ} (hδ : 0 < δ)
    (q : WithLp 2 (ℝ × V)) :
    𝓕 (dampHeat (V := V) δ) q =
      (((δ + 4 * π ^ 2 * ‖q.snd‖ ^ 2 : ℝ) : ℂ) +
        (((2 * π * q.fst : ℝ) : ℂ) * I))⁻¹ := by
  let raw : ℝ × V → ℂ := fun z =>
    Complex.exp (((-2 * π * inner ℝ (WithLp.toLp 2 z) q : ℝ) : ℂ) * I) *
      dampHeat (V := V) δ (WithLp.toLp 2 z)
  let G : ℝ × V → ℂ := fun z =>
    if 0 < z.fst then
      Complex.exp (((-2 * π *
        (z.fst * q.fst + inner ℝ z.snd q.snd) : ℝ) : ℂ) * I) *
        (Complex.exp (((-δ * z.fst : ℝ) : ℂ)) *
          (heatKernel z.fst z.snd : ℂ))
    else 0
  have hsp : Integrable (fun z : WithLp 2 (ℝ × V) =>
      Complex.exp (((-2 * π * inner ℝ z q : ℝ) : ℂ) * I) *
        dampHeat (V := V) δ z) := by
    have h := (Real.fourierIntegral_convergent_iff
      (μ := (volume : Measure (WithLp 2 (ℝ × V))))
      (f := dampHeat (V := V) δ) q).2 (dampHeat_int (V := V) hδ)
    change Integrable (fun z : WithLp 2 (ℝ × V) =>
      Complex.exp (((-2 * π * inner ℝ z q : ℝ) : ℂ) * I) •
        dampHeat (V := V) δ z)
    simpa only [Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul] using h
  have hraw : Integrable raw
      ((volume : Measure ℝ).prod (volume : Measure V)) := by
    rw [← Measure.volume_eq_prod]
    change Integrable
      ((fun z : WithLp 2 (ℝ × V) =>
        Complex.exp (((-2 * π * inner ℝ z q : ℝ) : ℂ) * I) *
          dampHeat (V := V) δ z) ∘ WithLp.toLp 2)
    exact ((WithLp.volume_preserving_toLp (U := ℝ) (V := V)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (ℝ × V)).measurableEmbedding).2 hsp
  have hEq (z : ℝ × V) : raw z = G z := by
    by_cases ht : 0 < z.fst
    · simp only [raw, G, dampHeat, ht, ↓reduceIte, WithLp.toLp_fst,
        WithLp.toLp_snd]
      rw [WithLp.prod_inner_apply]
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
      have hreal : inner ℝ z.fst q.fst = z.fst * q.fst := by
        change q.fst * z.fst = z.fst * q.fst
        ring
      rw [hreal]
    · simp [raw, G, dampHeat, ht]
  have hGint : Integrable G
      ((volume : Measure ℝ).prod (volume : Measure V)) :=
    hraw.congr (Filter.Eventually.of_forall hEq)
  have hinner (t : ℝ) :
      (∫ x : V, G (t, x)) =
        if 0 < t then
          Complex.exp (((-2 * π * t * q.fst : ℝ) : ℂ) * I) *
            Complex.exp (((-δ * t : ℝ) : ℂ)) *
            Complex.exp ((-(4 * π ^ 2 * t * ‖q.snd‖ ^ 2 : ℝ) : ℂ))
        else 0 := by
    by_cases ht : 0 < t
    · simp only [G, ht, ↓reduceIte]
      calc
        (∫ x : V,
            Complex.exp (((-2 * π *
              (t * q.fst + inner ℝ x q.snd) : ℝ) : ℂ) * I) *
              (Complex.exp (((-δ * t : ℝ) : ℂ)) *
                (heatKernel t x : ℂ))) =
            (Complex.exp (((-2 * π * t * q.fst : ℝ) : ℂ) * I) *
              Complex.exp (((-δ * t : ℝ) : ℂ))) *
              ∫ x : V, Complex.exp
                (((-2 * π * inner ℝ x q.snd : ℝ) : ℂ) * I) *
                (heatKernel t x : ℂ) := by
          calc
            (∫ x : V,
                Complex.exp (((-2 * π *
                  (t * q.fst + inner ℝ x q.snd) : ℝ) : ℂ) * I) *
                  (Complex.exp (((-δ * t : ℝ) : ℂ)) *
                    (heatKernel t x : ℂ))) =
                ∫ x : V,
                  (Complex.exp (((-2 * π * t * q.fst : ℝ) : ℂ) * I) *
                    Complex.exp (((-δ * t : ℝ) : ℂ))) *
                    (Complex.exp
                      (((-2 * π * inner ℝ x q.snd : ℝ) : ℂ) * I) *
                      (heatKernel t x : ℂ)) := by
              apply integral_congr_ae
              filter_upwards with x
              have hsplit :
                  Complex.exp (((-2 * π *
                    (t * q.fst + inner ℝ x q.snd) : ℝ) : ℂ) * I) =
                    Complex.exp (((-2 * π * t * q.fst : ℝ) : ℂ) * I) *
                      Complex.exp
                        (((-2 * π * inner ℝ x q.snd : ℝ) : ℂ) * I) := by
                rw [← Complex.exp_add]
                congr 1
                push_cast
                ring
              rw [hsplit]
              ring
            _ = (Complex.exp (((-2 * π * t * q.fst : ℝ) : ℂ) * I) *
                  Complex.exp (((-δ * t : ℝ) : ℂ))) *
                  ∫ x : V, Complex.exp
                    (((-2 * π * inner ℝ x q.snd : ℝ) : ℂ) * I) *
                    (heatKernel t x : ℂ) := integral_const_mul _ _
        _ = (Complex.exp (((-2 * π * t * q.fst : ℝ) : ℂ) * I) *
              Complex.exp (((-δ * t : ℝ) : ℂ))) *
              𝓕 (fun x : V => (heatKernel t x : ℂ)) q.snd := by
          rw [fourier_eq']
          rfl
        _ = Complex.exp (((-2 * π * t * q.fst : ℝ) : ℂ) * I) *
              Complex.exp (((-δ * t : ℝ) : ℂ)) *
              Complex.exp ((-(4 * π ^ 2 * t * ‖q.snd‖ ^ 2 : ℝ) : ℂ)) := by
          rw [heatKernel_fourier ht]
    · simp [G, ht]
  let d : ℂ := ((δ + 4 * π ^ 2 * ‖q.snd‖ ^ 2 : ℝ) : ℂ) +
    (((2 * π * q.fst : ℝ) : ℂ) * I)
  let a : ℂ := -d
  have ha : a.re < 0 := by
    have hnon : 0 ≤ 4 * π ^ 2 * ‖q.snd‖ ^ 2 := by positivity
    dsimp [a, d]
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_self]
    linarith
  have htime (t : ℝ) :
      (if 0 < t then
          Complex.exp (((-2 * π * t * q.fst : ℝ) : ℂ) * I) *
            Complex.exp (((-δ * t : ℝ) : ℂ)) *
            Complex.exp ((-(4 * π ^ 2 * t * ‖q.snd‖ ^ 2 : ℝ) : ℂ))
        else 0) =
      Set.indicator (Ioi (0 : ℝ)) (fun s : ℝ =>
        Complex.exp (a * (s : ℂ))) t := by
    by_cases ht : 0 < t
    · simp only [ht, ↓reduceIte, Set.indicator_of_mem, Set.mem_Ioi]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      dsimp [a, d]
      push_cast
      ring
    · have htm : t ∉ Ioi (0 : ℝ) := by simpa only [Set.mem_Ioi, not_lt] using ht
      simp [ht, htm]
  rw [fourier_eq']
  rw [← (WithLp.volume_preserving_toLp (U := ℝ) (V := V)).integral_comp
    (MeasurableEquiv.toLp 2 (ℝ × V)).measurableEmbedding,
    Measure.volume_eq_prod]
  change (∫ z : ℝ × V, raw z) = _
  calc
    (∫ z : ℝ × V, raw z) = ∫ z : ℝ × V, G z :=
      integral_congr_ae (Filter.Eventually.of_forall hEq)
    _ = ∫ t : ℝ, ∫ x : V, G (t, x) := integral_prod _ hGint
    _ = ∫ t : ℝ, if 0 < t then
          Complex.exp (((-2 * π * t * q.fst : ℝ) : ℂ) * I) *
            Complex.exp (((-δ * t : ℝ) : ℂ)) *
            Complex.exp ((-(4 * π ^ 2 * t * ‖q.snd‖ ^ 2 : ℝ) : ℂ))
        else 0 := by
      apply integral_congr_ae
      filter_upwards with t
      exact hinner t
    _ = ∫ t : ℝ in Ioi 0, Complex.exp (a * (t : ℂ)) := by
      simp_rw [htime]
      rw [integral_indicator measurableSet_Ioi]
    _ = -Complex.exp (a * (0 : ℂ)) / a :=
      integral_exp_mul_complex_Ioi ha 0
    _ = d⁻¹ := by simp [a]
    _ = (((δ + 4 * π ^ 2 * ‖q.snd‖ ^ 2 : ℝ) : ℂ) +
          (((2 * π * q.fst : ℝ) : ℂ) * I))⁻¹ := rfl

end DifferentialGeometry.Analysis.Parabolic.Euclidean
end


namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

private theorem dampPast_eq_convergence {δ : ℝ} (hδ : 0 < δ) (v w : V)
    (f : ℝ × V → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    dampD2Past δ v w f =ᵐ[volume]
      sourceD2Sch v w f hf hfc ⋆[ContinuousLinearMap.mul ℂ ℂ]
        dampHeat (V := V) δ := by
  have hsrc : Integrable (sourceD2Sch v w f hf hfc)
      (volume : Measure (WithLp 2 (ℝ × V))) :=
    (sourceD2Sch v w f hf hfc).integrable
  have hker : Integrable (dampHeat (V := V) δ)
      (volume : Measure (WithLp 2 (ℝ × V))) :=
    dampHeat_int (V := V) hδ
  have hprod : Integrable (fun p :
      WithLp 2 (ℝ × V) × WithLp 2 (ℝ × V) =>
        ContinuousLinearMap.mul ℂ ℂ (sourceD2Sch v w f hf hfc p.2)
          (dampHeat (V := V) δ (p.1 - p.2)))
      ((volume : Measure (WithLp 2 (ℝ × V))).prod volume) :=
    hsrc.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hker
  have hslices : ∀ᵐ z : WithLp 2 (ℝ × V) ∂volume,
      Integrable (fun u => ContinuousLinearMap.mul ℂ ℂ
        (sourceD2Sch v w f hf hfc u) (dampHeat (V := V) δ (z - u))) :=
    ((integrable_prod_iff hprod.aestronglyMeasurable).mp hprod).1
  filter_upwards [hslices] with z hz
  have hraw := hz
  rw [← (WithLp.volume_preserving_toLp (U := ℝ) (V := V)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (ℝ × V)).measurableEmbedding,
    Measure.volume_eq_prod] at hraw
  change dampD2Past δ v w f z =
    ∫ u : WithLp 2 (ℝ × V), ContinuousLinearMap.mul ℂ ℂ
      (sourceD2Sch v w f hf hfc u) (dampHeat (V := V) δ (z - u))
  rw [← (WithLp.volume_preserving_toLp (U := ℝ) (V := V)).integral_comp
    (MeasurableEquiv.toLp 2 (ℝ × V)).measurableEmbedding,
    Measure.volume_eq_prod]
  change dampD2Past δ v w f z =
    ∫ p : ℝ × V, ((fun u : WithLp 2 (ℝ × V) =>
      ContinuousLinearMap.mul ℂ ℂ (sourceD2Sch v w f hf hfc u)
        (dampHeat (V := V) δ (z - u))) ∘ WithLp.toLp 2) p
      ∂((volume : Measure ℝ).prod (volume : Measure V))
  rw [integral_prod _ hraw]
  unfold dampD2Past
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  by_cases hs : s < z.fst
  · have ht : 0 < z.fst - s := sub_pos.mpr hs
    simp only [hs, ↓reduceIte, Function.comp_apply,
      ContinuousLinearMap.mul_apply', sourceD2_apply, dampHeat,
      WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      ht]
    calc
      Complex.exp (((-δ * (z.fst - s) : ℝ) : ℂ)) *
          ∫ y : V, ((heatD2 (z.fst - s) v w (z.snd - y) * f (s, y) : ℝ) : ℂ) =
        Complex.exp (((-δ * (z.fst - s) : ℝ) : ℂ)) *
          ((∫ y : V, heatD2 (z.fst - s) v w (z.snd - y) * f (s, y) : ℝ) : ℂ) := by
            congr 1
            exact integral_complex_ofReal
      _ = Complex.exp (((-δ * (z.fst - s) : ℝ) : ℂ)) *
          ((∫ y : V, heatKernel (z.fst - s) (z.snd - y) *
            fderiv ℝ (fun q : V =>
              fderiv ℝ (fun r : V => f (s, r)) q w) y v : ℝ) : ℂ) := by
            rw [heatD2_slice2 v w z.snd s f (hf := hf) (hfc := hfc)]
      _ = Complex.exp (((-δ * (z.fst - s) : ℝ) : ℂ)) *
          ∫ y : V, ((heatKernel (z.fst - s) (z.snd - y) *
            fderiv ℝ (fun q : V =>
              fderiv ℝ (fun r : V => f (s, r)) q w) y v : ℝ) : ℂ) := by
            congr 1
            exact integral_complex_ofReal.symm
      _ = ∫ y : V, Complex.exp (((-δ * (z.fst - s) : ℝ) : ℂ)) *
          ((heatKernel (z.fst - s) (z.snd - y) *
            fderiv ℝ (fun q : V =>
              fderiv ℝ (fun r : V => f (s, r)) q w) y v : ℝ) : ℂ) := by
            exact (integral_const_mul _ _).symm
      _ = ∫ y : V,
          ((fderiv ℝ (fun q : V =>
            fderiv ℝ (fun r : V => f (s, r)) q w) y v : ℝ) : ℂ) *
            (Complex.exp (((-δ * (z.fst - s) : ℝ) : ℂ)) *
              (heatKernel (z.fst - s) (z.snd - y) : ℂ)) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            push_cast
            ring
  · have ht : ¬0 < z.fst - s := by linarith
    simp only [hs, ↓reduceIte, Function.comp_apply,
      ContinuousLinearMap.mul_apply', sourceD2_apply, dampHeat,
      WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst,
      ht, mul_zero, integral_zero]

omit [Nontrivial V] in
private theorem translate_source_ae
    (source : SchwartzMap (WithLp 2 (ℝ × V)) ℂ) (y : WithLp 2 (ℝ × V)) :
    lpTranslate y (source.toLp 2) =ᵐ[volume] fun x => source (x - y) := by
  unfold lpTranslate
  unfold SchwartzMap.toLp
  rw [DomAddAct.mk_vadd_toLp]
  refine (MemLp.coeFn_toLp _).trans ?_
  filter_upwards with x
  simp [sub_eq_add_neg, add_comm]

private noncomputable def dampConvergenceOut (δ : ℝ) (v w : V)
    (f : ℝ × V → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × V))) :=
  lpOpKernel
    (fun y => ContinuousLinearMap.mul ℝ ℂ (dampHeat (V := V) δ y))
    ((sourceD2Sch v w f hf hfc).toLp 2)

private theorem dampConvergence_rep {δ : ℝ} (hδ : 0 < δ) (v w : V)
    (f : ℝ × V → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (sourceD2Sch v w f hf hfc ⋆[ContinuousLinearMap.mul ℂ ℂ]
      dampHeat (V := V) δ) =ᵐ[volume]
        (dampConvergenceOut δ v w f hf hfc : WithLp 2 (ℝ × V) → ℂ) := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    ContinuousLinearMap.mul ℝ ℂ
  let source : WithLp 2 (ℝ × V) → ℂ := sourceD2Sch v w f hf hfc
  let k : WithLp 2 (ℝ × V) → ℂ := dampHeat (V := V) δ
  let out : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × V))) :=
    dampConvergenceOut δ v w f hf hfc
  change (source ⋆[ContinuousLinearMap.mul ℂ ℂ] k) =ᵐ[volume]
    (out : WithLp 2 (ℝ × V) → ℂ)
  have hflip :
      (k ⋆[ContinuousLinearMap.mul ℂ ℂ] source) =
        source ⋆[ContinuousLinearMap.mul ℂ ℂ] k := by
    simpa only [ContinuousLinearMap.flip_mul] using
      (MeasureTheory.convolution_flip
        (L := ContinuousLinearMap.mul ℂ ℂ) (f := source) (g := k))
  rw [← hflip]
  have hsrc : Integrable source := (sourceD2Sch v w f hf hfc).integrable
  have hk : Integrable k := dampHeat_int (V := V) hδ
  have hK : Integrable (fun y => B (k y)) := B.integrable_comp hk
  have hconv : Integrable (k ⋆[ContinuousLinearMap.mul ℂ ℂ] source) :=
    hk.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hsrc
  have hout : MemLp (out : WithLp 2 (ℝ × V) → ℂ) 2 volume := Lp.memLp out
  apply ae_eq_of_integral_contDiff_smul_eq hconv.locallyIntegrable
    (hout.locallyIntegrable (by norm_num))
  intro φ hφ hφc
  simp only [convolution_def]
  let sourceLp : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × V))) :=
    (sourceD2Sch v w f hf hfc).toLp 2
  let φC : WithLp 2 (ℝ × V) → ℂ := fun x => (φ x : ℂ)
  have hφC_cont : Continuous φC :=
    Complex.ofRealCLM.continuous.comp hφ.continuous
  have hφC_support : HasCompactSupport φC := by
    have hcomp := hφc.comp_left (map_zero Complex.ofRealCLM)
    have heq : Complex.ofRealCLM ∘ φ = φC := by
      funext x
      rfl
    rw [heq] at hcomp
    exact hcomp
  have hφC_mem : MemLp φC 2 (volume : Measure (WithLp 2 (ℝ × V))) :=
    hφC_cont.memLp_of_hasCompactSupport hφC_support
  let φLp : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × V))) :=
    hφC_mem.toLp φC
  have hφLp_ae : (φLp : WithLp 2 (ℝ × V) → ℂ) =ᵐ[volume] φC := by
    simpa only [φLp] using hφC_mem.coeFn_toLp
  have hjoint0 : Integrable (fun p :
      WithLp 2 (ℝ × V) × WithLp 2 (ℝ × V) =>
        B (k p.2) (source (p.1 - p.2))) :=
    hk.convolution_integrand B hsrc
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hjoint : Integrable (fun p :
      WithLp 2 (ℝ × V) × WithLp 2 (ℝ × V) =>
        φ p.1 • B (k p.2) (source (p.1 - p.2))) :=
    hjoint0.bdd_smul C hφ.continuous.aestronglyMeasurable.comp_fst
      (Filter.Eventually.of_forall fun p => hC p.1)
  have hinner (y : WithLp 2 (ℝ × V)) :
      (∫ x, φ x • B (k y) (source (x - y))) =
        inner ℂ φLp (lpOpIntegrand (fun q => B (k q)) sourceLp y) := by
    rw [L2.inner_def]
    have htr : lpTranslate y sourceLp =ᵐ[volume] fun x => source (x - y) := by
      simpa only [sourceLp, source] using translate_source_ae (sourceD2Sch v w f hf hfc) y
    have hop :
        (lpOpIntegrand (fun q => B (k q)) sourceLp y :
          WithLp 2 (ℝ × V) → ℂ) =ᵐ[volume]
            fun x => B (k y) ((lpTranslate y sourceLp) x) := by
      simpa only [lpOpIntegrand, liftLp_apply] using
        (B (k y)).coeFn_compLpL (lpTranslate y sourceLp)
    refine integral_congr_ae ?_
    filter_upwards [hφLp_ae, htr, hop] with x hφx htrx hopx
    rw [hφx, hopx, htrx]
    simp only [φC, B, ContinuousLinearMap.mul_apply', RCLike.inner_apply,
      conj_ofReal, real_smul]
    ring
  change (∫ x, φ x • ∫ y, B (k y) (source (x - y))) =
    ∫ x, φ x • out x
  calc
    (∫ x, φ x • ∫ y, B (k y) (source (x - y))) =
        ∫ x, ∫ y, φ x • B (k y) (source (x - y)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          exact (integral_smul (φ x) (fun y => B (k y) (source (x - y)))).symm
    _ = ∫ y, ∫ x, φ x • B (k y) (source (x - y)) :=
      integral_integral_swap hjoint
    _ = ∫ y, inner ℂ φLp
        (lpOpIntegrand (fun q => B (k q)) sourceLp y) := by
          exact integral_congr_ae (Filter.Eventually.of_forall hinner)
    _ = inner ℂ φLp
        (lpOpKernel (fun q => B (k q)) sourceLp) := by
          let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
          unfold lpOpKernel
          exact integral_inner (lpOpKernel_int hK sourceLp) φLp
    _ = inner ℂ φLp out := by rfl
    _ = ∫ x, φ x • out x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφLp_ae] with x hφx
      rw [hφx]
      simp only [φC, RCLike.inner_apply, conj_ofReal, real_smul]
      ring

private theorem dampConvergence_memLp {δ : ℝ} (hδ : 0 < δ) (v w : V)
    (f : ℝ × V → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    MemLp (sourceD2Sch v w f hf hfc ⋆[ContinuousLinearMap.mul ℂ ℂ]
      dampHeat (V := V) δ) 2 volume := by
  exact MemLp.ae_eq (dampConvergence_rep hδ v w f hf hfc).symm
    (Lp.memLp (dampConvergenceOut δ v w f hf hfc))

private def dampHessSym (δ : ℝ) (v w : V)
    (q : WithLp 2 (ℝ × V)) : ℂ :=
  -(((4 * π ^ 2 * inner ℝ v q.snd * inner ℝ w q.snd : ℝ) : ℂ)) /
    (((δ + 4 * π ^ 2 * ‖q.snd‖ ^ 2 : ℝ) : ℂ) +
      (((2 * π * q.fst : ℝ) : ℂ) * I))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] in
private theorem dampSym_norm {δ : ℝ} (hδ : 0 < δ) (v w : V)
    (q : WithLp 2 (ℝ × V)) :
    ‖dampHessSym δ v w q‖ ≤ ‖v‖ * ‖w‖ := by
  let k : ℝ := 4 * π ^ 2
  let d : ℂ := ((δ + k * ‖q.snd‖ ^ 2 : ℝ) : ℂ) +
    (((2 * π * q.fst : ℝ) : ℂ) * I)
  have hk : 0 < k := by
    dsimp [k]
    positivity
  have hd_re : d.re = δ + k * ‖q.snd‖ ^ 2 := by
    change (↑(δ + k * ‖q.snd‖ ^ 2) + ↑(2 * π * q.fst) * I : ℂ).re = _
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      I_re, mul_zero, Complex.ofReal_im, I_im, zero_mul, sub_zero, add_zero]
  have hd_base : k * ‖q.snd‖ ^ 2 ≤ d.re := by
    rw [hd_re]
    exact le_add_of_nonneg_left hδ.le
  have hd_lower : k * ‖q.snd‖ ^ 2 ≤ ‖d‖ :=
    hd_base.trans (re_le_norm d)
  have hd_re_pos : 0 < d.re := by
    rw [hd_re]
    positivity
  have hd_pos : 0 < ‖d‖ := hd_re_pos.trans_le (re_le_norm d)
  have hv := norm_inner_le_norm (𝕜 := ℝ) v q.snd
  have hw := norm_inner_le_norm (𝕜 := ℝ) w q.snd
  have hv' : |inner ℝ v q.snd| ≤ ‖v‖ * ‖q.snd‖ := by
    simpa only [Real.norm_eq_abs] using hv
  have hw' : |inner ℝ w q.snd| ≤ ‖w‖ * ‖q.snd‖ := by
    simpa only [Real.norm_eq_abs] using hw
  change ‖-((k * inner ℝ v q.snd * inner ℝ w q.snd : ℝ) : ℂ) / d‖ ≤
    ‖v‖ * ‖w‖
  rw [norm_div]
  apply (div_le_iff₀ hd_pos).2
  calc
    ‖-((k * inner ℝ v q.snd * inner ℝ w q.snd : ℝ) : ℂ)‖ =
        k * |inner ℝ v q.snd| * |inner ℝ w q.snd| := by
          simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_of_pos hk]
    _ ≤ k * (‖v‖ * ‖q.snd‖) * (‖w‖ * ‖q.snd‖) := by
      gcongr
    _ = (‖v‖ * ‖w‖) * (k * ‖q.snd‖ ^ 2) := by ring
    _ ≤ (‖v‖ * ‖w‖) * ‖d‖ :=
      mul_le_mul_of_nonneg_left hd_lower
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

omit [Nontrivial V] in
private theorem dampSym_meas (δ : ℝ) (v w : V) :
    Measurable (dampHessSym δ v w) := by
  unfold dampHessSym
  measurability

omit [Nontrivial V] in
private theorem dampSym_memLp {δ : ℝ} (hδ : 0 < δ) (v w : V) :
    MemLp (dampHessSym δ v w) ⊤
      (volume : Measure (WithLp 2 (ℝ × V))) :=
  memLp_top_of_bound (dampSym_meas δ v w).aestronglyMeasurable
    (‖v‖ * ‖w‖) (Filter.Eventually.of_forall (dampSym_norm hδ v w))

private theorem dampConvergence_fourier {δ : ℝ} (hδ : 0 < δ) (v w : V)
    (f : ℝ × V → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (q : WithLp 2 (ℝ × V)) :
    𝓕 (sourceD2Sch v w f hf hfc ⋆[ContinuousLinearMap.mul ℂ ℂ]
      dampHeat (V := V) δ) q =
      dampHessSym δ v w q * 𝓕 (sourceSch f hf hfc) q := by
  rw [fourier_convergence_l1 (sourceD2Sch v w f hf hfc).integrable
    (dampHeat_int (V := V) hδ) q]
  rw [← SchwartzMap.fourier_coe (sourceD2Sch v w f hf hfc)]
  rw [sourceD2_fourier, dampHeat_fourier hδ]
  simp only [dampHessSym, div_eq_mul_inv]
  ring

omit [Nontrivial V] in
private theorem dampProd_memLp {δ : ℝ} (hδ : 0 < δ) (v w : V)
    (f : ℝ × V → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    MemLp (fun q : WithLp 2 (ℝ × V) =>
      dampHessSym δ v w q * 𝓕 (sourceSch f hf hfc) q) 2 volume := by
  have hFsrc : MemLp (fun q : WithLp 2 (ℝ × V) =>
      𝓕 (sourceSch f hf hfc) q) 2 volume :=
    (𝓕 (sourceSch f hf hfc)).memLp 2
  exact MemLp.ae_eq (Filter.Eventually.of_forall fun _ => rfl)
    ((dampSym_memLp hδ v w).smul hFsrc)

private theorem dampConvergence_fourierLp {δ : ℝ} (hδ : 0 < δ) (v w : V)
    (f : ℝ × V → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Lp.fourierTransformₗᵢ (WithLp 2 (ℝ × V)) ℂ
        ((dampConvergence_memLp hδ v w f hf hfc).toLp
          (sourceD2Sch v w f hf hfc ⋆[ContinuousLinearMap.mul ℂ ℂ]
            dampHeat (V := V) δ)) =
      (dampProd_memLp hδ v w f hf hfc).toLp
        (fun q : WithLp 2 (ℝ × V) =>
          dampHessSym δ v w q * 𝓕 (sourceSch f hf hfc) q) := by
  let conv : WithLp 2 (ℝ × V) → ℂ :=
    sourceD2Sch v w f hf hfc ⋆[ContinuousLinearMap.mul ℂ ℂ]
      dampHeat (V := V) δ
  let prod : WithLp 2 (ℝ × V) → ℂ := fun q =>
    dampHessSym δ v w q * 𝓕 (sourceSch f hf hfc) q
  have hconv_int : Integrable conv :=
    (sourceD2Sch v w f hf hfc).integrable.integrable_convolution
      (ContinuousLinearMap.mul ℂ ℂ) (dampHeat_int (V := V) hδ)
  have hEq : 𝓕 conv =ᵐ[volume] prod := by
    exact Filter.Eventually.of_forall fun q => by
      simpa only [conv, prod] using dampConvergence_fourier hδ v w f hf hfc q
  have hprod : MemLp prod 2 volume := by
    simpa only [prod] using dampProd_memLp hδ v w f hf hfc
  have hFconv : MemLp (𝓕 conv) 2 volume :=
    MemLp.ae_eq hEq.symm hprod
  change Lp.fourierTransformₗᵢ (WithLp 2 (ℝ × V)) ℂ
      ((dampConvergence_memLp hδ v w f hf hfc).toLp conv) =
    hprod.toLp prod
  calc
    Lp.fourierTransformₗᵢ (WithLp 2 (ℝ × V)) ℂ
        ((dampConvergence_memLp hδ v w f hf hfc).toLp conv) =
        hFconv.toLp (𝓕 conv) :=
      HeatKernel.Hessian.fourier_toLp_two conv hconv_int
        (dampConvergence_memLp hδ v w f hf hfc) hFconv
    _ = hprod.toLp prod := MemLp.toLp_congr hFconv hprod hEq

def heatD2Past (v w : V) (f : ℝ × V → ℝ)
    (z : WithLp 2 (ℝ × V)) : ℂ :=
  ∫ s : ℝ, if s < z.fst then
    ∫ y : V, ((heatD2 (z.fst - s) v w (z.snd - y) * f (s, y) : ℝ) : ℂ)
  else 0

end DifferentialGeometry.Analysis.Parabolic.Euclidean
