module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic

public section

set_option autoImplicit false

noncomputable section

open Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Geometry.Exponential.GaussLemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem iteratedFDeriv_one_eq_zero_of_apply_self_eq_inner
    (F : E → E →L[ℝ] E →L[ℝ] ℝ) (hF : ContDiff ℝ 1 F)
    (hsym : ∀ z b c, F z b c = F z c b)
    (hrad : ∀ z w, F z z w = Inner.inner ℝ z w) (a b c : E) :
    iteratedFDeriv ℝ 1 F 0 (fun _ => a) b c = 0 := by
  let L : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ F 0
  have hdiff : DifferentiableAt ℝ F 0 := hF.differentiable (by simp) 0
  have hline (a : E) : HasDerivAt (fun t : ℝ => F (t • a)) (L a) 0 := by
    have hcurve : HasDerivAt (fun t : ℝ => t • a) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const a
    exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp)
  have hderiv_eval (a b c : E) :
      HasDerivAt (fun t : ℝ => F (t • a) b c) (L a b c) 0 := by
    let eva : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) b
    let evc : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ c
    let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := evc.comp eva
    have hpair := ev.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline a) (by simp : F 0 = F ((0 : ℝ) • a))
    simpa only [ev, eva, evc, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using hpair
  have hscale (a c : E) (t : ℝ) (ht : t ≠ 0) :
      F (t • a) a c = Inner.inner ℝ a c := by
    have h := hrad (t • a) c
    have hmul : t * F (t • a) a c = t * Inner.inner ℝ a c := by
      simpa only [map_smul, _root_.smul_apply, smul_eq_mul,
        real_inner_smul_left] using h
    exact mul_left_cancel₀ ht hmul
  have hcont (a c : E) : ContinuousAt (fun z : E => F z a c) 0 :=
    ((hF.continuous.clm_apply continuous_const).clm_apply continuous_const).continuousAt
  have hF0 (a c : E) : F 0 a c = Inner.inner ℝ a c := by
    have hpath0 : Tendsto (fun t : ℝ => t • a) (𝓝 0) (𝓝 0) := by
      rw [← zero_smul ℝ a]
      exact tendsto_id.smul_const a
    have hpath : Tendsto (fun t : ℝ => t • a) (𝓝[≠] 0) (𝓝 0) :=
      hpath0.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t : ℝ => F (t • a) a c) (𝓝[≠] 0)
        (𝓝 (F 0 a c)) :=
      (hcont a c).tendsto.comp hpath
    have hevent : (fun t : ℝ => F (t • a) a c) =ᶠ[𝓝[≠] 0]
        fun _ => Inner.inner ℝ a c := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hscale a c t ht
    exact tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds hevent
  have hfun (a c : E) :
      (fun t : ℝ => F (t • a) a c) = fun _ => Inner.inner ℝ a c := by
    funext t
    by_cases ht : t = 0
    · subst t
      simpa using hF0 a c
    · exact hscale a c t ht
  have hdiag (a c : E) : L a a c = 0 := by
    have hzero : HasDerivAt (fun t : ℝ => F (t • a) a c) 0 0 := by
      simpa only [hfun a c] using
        hasDerivAt_const (0 : ℝ) (Inner.inner ℝ a c)
    exact (hderiv_eval a a c).unique hzero
  have hanti (a b c : E) : L a b c + L b a c = 0 := by
    have h := hdiag (a + b) c
    rw [show L (a + b) = L a + L b from map_add L a b] at h
    simp only [add_apply, map_add] at h
    rw [hdiag a c, hdiag b c] at h
    linarith
  have hsymL (a b c : E) : L a b c = L a c b := by
    have hswap : HasDerivAt (fun t : ℝ => F (t • a) b c) (L a c b) 0 := by
      simpa only [hsym] using hderiv_eval a c b
    exact (hderiv_eval a b c).unique hswap
  rw [iteratedFDeriv_one_apply]
  change L a b c = 0
  have hcycle : L a b c = -L a b c := by
    calc
      L a b c = -L b a c := by linarith [hanti a b c]
      _ = -L b c a := by rw [hsymL b a c]
      _ = L c b a := by linarith [hanti b c a]
      _ = L c a b := by rw [hsymL c b a]
      _ = -L a c b := by linarith [hanti c a b]
      _ = -L a b c := by rw [hsymL a c b]
  linarith

end DifferentialGeometry.Geometry.Exponential.GaussLemma

end
