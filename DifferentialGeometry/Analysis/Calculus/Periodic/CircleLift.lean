module

public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Algebra.EuclideanDomain.Field

public section
section

section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem eventuallyEq_of_eventuallyEq_comp_localHomeomorph {E B X : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
    {p : E → B} (hp : IsLocalHomeomorph p) {f g : X → E} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hfg : f x = g x)
    (heq : (fun y => p (f y)) =ᶠ[𝓝 x] (fun y => p (g y))) :
    f =ᶠ[𝓝 x] g := by
  obtain ⟨U, hU, hxU, hinj⟩ := hp.isLocallyInjective (f x)
  filter_upwards [hf.eventually (hU.mem_nhds hxU),
    hg.eventually (hU.mem_nhds (hfg ▸ hxU)), heq] with y hfy hgy hpy
  exact hinj hfy hgy hpy

theorem deriv_eq_of_eventuallyEq_comp_localHomeomorph {E B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace B]
    {p : E → B} (hp : IsLocalHomeomorph p) {f g : ℝ → E} {x : ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hfg : f x = g x)
    (heq : (fun y => p (f y)) =ᶠ[𝓝 x] (fun y => p (g y))) :
    deriv f x = deriv g x :=
  (eventuallyEq_of_eventuallyEq_comp_localHomeomorph hp hf hg hfg heq).deriv_eq

end DifferentialGeometry.Analysis

end
end

section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus.Periodic

theorem deriv_eq_of_addCircle_coe_eventuallyEq {period : ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (heq : (fun y => (f y : AddCircle period)) =ᶠ[𝓝 x]
      (fun y => (g y : AddCircle period))) :
    deriv f x = deriv g x := by
  let c : ℝ := f x - g x
  have hpoint : (f x : AddCircle period) = (g x : AddCircle period) := heq.self_of_nhds
  have hc : (c : AddCircle period) = 0 := by
    dsimp only [c]
    rw [AddCircle.coe_sub, hpoint, sub_self]
  have hshift (y : ℝ) : ((g y + c : ℝ) : AddCircle period) = (g y : AddCircle period) := by
    rw [AddCircle.coe_add, hc, add_zero]
  have hfg : f x = g x + c := by
    dsimp only [c]
    ring
  have heq' : (fun y => (f y : AddCircle period)) =ᶠ[𝓝 x]
      (fun y => ((g y + c : ℝ) : AddCircle period)) := by
    filter_upwards [heq] with y hy
    rw [hshift y]
    exact hy
  have hderiv := DifferentialGeometry.Analysis.deriv_eq_of_eventuallyEq_comp_localHomeomorph
    (p := fun y : ℝ => (y : AddCircle period)) (AddCircle.isLocalHomeomorph_coe period)
    hf (hg.add continuousAt_const) hfg heq'
  change deriv f x = deriv (fun y => g y + c) x at hderiv
  rwa [deriv_add_const] at hderiv

end DifferentialGeometry.Analysis.Calculus.Periodic

end

section

open scoped Topology

namespace DifferentialGeometry.Analysis

theorem deriv_eq_im_div_circleExp {y : ℝ → ℝ} {x : ℝ}
    (hy : DifferentiableAt ℝ y x) :
    deriv y x =
      (deriv (fun z => Complex.exp ((2 * Real.pi * y z : ℝ) * Complex.I)) x /
        Complex.exp ((2 * Real.pi * y x : ℝ) * Complex.I)).im / (2 * Real.pi) := by
  have harg := ((hy.hasDerivAt.const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I
  have hder := harg.cexp.deriv
  have hquot : deriv (fun z => Complex.exp ((2 * Real.pi * y z : ℝ) * Complex.I)) x /
        Complex.exp ((2 * Real.pi * y x : ℝ) * Complex.I) =
      (2 * Real.pi * deriv y x : ℝ) * Complex.I := by
    rw [hder]
    exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)
  rw [hquot, Complex.mul_I_im, Complex.ofReal_re]
  field_simp

end DifferentialGeometry.Analysis

end
