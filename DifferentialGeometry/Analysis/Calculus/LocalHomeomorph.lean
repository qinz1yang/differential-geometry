module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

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
