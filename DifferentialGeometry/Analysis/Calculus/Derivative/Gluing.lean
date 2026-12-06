module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Deriv.Comp

public section

set_option autoImplicit false

section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem hasDerivAt_piecewise_of_tendsto_deriv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {α ω : ℝ} (h : α < ω) {e : F}
    (hf : ∀ t ∈ Set.Ioo α ω, HasDerivAt f (deriv f t) t)
    (hf_lim : Tendsto f (𝓝[<] ω) (𝓝 (g 0)))
    (hderiv_lim : Tendsto (deriv f) (𝓝[<] ω) (𝓝 e))
    (hg : HasDerivWithinAt g e (Set.Ici 0) 0) :
    HasDerivAt (fun t => if t < ω then f t else g (t - ω)) e ω := by
  let Ffun : ℝ → F := fun t => if t = ω then g 0 else f t
  have hF_eq : ∀ t ∈ Set.Ioo α ω, Ffun t = f t := by
    intro t ht
    simp [Ffun, ne_of_lt ht.2]
  have hF_diff : DifferentiableOn ℝ Ffun (Set.Ioo α ω) := by
    intro t ht
    have hd : DifferentiableAt ℝ f t := (hf t ht).differentiableAt
    exact hd.differentiableWithinAt.congr (fun s hs => hF_eq s hs) (hF_eq t ht)
  have hF_cont : ContinuousWithinAt Ffun (Set.Ioo α ω) ω := by
    have hlim : Tendsto f (𝓝[Set.Ioo α ω] ω) (𝓝 (g 0)) :=
      hf_lim.mono_left (nhdsWithin_mono ω (fun s hs => hs.2))
    have hEq : f =ᶠ[𝓝[Set.Ioo α ω] ω] Ffun := by
      filter_upwards [self_mem_nhdsWithin] with t ht using (hF_eq t ht).symm
    rw [ContinuousWithinAt, show Ffun ω = g 0 by simp [Ffun]]
    exact hlim.congr' hEq
  have hF_deriv_lim : Tendsto (deriv Ffun) (𝓝[<] ω) (𝓝 e) := by
    refine hderiv_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hev : Ffun =ᶠ[𝓝 t] f := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      have hs' : s < ω := hs
      simp [Ffun, ne_of_lt hs']
    rw [hev.deriv_eq]
  have hleftF : HasDerivWithinAt Ffun e (Set.Iic ω) ω :=
    hasDerivWithinAt_Iic_of_tendsto_deriv hF_diff hF_cont (Ioo_mem_nhdsLT h) hF_deriv_lim
  have hleft : HasDerivWithinAt (fun t => if t < ω then f t else g (t - ω))
      e (Set.Iic ω) ω := by
    refine hleftF.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      by_cases hlt : t < ω
      · have htne : t ≠ ω := ne_of_lt hlt
        simp [Ffun, hlt, htne]
      · have hteq : t = ω := le_antisymm ht (not_lt.mp hlt)
        subst hteq
        simp [Ffun]
    · simp [Ffun]
  have hshift : HasDerivWithinAt (fun t : ℝ => t - ω) 1 (Set.Ici ω) ω := by
    simpa using (hasDerivWithinAt_id ω (Set.Ici ω)).sub_const ω
  have hmaps : Set.MapsTo (fun t : ℝ => t - ω) (Set.Ici ω) (Set.Ici 0) := by
    intro t ht
    simp only [Set.mem_Ici] at ht ⊢
    linarith
  have hright : HasDerivWithinAt (fun t => g (t - ω)) e (Set.Ici ω) ω := by
    have hcomp := hg.scomp_of_eq ω hshift hmaps (sub_self ω).symm
    simpa only [Function.comp_def, one_smul] using hcomp
  have hright' : HasDerivWithinAt (fun t => if t < ω then f t else g (t - ω))
      e (Set.Ici ω) ω := by
    refine hright.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : ω ≤ t := ht
      simp [not_lt.mpr ht']
    · simp
  have hunion := hleft.union hright'
  rw [Set.Iic_union_Ici] at hunion
  exact hasDerivWithinAt_univ.mp hunion

end DifferentialGeometry.Analysis
