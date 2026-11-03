module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasDerivWithinAt_Ici_of_continuousWithinAt {f F : ℝ → ℝ} {a s : ℝ} (has : a < s)
    (hfa : ContinuousWithinAt f (Ici a) a) (hF : ContinuousWithinAt F (Ici a) a)
    (_hFco : ContinuousOn F (Ioo a s))
    (hderiv : ∀ t ∈ Ioo a s, HasDerivWithinAt f (F t) (Ioo a s) t) :
    HasDerivWithinAt f (F a) (Ici a) a := by
  have hdiff : DifferentiableOn ℝ f (Ioo a s) := by
    intro t ht
    exact ((hderiv t ht).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)).differentiableAt
      |>.differentiableWithinAt
  have hcont : ContinuousWithinAt f (Ioo a s) a :=
    hfa.mono_left (nhdsWithin_mono a fun _ h => h.1.le)
  have hmem : Ioo a s ∈ 𝓝[>] a := Ioo_mem_nhdsGT has
  have hlim : Tendsto (fun x => deriv f x) (𝓝[>] a) (𝓝 (F a)) := by
    have hFlim : Tendsto F (𝓝[>] a) (𝓝 (F a)) :=
      hF.mono_left (nhdsWithin_mono a Ioi_subset_Ici_self)
    refine hFlim.congr' ?_
    filter_upwards [hmem] with t ht
    exact ((hderiv t ht).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)).deriv.symm
  exact hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont hmem hlim

theorem hasDerivWithinAt_left_of_mem_nhdsLE
    {f : ℝ → F} {J : Set ℝ} {t : ℝ}
    (hf : DifferentiableWithinAt ℝ f J t) (hJ : J ∈ 𝓝[≤] t) :
    HasDerivWithinAt f (derivWithin f (Iic t) t) J t := by
  have hleft : HasDerivWithinAt f (derivWithin f J t) (Iic t) t :=
    hf.hasDerivWithinAt.mono_of_mem_nhdsWithin hJ
  rw [hleft.derivWithin (uniqueDiffWithinAt_Iic t)]
  exact hf.hasDerivWithinAt

end DifferentialGeometry.Analysis
