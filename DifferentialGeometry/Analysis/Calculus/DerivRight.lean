module

public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem derivWithin_Ici_eq_of_tendsto_deriv {u g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hder : ∀ t ∈ Ioo a b, HasDerivAt u (g t) t)
    (hcont : ContinuousWithinAt u (Ioo a b) a)
    (hg : ContinuousWithinAt g (Ioo a b) a) :
    derivWithin u (Ici a) a = g a := by
  have hdiff : DifferentiableOn ℝ u (Ioo a b) :=
    fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
  have htend : Tendsto (fun t => deriv u t) (𝓝[>] a) (𝓝 (g a)) := by
    have hg' : ContinuousWithinAt g (Ioi a) a :=
      hg.mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT hab)
    refine hg'.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    exact (hder t ht).deriv.symm
  have hd : HasDerivWithinAt u (g a) (Ici a) a :=
    hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont (Ioo_mem_nhdsGT hab) htend
  exact hd.derivWithin (uniqueDiffWithinAt_Ici a)

end DifferentialGeometry.Analysis
