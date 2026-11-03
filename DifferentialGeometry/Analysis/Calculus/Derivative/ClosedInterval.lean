module

public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivWithinAt_Icc_endpoints_of_tendsto_deriv
    {f : ℝ → E} {a b : ℝ} {La Lb : E} (hab : a < b)
    (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hfa : ContinuousWithinAt f (Ioo a b) a)
    (hfb : ContinuousWithinAt f (Ioo a b) b)
    (hla : Tendsto (deriv f) (𝓝[>] a) (𝓝 La))
    (hlb : Tendsto (deriv f) (𝓝[<] b) (𝓝 Lb)) :
    HasDerivWithinAt f La (Icc a b) a ∧ HasDerivWithinAt f Lb (Icc a b) b := by
  constructor
  · exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hfa
      (Ioo_mem_nhdsGT hab) hla).mono Icc_subset_Ici_self
  · exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hfb
      (Ioo_mem_nhdsLT hab) hlb).mono Icc_subset_Iic_self

end DifferentialGeometry.Analysis
