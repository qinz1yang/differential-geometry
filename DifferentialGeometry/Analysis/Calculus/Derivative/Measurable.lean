module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Compactness.Lindelof
public import DifferentialGeometry.Analysis.Calculus.FDeriv.ParametricMeasurability

@[expose] public section

noncomputable section
open Set

namespace DifferentialGeometry.Analysis

variable {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem measurable_fderiv_with_param_of_continuousOn
    {U : Set E} (hU : IsOpen U) {f : P → E → F}
    (hf : ContinuousOn f.uncurry (univ ×ˢ U)) :
    Measurable (fun p : P × U => fderiv ℝ (f p.1) p.2) := by
  exact DifferentialGeometry.Analysis.Calculus.measurable_fderiv_with_param_on_open hU hf

end DifferentialGeometry.Analysis
