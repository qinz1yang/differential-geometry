module

public import DifferentialGeometry.Analysis.Integration.Measure.AddHaar.HalfSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis

private theorem euclideanSpace_proj_two_ne_zero :
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ≠ 0 := by
  intro h
  have hz := congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => f (EuclideanSpace.single 2 1)) h
  simp [EuclideanSpace.proj] at hz

theorem addHaar_lowerHalfSpace_eq_top [MeasurableSpace (EuclideanSpace ℝ (Fin 3))]
    [BorelSpace (EuclideanSpace ℝ (Fin 3))]
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure] :
    μ {p : EuclideanSpace ℝ (Fin 3) | p 2 ≤ 0} = ⊤ := by
  simpa using
    Measure.addHaar_halfSpace_eq_top μ (EuclideanSpace.proj (2 : Fin 3))
      euclideanSpace_proj_two_ne_zero 0

end DifferentialGeometry.Analysis
