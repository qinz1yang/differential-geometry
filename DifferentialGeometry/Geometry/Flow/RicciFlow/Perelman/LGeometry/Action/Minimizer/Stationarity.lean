module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.FirstVariation

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter MeasureTheory Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem lRegularizedAction_stationary_of_isLocalMin
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f)
    (a b : Real) (ht : ∀ s ∈ uIcc a b, T - s ^ 2 ∈ D.regular)
    (hmin : IsLocalMin (fun z : Real ↦ lRegularizedAction S T (f z) a b) 0)
    (hfixa : ∀ z : Real, f z a = f 0 a)
    (hfixb : ∀ z : Real, f z b = f 0 b) :
    ∫ s in a..b, lRegularizedEulerPair S T (f 0) s
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun z : Real ↦ f z s) 0) = 0 := by
  have hva : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun z : Real ↦ f z a) 0 = 0 := by
    have heq : (fun z : Real ↦ f z a) = fun _ ↦ f 0 a := by
      funext z
      exact hfixa z
    rw [heq]
    simp only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity, mfderiv_const]
    rfl
  have hvb : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun z : Real ↦ f z b) 0 = 0 := by
    have heq : (fun z : Real ↦ f z b) = fun _ ↦ f 0 b := by
      funext z
      exact hfixb z
    rw [heq]
    simp only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity, mfderiv_const]
    rfl
  have hact := lRegularizedAction_first_variation (I := I) S hS T f hf a b ht
  have hzero := hmin.deriv_eq_zero
  rw [hact.deriv] at hzero
  simp only [hva, hvb, map_zero, zero_apply, zero_sub] at hzero
  linarith

end DifferentialGeometry.RicciFlow.Perelman

end
