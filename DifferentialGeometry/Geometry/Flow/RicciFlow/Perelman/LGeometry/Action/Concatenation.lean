module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Defs
public import DifferentialGeometry.Analysis.Integration.CurveConcatenation

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature
open _root_.Bundle Filter MeasureTheory Set
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : RealTimeInterval}

private theorem lDensity_piecewise_Iic_ae
    (S : SolutionOn (I := I) (M := M) D) (T a c b : Real)
    (gamma0 gamma1 : Real -> M) (hac : a ≤ c) (hcb : c ≤ b) :
    (lDensity S T gamma0 =ᵐ[volume.restrict (uIoc a c)]
      lDensity S T (Set.piecewise (Set.Iic c) gamma0 gamma1)) ∧
    (lDensity S T gamma1 =ᵐ[volume.restrict (uIoc c b)]
      lDensity S T (Set.piecewise (Set.Iic c) gamma0 gamma1)) := by
  exact DifferentialGeometry.Analysis.ae_eq_piecewise_Iic_of_germ_local
    (ρ := fun gamma s => lDensity S T gamma s)
    (fun gamma delta s h => lDensity_congr S T s h) hac hcb gamma0 gamma1

theorem intervalIntegrable_lDensity_piecewise_Iic
    (S : SolutionOn (I := I) (M := M) D) (T a c b : Real)
    (gamma0 gamma1 : Real -> M) (hac : a ≤ c) (hcb : c ≤ b)
    (h0 : IntervalIntegrable (lDensity S T gamma0) volume a c)
    (h1 : IntervalIntegrable (lDensity S T gamma1) volume c b) :
    IntervalIntegrable (lDensity S T (Set.piecewise (Set.Iic c) gamma0 gamma1)) volume a b := by
  exact (DifferentialGeometry.Analysis.intervalIntegral_curveDensity_piecewise_Iic
    (ρ := fun gamma s => lDensity S T gamma s)
    (fun gamma delta s h => lDensity_congr S T s h) hac hcb gamma0 gamma1 h0 h1).1

theorem lLength_piecewise_Iic
    (S : SolutionOn (I := I) (M := M) D) (T a c b : Real)
    (gamma0 gamma1 : Real -> M) (hac : a ≤ c) (hcb : c ≤ b)
    (h0 : IntervalIntegrable (lDensity S T gamma0) volume a c)
    (h1 : IntervalIntegrable (lDensity S T gamma1) volume c b) :
    lLength S T (Set.piecewise (Set.Iic c) gamma0 gamma1) a b =
      lLength S T gamma0 a c + lLength S T gamma1 c b := by
  simpa only [lLength] using
    (DifferentialGeometry.Analysis.intervalIntegral_curveDensity_piecewise_Iic
      (ρ := fun gamma s => lDensity S T gamma s)
      (fun gamma delta s h => lDensity_congr S T s h) hac hcb gamma0 gamma1 h0 h1).2

end DifferentialGeometry.RicciFlow.Perelman
