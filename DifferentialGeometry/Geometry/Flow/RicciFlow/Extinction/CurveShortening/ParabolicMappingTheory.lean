module

public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.StrictParabolicity
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleMappingTheory
public import DifferentialGeometry.Topology.Manifold.AddCircle

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

theorem circleLaplacianSymbol_isStrictlyParabolic
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    DifferentialGeometry.RicciFlow.DeTurck.IsStrictlyParabolic (E := ℝ)
      (fun _ : AddCircle (1 : ℝ) => ℝ) g
      (DifferentialGeometry.RicciFlow.DeTurck.laplacianSymbol
        (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g) :=
  DifferentialGeometry.RicciFlow.DeTurck.laplacianSymbol_isStrictlyParabolic
    (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g

theorem circle_deTurckRicciRHS_isStrictlyParabolic
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    DifferentialGeometry.Analysis.Parabolic.QuasiLinear.IsStrictlyParabolicMetricRHS (I := 𝓘(ℝ, ℝ))
      (DifferentialGeometry.RicciFlow.deTurckRicciRHS (I := 𝓘(ℝ, ℝ)) g) g :=
  DifferentialGeometry.Analysis.Parabolic.deTurckRicciRHS_isStrictlyParabolic_at_self g g

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
