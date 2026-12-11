module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

section normedSpaceCompatibility

attribute [-instance] InnerProductSpace.toNormedSpace

open _root_.Bundle Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

def IsLRegularizedGeodesicOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real)
    (alpha : Real → M) (J : Set Real) : Prop :=
  ∀ s ∈ J,
      T - s ^ 2 ∈ D.regular ∧
        MDifferentiableAt 𝓘(Real, Real) I alpha s ∧
        DifferentiableAt Real
          (chartRepAt (I := I) alpha
            (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) s) s ∧
        covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha
            (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) s =
          lRegularizedAccel S T s (alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)

def IsLRegularizedCurveOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real)
    (alpha : Real → M) (J : Set Real) (x : M) (Z : TangentSpace I x) : Prop :=
  alpha 0 = x ∧
    DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha 0 = 2 • Z ∧
    IsLRegularizedGeodesicOn S D T alpha J

def HasLRegularizedCurveAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real)
    (x : M) (Z : TangentSpace I x) (s : Real) : Prop :=
  ∃ alpha : Real → M, ∃ J : Set Real,
    IsOpen J ∧ IsPreconnected J ∧ (0 : Real) ∈ J ∧ s ∈ J ∧
      IsLRegularizedCurveOn S D T alpha J x Z

def lRegularizedDomain
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real)
    (x : M) (Z : TangentSpace I x) : Set Real :=
  {s | HasLRegularizedCurveAt S D T x Z s}

noncomputable def lRegularizedChosen
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (x : M) (Z : TangentSpace I x) {s : Real}
    (h : HasLRegularizedCurveAt S D T x Z s) : Real → M :=
  Classical.choose h

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem lRegularizedChosen_spec
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (x : M) (Z : TangentSpace I x) {s : Real}
    (h : HasLRegularizedCurveAt S D T x Z s) :
    ∃ J : Set Real, IsOpen J ∧ IsPreconnected J ∧
      (0 : Real) ∈ J ∧ s ∈ J ∧
      IsLRegularizedCurveOn S D T (lRegularizedChosen S T x Z h) J x Z :=
  Classical.choose_spec h

noncomputable def lRegularizedCurve
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real)
    (x : M) (Z : TangentSpace I x) (s : Real) : M :=
  letI : Decidable (HasLRegularizedCurveAt S D T x Z s) := Classical.dec _
  if h : HasLRegularizedCurveAt S D T x Z s then lRegularizedChosen S T x Z h s else x

def lRegularizedJointDom
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real) (x : M) :
    Set (E × Real) :=
  {p | p.2 ∈ lRegularizedDomain S D T x p.1}

def lExpDomain
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real)
    (x : M) (Z : TangentSpace I x) : Set Real :=
  {tau | 0 ≤ tau ∧ Real.sqrt tau ∈ lRegularizedDomain S D T x Z}

noncomputable def lExp
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real)
    (x : M) (Z : TangentSpace I x) (tau : Real) : M :=
  lRegularizedCurve S D T x Z (Real.sqrt tau)

def lExpPosDom
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T : Real) (x : M) :
    Set (E × Real) :=
  {p | 0 < p.2 ∧ (p.1, Real.sqrt p.2) ∈ lRegularizedJointDom S D T x}

end normedSpaceCompatibility

end DifferentialGeometry.RicciFlow.Perelman
