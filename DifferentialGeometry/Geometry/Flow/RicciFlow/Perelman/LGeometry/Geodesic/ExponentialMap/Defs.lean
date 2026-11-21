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

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Analysis.ODE.Flow

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

def IsLRegularizedGeodesicOn
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (J : Set Real) : Prop :=
  ∀ s ∈ J,
      T - s ^ 2 ∈ D.regular ∧
        MDifferentiableAt 𝓘(Real, Real) I alpha s ∧
        DifferentiableAt Real
          (chartRepAt (I := I) alpha
            (fun r : Real => lVelocity (I := I) alpha r) s) s ∧
        covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha
            (fun r : Real => lVelocity (I := I) alpha r) s =
          lRegularizedAccel S T s (alpha s) (lVelocity (I := I) alpha s)

def IsLRegularizedCurveOn
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (J : Set Real) (x : M) (Z : TangentSpace I x) : Prop :=
  alpha 0 = x ∧
    lVelocity (I := I) alpha 0 = 2 • Z ∧
    IsLRegularizedGeodesicOn S T alpha J

def HasLRegularizedCurveAt
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (x : M) (Z : TangentSpace I x) (s : Real) : Prop :=
  ∃ alpha : Real → M, ∃ J : Set Real,
    IsOpen J ∧ IsPreconnected J ∧ (0 : Real) ∈ J ∧ s ∈ J ∧
      IsLRegularizedCurveOn S T alpha J x Z

def lRegularizedDomain
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (x : M) (Z : TangentSpace I x) : Set Real :=
  {s | HasLRegularizedCurveAt S T x Z s}

noncomputable def lRegularizedChosen
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (x : M) (Z : TangentSpace I x) {s : Real}
    (h : HasLRegularizedCurveAt S T x Z s) : Real → M :=
  Classical.choose h

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem lRegularizedChosen_spec
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (x : M) (Z : TangentSpace I x) {s : Real}
    (h : HasLRegularizedCurveAt S T x Z s) :
    ∃ J : Set Real, IsOpen J ∧ IsPreconnected J ∧
      (0 : Real) ∈ J ∧ s ∈ J ∧
      IsLRegularizedCurveOn S T (lRegularizedChosen S T x Z h) J x Z :=
  Classical.choose_spec h

noncomputable def lRegularizedCurve
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (x : M) (Z : TangentSpace I x) (s : Real) : M :=
  letI : Decidable (HasLRegularizedCurveAt S T x Z s) := Classical.dec _
  if h : HasLRegularizedCurveAt S T x Z s then lRegularizedChosen S T x Z h s else x

def lRegularizedJointDom
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) :
    Set (E × Real) :=
  {p | p.2 ∈ lRegularizedDomain S T x p.1}

def lExpDomain
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (x : M) (Z : TangentSpace I x) : Set Real :=
  {tau | 0 ≤ tau ∧ Real.sqrt tau ∈ lRegularizedDomain S T x Z}

noncomputable def lExp
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (x : M) (Z : TangentSpace I x) (tau : Real) : M :=
  lRegularizedCurve S T x Z (Real.sqrt tau)

def lExpPosDom
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) :
    Set (E × Real) :=
  {p | 0 < p.2 ∧ (p.1, Real.sqrt p.2) ∈ lRegularizedJointDom S T x}

end normedSpaceCompatibility

end DifferentialGeometry.RicciFlow.Perelman
