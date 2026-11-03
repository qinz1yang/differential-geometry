module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Basic
public import DifferentialGeometry.Geometry.Connection.Smoothness

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev RicciTensorField (Time : Type*) :=
  Time -> (x : M) -> TangentSpace I x -> TangentSpace I x -> Real

def MetricVariationEquationDerivAt
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (Ric : RicciTensorField (I := I) (M := M) Real) (t : Real) : Prop :=
  forall (x : M) (X Y : TangentSpace I x),
    HasDerivAt
      (fun s : Real => (G.metric s).inner x X Y)
      ((-2 : Real) * Ric t x X Y)
      t

theorem metric_deriv_eq_neg_two_ricci_of_metricVariationEquationDerivAt
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (Ric : RicciTensorField (I := I) (M := M) Real) {t : Real}
    (hEq : MetricVariationEquationDerivAt (I := I) G Ric t)
    (x : M) (X Y : TangentSpace I x) :
    deriv (fun s : Real => (G.metric s).inner x X Y) t =
      (-2 : Real) * Ric t x X Y :=
  (hEq x X Y).deriv

section Interval

variable [FiniteDimensional Real E] [CompleteSpace E]
variable [SigmaCompactSpace M] [T2Space M]
variable [IsManifold I 1 M]

def MetricConnectionFamilyVariationEquationOn
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (Ric : RicciTensorField (I := I) (M := M) Real) : Prop :=
  forall (t : RealTimeInterval.RegularTime D) (x : M) (X Y : TangentSpace I x),
    HasDerivWithinAt
      (fun s : Real => (G.metric s).inner x X Y)
      ((-2 : Real) * Ric (t : Real) x X Y)
      D.carrier
      (t : Real)

structure MetricEvolutionDataOn (D : RealTimeInterval) where
  family : MetricConnectionFamilyOn (I := I) (M := M) D
  drivingTensor : RicciTensorField (I := I) (M := M) Real

structure IsMetricEvolutionOn
    {D : RealTimeInterval}
    (S : MetricEvolutionDataOn (I := I) (M := M) D) : Prop where
  smoothMetric : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric
  smoothConnection : DifferentialGeometry.Geometry.Connection.ConnectionFamilySmoothOn (I := I)
    (M := M) S.family
  leviCivita : DifferentialGeometry.Geometry.Connection.IsLeviCivitaFamilyOn (I := I) S.family
  equation : MetricConnectionFamilyVariationEquationOn (I := I) S.family S.drivingTensor

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [IsManifold I 1 M] in
theorem metric_derivWithin_eq_neg_two_ricci_of_metricVariationEquationOn
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (Ric : RicciTensorField (I := I) (M := M) Real)
    (hEq : MetricConnectionFamilyVariationEquationOn (I := I) G Ric)
    (t : RealTimeInterval.RegularTime D) (x : M) (X Y : TangentSpace I x) :
    HasDerivWithinAt
      (fun s : Real => (G.metric s).inner x X Y)
      ((-2 : Real) * Ric (t : Real) x X Y)
      D.carrier
      (t : Real) :=
  hEq t x X Y

omit [SigmaCompactSpace M] [T2Space M] [IsManifold I 1 M] in
theorem metric_derivWithin_eq_neg_two_drivingTensor_of_isMetricEvolutionOn
    {D : RealTimeInterval}
    (S : MetricEvolutionDataOn (I := I) (M := M) D)
    (hS : IsMetricEvolutionOn (I := I) S)
    (t : RealTimeInterval.RegularTime D) (x : M) (X Y : TangentSpace I x) :
    HasDerivWithinAt
      (fun s : Real => (S.family.metric s).inner x X Y)
      ((-2 : Real) * S.drivingTensor (t : Real) x X Y)
      D.carrier
      (t : Real) :=
  hS.equation t x X Y

end Interval

end DifferentialGeometry.RicciFlow
