import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Defs
import DifferentialGeometry.Geometry.Connection.SelfDerivative

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry

open Connection Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tsupport_leviCivita_self_subset
    (g : SmoothRiemannianMetric I M) (X : ∀ x : M, TangentSpace I x) :
    tsupport (fun x => (LeviCivita (I := I) g).toFun X x (X x)) ⊆ tsupport X :=
  Connection.tsupport_covariantDerivative_self_subset (LeviCivita (I := I) g) X

theorem hasCompactSupport_leviCivita_self
    (g : SmoothRiemannianMetric I M) (X : ∀ x : M, TangentSpace I x)
    (hXc : HasCompactSupport X) :
    HasCompactSupport (fun x => (LeviCivita (I := I) g).toFun X x (X x)) :=
  Connection.hasCompactSupport_covariantDerivative_self (LeviCivita (I := I) g) X hXc

variable [I.Boundaryless] [T2Space M]

theorem contMDiff_leviCivita_self
    (g : SmoothRiemannianMetric I M) (X : ∀ x : M, TangentSpace I x)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, X x⟩ : TangentBundle I M))) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, (LeviCivita (I := I) g).toFun X x (X x)⟩ : TangentBundle I M)) :=
  Connection.contMDiff_covariantDerivative_self (LeviCivita (I := I) g) X hX

end DifferentialGeometry.Geometry
