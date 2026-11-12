module

public import DifferentialGeometry.Geometry.Connection.SelfDerivative

@[expose] public section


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
    tsupport (fun x => (leviCivitaConnection (I := I) g).toFun X x (X x)) ⊆ tsupport X :=
  Connection.tsupport_covariantDerivative_self_subset (leviCivitaConnection (I := I) g) X

theorem hasCompactSupport_leviCivita_self
    (g : SmoothRiemannianMetric I M) (X : ∀ x : M, TangentSpace I x)
    (hXc : HasCompactSupport X) :
    HasCompactSupport (fun x => (leviCivitaConnection (I := I) g).toFun X x (X x)) :=
  Connection.hasCompactSupport_covariantDerivative_self (leviCivitaConnection (I := I) g) X hXc

variable [I.Boundaryless] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
theorem contMDiff_leviCivita_self
    (g : SmoothRiemannianMetric I M) (X : ∀ x : M, TangentSpace I x)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, X x⟩ : TangentBundle I M))) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, (leviCivitaConnection (I := I) g).toFun X x (X x)⟩ : TangentBundle I M)) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ :=
    leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  exact Connection.contMDiff_covariantDerivative_self (leviCivitaConnection (I := I) g) X hX

end DifferentialGeometry.Geometry
