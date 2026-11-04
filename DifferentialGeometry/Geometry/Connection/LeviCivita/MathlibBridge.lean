module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

@[expose] public section

namespace DifferentialGeometry.Geometry.Connection

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem isMetricCompatible_leviCivitaConnectionOfMetric (g : SmoothRiemannianMetric I M) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    @CovariantDerivative.IsMetricCompatible E _ _ H _ I M
      inferInstance inferInstance E inferInstance inferInstance (TangentSpace I)
      inferInstance inferInstance inferInstance inferInstance (leviCivitaConnectionOfMetric g)
      inferInstance inferInstance inferInstance inferInstance := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  apply (CovariantDerivative.isMetricCompatible_iff _).2
  intro x X Y Z _hX hY hZ
  exact IsMetricCompatible.mvfderiv_inner
    (leviCivitaConnectionOfMetric_isMetricCompatible g) (X x) hY hZ

theorem torsion_leviCivitaConnectionOfMetric_eq_zero (g : SmoothRiemannianMetric I M) :
    (leviCivitaConnectionOfMetric g).torsion = 0 := by
  funext x
  exact leviCivitaConnectionOfMetric_isTorsionFree g x

theorem isLeviCivitaConnection_leviCivitaConnectionOfMetric (g : SmoothRiemannianMetric I M) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    (leviCivitaConnectionOfMetric g).IsLeviCivitaConnection := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact ⟨isMetricCompatible_leviCivitaConnectionOfMetric g,
    torsion_leviCivitaConnectionOfMetric_eq_zero g⟩

theorem leviCivitaConnectionOfMetric_apply_eq_leviCivitaConnection
    (g : SmoothRiemannianMetric I M) {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    leviCivitaConnectionOfMetric g Y x v =
      CovariantDerivative.leviCivitaConnection I M Y x v := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact CovariantDerivative.IsLeviCivitaConnection.uniqueness I
    (isLeviCivitaConnection_leviCivitaConnectionOfMetric g)
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I) hY v

end DifferentialGeometry.Geometry.Connection
