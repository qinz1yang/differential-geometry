module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Torsion
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Formula
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

@[expose] public section

namespace DifferentialGeometry.Geometry.Connection

open Bundle
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem isMetricCompatible_iff_covariantDerivative_isMetricCompatible
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    IsMetricCompatible cov g ↔
      @CovariantDerivative.IsMetricCompatible E _ _ H _ I M
        inferInstance inferInstance E inferInstance inferInstance (TangentSpace I)
        inferInstance inferInstance inferInstance inferInstance cov
        inferInstance inferInstance inferInstance inferInstance := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  constructor
  · intro hcov
    apply (CovariantDerivative.isMetricCompatible_iff _).2
    intro x X Y Z _hX hY hZ
    exact hcov.mvfderiv_inner (X x) hY hZ
  · intro hcov Y Z x hY hZ _hx v
    have hi (y : M) (u w : TangentSpace I y) : inner ℝ u w = g.inner y u w := rfl
    have h := hcov.mvfderiv_inner_eq (FiberBundle.extend E v) hY hZ
    simp only [hi, FiberBundle.extend_apply_self] at h
    simpa only [mvfderiv, ContinuousLinearMap.comp_apply,
      NormedSpace.fromTangentSpace, tangentSpaceCastModel] using! h

theorem isTorsionFree_iff_torsion_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    IsTorsionFree cov ↔ cov.torsion = 0 := by
  exact ⟨fun h => funext h, fun h x => congrFun h x⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem isLeviCivita_iff_isLeviCivitaConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    IsLeviCivita cov g ↔ cov.IsLeviCivitaConnection := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  constructor
  · intro hcov
    exact ⟨(isMetricCompatible_iff_covariantDerivative_isMetricCompatible cov g).1 hcov.1,
      (isTorsionFree_iff_torsion_eq_zero cov).1 hcov.2⟩
  · intro hcov
    exact ⟨(isMetricCompatible_iff_covariantDerivative_isMetricCompatible cov g).2 hcov.isMetricCompatible,
      (isTorsionFree_iff_torsion_eq_zero cov).2 hcov.torsion⟩

theorem leviCivitaConnection_apply_eq_leviCivitaConnectionOfMetric
    (g : SmoothRiemannianMetric I M) {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    leviCivitaConnection g Y x v = leviCivitaConnectionOfMetric g Y x v := by
  apply metricFlatLinear_injective g x
  ext w
  simp only [metricFlatLinear_apply]
  let X := tangentConstAt x v
  have hX := mdifferentiableAt_tangentConstAt_self (I := I) x v
  have h := leviCivitaConnection_inner_eq_koszulScalar_tangent g X Y x hX hY w
  have h' := leviCivitaConnectionOfMetric_inner_eq_koszulScalar_tangent g X Y x hX hY w
  simpa only [X, tangentConstAt_self] using h.trans h'.symm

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
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y x hX hY
  rw [← leviCivitaConnection_apply_eq_leviCivitaConnectionOfMetric g hY,
    ← leviCivitaConnection_apply_eq_leviCivitaConnectionOfMetric g hX]
  exact (CovariantDerivative.torsion_eq_zero_iff (leviCivitaConnection g)).mp
    (funext (leviCivitaConnection_isTorsionFree g)) hX hY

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
  exact (leviCivitaConnection_apply_eq_leviCivitaConnectionOfMetric g hY v).symm

end DifferentialGeometry.Geometry.Connection
