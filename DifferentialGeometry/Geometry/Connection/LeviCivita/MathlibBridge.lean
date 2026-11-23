module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

@[expose] public section

namespace DifferentialGeometry.Geometry.Connection

open _root_.Bundle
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
      (funext hcov.2)⟩
  · intro hcov
    exact ⟨(isMetricCompatible_iff_covariantDerivative_isMetricCompatible cov g).2 hcov.isMetricCompatible,
      (show IsTorsionFree (I := I) cov from fun x => congrFun hcov.torsion x)⟩

end DifferentialGeometry.Geometry.Connection
