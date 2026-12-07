module

public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Tensor0SBundle

open Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]

omit [IsManifold I 1 M] in
theorem inner0S_comp_of_isometry
    {g0 g1 : SmoothRiemannianMetric I M} {p y : M}
    (e : TangentSpace I p ≃L[Real] TangentSpace I y)
    (he : ∀ v w : TangentSpace I p,
      g1.inner y (e v) (e w) = g0.inner p v w)
    (s : Nat) (X Y : Tensor0SSpace s I y) :
    inner0S (I := I) g0 p s
        (X.compContinuousLinearMap (fun _ : Fin s => e.toContinuousLinearMap))
        (Y.compContinuousLinearMap (fun _ : Fin s => e.toContinuousLinearMap)) =
      inner0S (I := I) g1 y s X Y := by
  classical
  let basis0 := (exists_orthonormal_basis (I := I) g0 p).choose
  have horth0 : ∀ i j : Fin (Module.finrank Real (TangentSpace I p)),
      g0.inner p (basis0 i) (basis0 j) = if i = j then (1 : Real) else 0 :=
    (exists_orthonormal_basis (I := I) g0 p).choose_spec
  let basisY := basis0.map e.toLinearEquiv
  have horthY : ∀ i j : Fin (Module.finrank Real (TangentSpace I p)),
      g1.inner y (basisY i) (basisY j) = if i = j then (1 : Real) else 0 := by
    intro i j
    rw [show basisY i = e (basis0 i) by simp [basisY],
      show basisY j = e (basis0 j) by simp [basisY], he, horth0 i j]
  have hinv0 : MetricInverseInBasis (I := I) g0 p basis0
      (identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I p)))) :=
    metricInverseInBasis_identity_of_orthonormal (I := I) g0 basis0 horth0
  have hinvY : MetricInverseInBasis (I := I) g1 y basisY
      (identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I p)))) :=
    metricInverseInBasis_identity_of_orthonormal (I := I) g1 basisY horthY
  have hcomp : ∀ (C : Tensor0SSpace s I y) (J : Fin s → Fin (Module.finrank Real (TangentSpace I p))),
      tensor0SComponent (I := I)
          (C.compContinuousLinearMap (fun _ : Fin s => e.toContinuousLinearMap))
          (fun i => basis0 i) J =
        tensor0SComponent (I := I) C (fun i => basisY i) J := by
    intro C J
    change C (fun a => e (basis0 (J a))) = C (fun a => basisY (J a))
    congr 1
  have hleft := inner0S_eq_coord (I := I) g0 p s basis0
    (identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I p)))) hinv0
    (X.compContinuousLinearMap (fun _ : Fin s => e.toContinuousLinearMap))
    (Y.compContinuousLinearMap (fun _ : Fin s => e.toContinuousLinearMap))
  have hright := inner0S_eq_coord (I := I) g1 y s basisY
    (identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I p)))) hinvY X Y
  rw [hleft, hright]
  unfold coordInner0S
  apply Finset.sum_congr rfl
  intro I0 _
  apply Finset.sum_congr rfl
  intro J0 _
  rw [hcomp X I0, hcomp Y J0]

end DifferentialGeometry.Tensor0SBundle

end
