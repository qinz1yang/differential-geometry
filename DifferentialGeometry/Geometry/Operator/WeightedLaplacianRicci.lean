module

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Operator.WeightedLaplacian
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem weightedRoughLaplacian0S_metricRicci_apply_eq_sum_orthonormalBasis
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (x : M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (v w : TangentSpace I x) :
    weightedRoughLaplacian0S (I := I) g f
        (metricRicci (I := I) (M := M) g) x (vec2 (I := I) v w) =
      let cov := leviCivitaConnection (I := I) g
      let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
          (∞ : WithTop ℕ∞) := by
        simpa [cov, leviCivitaConnection] using
          (leviCivitaConnection_contMDiffCovariantDerivativeLocally
            (I := I) (M := M) g)
      let Ric := metricRicci (I := I) (M := M) g
      let nablaRic :=
        TensorNabla.Iterated.totalNabla0S (I := I) 2 cov Ric
          (TensorNabla.Regularity.totalNabla0S_regularity (I := I) 2 cov hcov Ric)
      let nabla2Ric := TensorNabla.Iterated.totalNabla0SFun (I := I) 3 cov nablaRic x
      (∑ i : Idx, nabla2Ric (vec4 (I := I) (basis i) (basis i) v w)) -
        nablaRic x (vec3 (I := I) (gradFun (I := I) g f x) v w) := by
  classical
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Idx)) :=
    metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  rw [weightedRoughLaplacian0S]
  dsimp only
  rw [TensorField.Tensor0SSpace.sub_apply]
  rw [roughLap0STensor_apply]
  rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
    (identityInvMetric (Idx := Idx)) hinv]
  unfold metricTrace0S2InBasis
  rw [show (∑ i : Idx, ∑ j : Idx,
      identityInvMetric i j *
        TensorNabla.Iterated.totalNabla0SFun (I := I) 3 (leviCivitaConnection (I := I) g)
          (TensorNabla.Iterated.totalNabla0S (I := I) 2 (leviCivitaConnection (I := I) g)
            (metricRicci (I := I) (M := M) g)
            (TensorNabla.Regularity.totalNabla0S_regularity (I := I) 2 (leviCivitaConnection (I := I) g)
              (by
                simpa [leviCivitaConnection] using
                  (leviCivitaConnection_contMDiffCovariantDerivativeLocally
                    (I := I) (M := M) g))
              (metricRicci (I := I) (M := M) g))) x
          (metricTraceInput (I := I) (basis i) (basis j) (vec2 (I := I) v w))) =
      ∑ i : Idx,
        TensorNabla.Iterated.totalNabla0SFun (I := I) 3 (leviCivitaConnection (I := I) g)
          (TensorNabla.Iterated.totalNabla0S (I := I) 2 (leviCivitaConnection (I := I) g)
            (metricRicci (I := I) (M := M) g)
            (TensorNabla.Regularity.totalNabla0S_regularity (I := I) 2 (leviCivitaConnection (I := I) g)
              (by
                simpa [leviCivitaConnection] using
                  (leviCivitaConnection_contMDiffCovariantDerivativeLocally
                    (I := I) (M := M) g))
              (metricRicci (I := I) (M := M) g))) x
          (metricTraceInput (I := I) (basis i) (basis i) (vec2 (I := I) v w)) by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [identityInvMetric, diagonalInvMetric]
    · intro j _ hji
      simp [identityInvMetric, diagonalInvMetric, Ne.symm hji]
    · simp]
  apply congrArg₂ (fun a b : Real => a - b)
  · apply Finset.sum_congr rfl
    intro i _
    apply congrArg _
    funext q
    fin_cases q <;> rfl
  · rw [tensor0S_curry_apply_cons]
    apply congrArg _
    funext q
    fin_cases q <;> rfl

end DifferentialGeometry.Geometry.Operator
