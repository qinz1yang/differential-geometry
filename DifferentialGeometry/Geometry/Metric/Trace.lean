module

public import DifferentialGeometry.Geometry.Connection.MetricTrace.NormBound
public import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Components
public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open _root_.Bundle DifferentialGeometry.Geometry.TensorField.Coordinates.Field

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem exists_ric_trace
    (g : SmoothRiemannianMetric I M)
    (Rm : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4) (k : Nat) :
    ∃ e : Fin (4 + k) ≃ Fin ((2 + k) + 2),
      iterCov (I := I) g 2 (metricTraceCovariantFourField (I := I) (M := M) g Rm) k =
        metricTraceFirstTwoField (I := I) (M := M) g
          (Tensor0SField.domDomCongr (I := I) (∞ : WithTop ℕ∞) e
            (iterCov (I := I) g 4 Rm k)) := by
  classical
  induction k with
  | zero =>
      exact ⟨covariantFourTracePerm, rfl⟩
  | succ k ih =>
      obtain ⟨e, he⟩ := ih
      let cov := leviCivitaConnection (I := I) g
      have hmc : IsMetricCompatible (I := I) cov g := by
        exact leviCivitaConnection_isMetricCompatible (I := I) g
      have hRm := Metric.Convergence.iterCov_realizes (I := I) g Rm k
      have hreindex := TensorNabla.Naturality.totalNabla0SRealizes_domDomCongr (I := I) cov e _ _ hRm
      have htrace := nablaRealizes_metricTraceFirstTwo (I := I) (M := M)
        (s := 2 + k) cov g hmc _ _ hreindex
      rw [← he] at htrace
      have hric := Metric.Convergence.iterCov_realizes (I := I) g
        (metricTraceCovariantFourField (I := I) (M := M) g Rm) k
      have hout := TensorNabla.Naturality.totalNabla0SRealizes_unique (I := I) hric htrace
      refine ⟨(TensorNabla.Naturality.frontExtendEquiv e).trans (traceNablaShuffle (2 + k)), ?_⟩
      rw [← Tensor0SField.domDomCongr_trans]
      exact hout

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem iterRic_normSq_le
    (g : SmoothRiemannianMetric I M)
    (Rm : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4) (k : Nat) (x : M) :
    TensorInner.FiberMetric.normSq0S (I := I) g x (2 + k)
        (iterCov (I := I) g 2 (metricTraceCovariantFourField (I := I) (M := M) g Rm) k x) <=
      (Module.finrank Real E : Real) ^ ((2 + k) + 2) *
        TensorInner.FiberMetric.normSq0S (I := I) g x (4 + k) (iterCov (I := I) g 4 Rm k x) := by
  classical
  obtain ⟨e, he⟩ := exists_ric_trace (I := I) g Rm k
  rw [he]
  have htrace := trace_normSq_rank_le (I := I) g
    ((Tensor0SField.domDomCongr (I := I) (∞ : WithTop ℕ∞) e
      (iterCov (I := I) g 4 Rm k)) x)
  rw [Tensor0SField.domDomCongr_apply] at htrace
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro i j
    simpa [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h' i j
  have hperm :
      TensorInner.FiberMetric.normSq0S (I := I) g x ((2 + k) + 2)
          ((iterCov (I := I) g 4 Rm k x).domDomCongr e) =
        TensorInner.FiberMetric.normSq0S (I := I) g x (4 + k) (iterCov (I := I) g 4 Rm k x) :=
    TensorInner.Estimates.normSq0S_domDomCongr (I := I) g x basis hinv e
      (iterCov (I := I) g 4 Rm k x)
  rw [metricTraceFirstTwoField_apply]
  exact htrace.trans_eq
    (congrArg (fun z => (Module.finrank Real E : Real) ^ ((2 + k) + 2) * z) hperm)

end DifferentialGeometry.Geometry.Metric
