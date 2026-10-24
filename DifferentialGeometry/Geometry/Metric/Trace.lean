import DifferentialGeometry.Geometry.Connection.MetricTrace.NormBound
import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Formula
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Defs
import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantFourTensor
import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.SlotPermutation
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Components
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian
import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.TensorField.Coordinates.Field
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle

open DifferentialGeometry.CheegerGromovCompactness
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
      let cov := leviCivitaConnectionOfMetric (I := I) g
      have hmc : IsMetricCompatible (I := I) cov g := by
        exact leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g
      have hRm := iterCov_realizes (I := I) g Rm k
      have hreindex := totalNabla0SRealizes_domDomCongr (I := I) cov e _ _ hRm
      have htrace := nablaRealizes_metricTraceFirstTwo (I := I) (M := M)
        (s := 2 + k) cov g hmc _ _ hreindex
      rw [← he] at htrace
      have hric := iterCov_realizes (I := I) g
        (metricTraceCovariantFourField (I := I) (M := M) g Rm) k
      have hout := Tensor0SBundle.totalNabla0SRealizes_unique (I := I) hric htrace
      refine ⟨(frontExtendEquiv e).trans (traceNablaShuffle (2 + k)), ?_⟩
      rw [← Tensor0SField.domDomCongr_trans]
      exact hout

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem iterRic_normSq_le
    (g : SmoothRiemannianMetric I M)
    (Rm : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4) (k : Nat) (x : M) :
    normSq0S (I := I) g x (2 + k)
        (iterCov (I := I) g 2 (metricTraceCovariantFourField (I := I) (M := M) g Rm) k x) <=
      (Module.finrank Real E : Real) ^ ((2 + k) + 2) *
        normSq0S (I := I) g x (4 + k) (iterCov (I := I) g 4 Rm k x) := by
  classical
  obtain ⟨e, he⟩ := exists_ric_trace (I := I) g Rm k
  rw [he]
  have htrace := trace_normSq_rank_le (I := I) g
    ((Tensor0SField.domDomCongr (I := I) (∞ : WithTop ℕ∞) e
      (iterCov (I := I) g 4 Rm k)) x)
  rw [Tensor0SField.domDomCongr_apply] at htrace
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g x
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h' i j
  have hperm :
      normSq0S (I := I) g x ((2 + k) + 2)
          ((iterCov (I := I) g 4 Rm k x).domDomCongr e) =
        normSq0S (I := I) g x (4 + k) (iterCov (I := I) g 4 Rm k x) :=
    normSq0S_domDomCongr (I := I) g x basis hinv e
      (iterCov (I := I) g 4 Rm k x)
  rw [metricTraceFirstTwoField_apply]
  exact htrace.trans_eq
    (congrArg (fun z => (Module.finrank Real E : Real) ^ ((2 + k) + 2) * z) hperm)

end DifferentialGeometry.RicciFlow
