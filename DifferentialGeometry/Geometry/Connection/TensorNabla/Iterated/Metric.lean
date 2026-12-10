module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Scalar
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Telescoping
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric

@[expose] public section

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.TensorNabla Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [completeSpaceE : CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

include completeSpaceE in
def metricCovariantDerivative (g : SmoothRiemannianMetric I M) (s : ℕ)
    (T : (x : M) → Tensor0SSpace s I x) (x : M) : Tensor0SSpace (s + 1) I x := by
  letI := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (s + 1)
  exact (trivializationAt (Tensor0SModel (s + 1) ℝ E)
    (fun x => Tensor0SSpace (s + 1) I x) x).symm x
    (Iterated.totalCovDerivTensor0SModelAt (𝕜 := ℝ) (E := E) s
      (fderivWithin ℝ
        (tensor0SModelInChart (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s x T)
        (Set.range I) (extChartAt I x x))
      (connectionEndomorphismInChartL (𝕜 := ℝ) (I := I) (leviCivitaConnection g) x
        (extChartAt I x x))
      (tensor0SModelAt (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s x x (T x)))

def iteratedMetricCovariantDerivative (g : SmoothRiemannianMetric I M) (s : ℕ)
    (T : (x : M) → Tensor0SSpace s I x) :
    (k : ℕ) → (x : M) → Tensor0SSpace (s + k) I x
  | 0 => T
  | k + 1 => metricCovariantDerivative g (s + k) (iteratedMetricCovariantDerivative g s T k)

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem covariantDerivativeStep_metricTensorField_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible cov g) :
    covariantDerivativeStep cov hcov 2 (MetricCompatibility.Tensor.metricTensorField g) = 0 := by
  refine DFunLike.ext _ _ (fun x => ?_)
  refine TensorField.tensor0SSpace_ext (I := I) 3 x (fun slots => ?_)
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (slots 0)
  have hslots : slots = Fin.cons (X x) (Fin.tail slots) := by
    rw [hX]
    exact (Fin.cons_self_tail slots).symm
  rw [hslots, covariantDerivativeStep_apply,
    Iterated.totalNabla0SFun_apply_section]
  rw [MetricCompatibility.Tensor.nabla_metric_zero (I := I) cov g hmc X x]
  rfl

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem covariantDerivativeStep_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (s : ℕ) :
    covariantDerivativeStep cov hcov s
        (0 : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
          (n := (∞ : WithTop ℕ∞)) s) = 0 := by
  have h := (covariantDerivativeStep_add (I := I) cov hcov s 0 0).symm
  rw [add_zero] at h
  have h2 : covariantDerivativeStep (I := I) cov hcov s 0 +
      covariantDerivativeStep (I := I) cov hcov s 0 =
      covariantDerivativeStep (I := I) cov hcov s 0 + 0 := by
    rw [add_zero]
    exact h
  exact add_left_cancel h2

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem iteratedCovariantDerivative_metricTensorField_succ_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M) (hmc : IsMetricCompatible cov g) (a : ℕ) :
    iteratedCovariantDerivative cov hcov 2 (MetricCompatibility.Tensor.metricTensorField g) (a + 1) = 0 := by
  induction a with
  | zero =>
      rw [show (0 + 1 : ℕ) = 1 from rfl, iteratedCovariantDerivative_succ]
      simpa using covariantDerivativeStep_metricTensorField_eq_zero cov hcov g hmc
  | succ a ih =>
      rw [show a + 1 + 1 = (a + 1) + 1 by omega,
        iteratedCovariantDerivative_succ, ih, covariantDerivativeStep_zero]

end DifferentialGeometry.Geometry.Connection
