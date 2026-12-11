module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative


open scoped Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Connection

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

section FixedDomain

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
private theorem covDeriv_self_one (g : SmoothRiemannianMetric I M) :
    metricCovDeriv (I := I) g g 1 = 0 := by
  refine DFunLike.ext _ _ (fun x => ?_)
  refine ContinuousMultilinearMap.ext (fun slots => ?_)
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (slots 0)
  have hcons : Fin.cons (X x) (Fin.tail slots) = slots := by
    rw [hX]
    exact Fin.cons_self_tail slots
  have h1 := metricCovDeriv_one_apply_section (I := I) g g X x (Fin.tail slots)
  have h0 : TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2
      (leviCivitaConnection (I := I) g) X
      (metricCovDeriv (I := I) g g 0) x = 0 := by
    have hbase : metricCovDeriv (I := I) g g 0
        = MetricCompatibility.Tensor.metricTensorField (I := I) g := rfl
    rw [hbase]
    exact MetricCompatibility.Tensor.nabla_metric_zero (I := I)
      (leviCivitaConnection (I := I) g) g
      (leviCivitaConnection_isMetricCompatible (I := I) g) X x
  calc metricCovDeriv (I := I) g g 1 x slots
      = metricCovDeriv (I := I) g g 1 x (Fin.cons (X x) (Fin.tail slots)) := by rw [hcons]
    _ = TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g) X
          (metricCovDeriv (I := I) g g 0) x (Fin.tail slots) := h1
    _ = 0 := by rw [h0]; rfl
    _ = (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (1 + 2)) x slots := rfl

omit [SigmaCompactSpace M] in
theorem covDeriv_self_succ (g : SmoothRiemannianMetric I M) (a : Nat) :
    metricCovDeriv (I := I) g g (a + 1) = 0 := by
  induction a with
  | zero => exact covDeriv_self_one (I := I) g
  | succ n ih =>
      rw [metricCovDeriv_succ, ih]
      have hz := metricCovDerivStep_smul (I := I) g (0 : Real) (n + 1)
        (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (n + 1 + 2))
      rw [zero_smul, zero_smul] at hz
      exact hz

omit [SigmaCompactSpace M] in
theorem covNorm_self_succ (g : SmoothRiemannianMetric I M) (a : Nat) (x : M) :
    Bounds.metricCovDerivNorm (I := I) (a + 1) g g x = 0 := by
  have h := covDeriv_self_succ (I := I) g a
  simp only [Bounds.metricCovDerivNorm]
  have hx0 : metricCovDeriv (I := I) g g (a + 1) x
      = (0 : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) (a + 1 + 2) x) := by
    rw [h]; rfl
  rw [hx0]
  have hzero : (0 : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (a + 1 + 2) x)
      = (0 : Real) • (0 : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) (a + 1 + 2) x) := (zero_smul _ _).symm
  rw [hzero, TensorInner.Tensor0S.sqrt_normSq0S_smul]
  simp

end FixedDomain


end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
