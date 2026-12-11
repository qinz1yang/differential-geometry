module

public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S


open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

section FixedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem normSq0S_restrictOpen_apply
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    [T2Space U] (s : Nat) (x : U)
    (A : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := U) s x) :
    FiberMetric.normSq0S (I := I) (M := U) (g.restrictOpen (I := I) U) x s A =
      FiberMetric.normSq0S (I := I) (M := M) g (x : M) s A := by
  classical
  obtain ⟨basis, hON⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) (M := M) g (x : M)
  have hONU :
      ∀ i j,
        (g.restrictOpen (I := I) U).inner x (basis i) (basis j) =
          if i = j then (1 : Real) else 0 := by
    intro i j
    exact hON i j
  have hinvU :
      TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := U)
        (g.restrictOpen (I := I) U) x basis
        (Coordinates.identityInvMetric
          (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' :=
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
        (I := I) (M := U) (g.restrictOpen (I := I) U) basis hONU
    change TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := U)
      (g.restrictOpen (I := I) U) x basis
        (fun a k => if a = k then (1 : Real) else 0)
    exact h'
  have hinvM :
      TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M)
        g (x : M) basis
        (Coordinates.identityInvMetric
          (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
    change TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M)
      g (x : M) basis (fun a k => if a = k then (1 : Real) else 0)
    exact h'
  rw [Coordinates.normSq0S_identity_eq_sum_sq
      (I := I) (M := U) (g.restrictOpen (I := I) U) x s basis hinvU A,
    Coordinates.normSq0S_identity_eq_sum_sq
      (I := I) (M := M) g (x : M) s basis hinvM A]
  rfl

end FixedManifold


end DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S
