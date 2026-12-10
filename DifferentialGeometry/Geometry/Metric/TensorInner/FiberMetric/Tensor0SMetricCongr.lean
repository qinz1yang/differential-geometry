module

public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem inner0S_identity_eq_sum {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis (Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (A B : TensorField.Tensor0SSpace s I x) :
    inner0S (I := I) g x s A B =
      ∑ slots : Fin s -> Idx,
        TensorField.Coordinates.component0S (I := I) basis A slots * TensorField.Coordinates.component0S (I := I) basis B slots := by
  rw [inner0S_eq_coord (I := I) g x s basis (Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) hinv,
    Tensor0S.Coordinates.coordInner0S_identity_eq_sum (I := I) (x := x) s A B basis]
  apply Finset.sum_congr rfl
  intro slots _
  rfl

theorem inner0S_domDomCongr {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M) {s s' : Nat}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis (Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (e : Fin s ≃ Fin s') (A B : TensorField.Tensor0SSpace s I x) :
    inner0S (I := I) g x s' (A.domDomCongr e) (B.domDomCongr e) =
      inner0S (I := I) g x s A B := by
  classical
  rw [inner0S_identity_eq_sum (I := I) g x s' basis hinv,
    inner0S_identity_eq_sum (I := I) g x s basis hinv]
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Idx)) _ _ ?_
  intro w
  simp only [TensorField.Coordinates.component0S_apply, Equiv.arrowCongr_apply, Equiv.symm_symm,
    Equiv.coe_refl, Function.comp, id_eq]
  rfl

theorem inner0S_eq_of_inner_eq (g h : SmoothRiemannianMetric I M) (x : M)
    (hgh : ∀ v w : TangentSpace I x, g.inner x v w = h.inner x v w) :
    ∀ (s : Nat) (A B : TensorField.Tensor0SSpace s I x), inner0S (I := I) g x s A B =
      inner0S (I := I) h x s A B := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro A B
    rcases s with _ | _ | s
    · exact rfl
    · change TensorInner.Cotangent.cotangentInner (I := I) g x A B = TensorInner.Cotangent.cotangentInner (I := I) h x A B
      have hsharp : (TensorInner.Fiber.tangentMetricData (I := I) g x).metric.sharp =
          (TensorInner.Fiber.tangentMetricData (I := I) h x).metric.sharp := by
        have hflat : (TensorInner.Fiber.tangentMetricData (I := I) g x).metric.flat =
            (TensorInner.Fiber.tangentMetricData (I := I) h x).metric.flat := by
          refine LinearEquiv.ext fun v => LinearMap.ext fun w => ?_
          rw [← MetricFiberData.inner_apply, ← MetricFiberData.inner_apply,
            TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner (TensorInner.Fiber.tangentMetricData (I := I) g x) v w,
            TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner (TensorInner.Fiber.tangentMetricData (I := I) h x) v w]
          exact hgh v w
        rw [MetricFiberData.sharp, MetricFiberData.sharp, hflat]
      rw [TensorInner.Cotangent.cotangentInner, TensorInner.Cotangent.cotangentInner, TensorInner.Cotangent.cotangentSharpLinear, TensorInner.Cotangent.cotangentSharpLinear, hsharp]
      exact hgh _ _
    · have hD : ∀ (P Q : TensorField.Tensor0SSpace (s + 1) I x),
          (tensor0SMetricData (I := I) g x (s + 1)).inner P Q =
            (tensor0SMetricData (I := I) h x (s + 1)).inner P Q :=
        ih (s + 1) (by omega)
      have hDt : ∀ (P Q : TangentSpace I x),
          (TensorInner.Fiber.tangentMetricData (I := I) g x).metric.inner P Q =
            (TensorInner.Fiber.tangentMetricData (I := I) h x).metric.inner P Q := by
        intro P Q
        rw [TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner (TensorInner.Fiber.tangentMetricData (I := I) g x) P Q,
          TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner (TensorInner.Fiber.tangentMetricData (I := I) h x) P Q]
        exact hgh P Q
      simp only [inner0S, tensor0SMetricData, tensor0SMetricStep, MetricFiberData.pullback_inner]
      exact MetricFiberData.homCLM_inner_congr_of_inner_eq _ _ _ _ hDt hD _ _


end DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
