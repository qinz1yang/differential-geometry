module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence


open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M]

noncomputable def metricTensorErrorNorm
    (A :
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (g : SmoothRiemannianMetric I M) (x : M) : Real :=
  Real.sqrt
    (TensorInner.FiberMetric.normSq0S (I := I) g x 2
      (A x - Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g x))

noncomputable def metricDiffCovDerivAt
    (a : Nat) (gk gInf gRef : SmoothRiemannianMetric I M) (x : M) :
    TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (a + 2) x :=
  Convergence.CovariantDerivative.metricCovDeriv (I := I) gk gRef a x -
    Convergence.CovariantDerivative.metricCovDeriv (I := I) gInf gRef a x

noncomputable def metricDerivNorm
    (a : Nat) (gk gInf gRef : SmoothRiemannianMetric I M) (x : M) : Real :=
  Real.sqrt
    (TensorInner.FiberMetric.normSq0S (I := I) gRef x (a + 2)
      (metricDiffCovDerivAt (I := I) a gk gInf gRef x))

noncomputable def metricDerivNormSupOn
    (K : Set M) (p : Nat)
    (gk gInf gRef : SmoothRiemannianMetric I M) : Real :=
  sSup {r : Real |
    exists a : Nat, a <= p ∧
      exists x : M, x ∈ K ∧
        metricDerivNorm (I := I) a gk gInf gRef x = r}

omit [FiniteDimensional Real E] [SigmaCompactSpace M] in
theorem derivNorm_congr_left
    [Module.Finite Real E]
    [IsManifold I 1 M] [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (a : Nat) (g₁ g₂ gI gRef : SmoothRiemannianMetric I M) (x : M)
    (h : Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g₁
      = Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g₂) :
    metricDerivNorm (I := I) a g₁ gI gRef x = metricDerivNorm (I := I) a g₂ gI gRef x := by
  unfold metricDerivNorm metricDiffCovDerivAt Convergence.CovariantDerivative.metricCovDeriv
  rw [h]

omit [FiniteDimensional Real E] [SigmaCompactSpace M] in
theorem supOn_congr_left
    [Module.Finite Real E]
    (K : Set M) (p : Nat) (g₁ g₂ gI gRef : SmoothRiemannianMetric I M)
    (h : forall x, x ∈ K -> forall a : Nat, a <= p ->
      metricDerivNorm (I := I) a g₁ gI gRef x = metricDerivNorm (I := I) a g₂ gI gRef x) :
    metricDerivNormSupOn (I := I) K p g₁ gI gRef
      = metricDerivNormSupOn (I := I) K p g₂ gI gRef := by
  unfold metricDerivNormSupOn
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, x, hx, rfl⟩
    exact ⟨a, ha, x, hx, (h x hx a ha).symm⟩
  · rintro ⟨a, ha, x, hx, rfl⟩
    exact ⟨a, ha, x, hx, h x hx a ha⟩

def MetricCPConvergenceOn
    (K : Set M) (p : Nat)
    (gSeq : Nat -> SmoothRiemannianMetric I M)
    (gInf gRef : SmoothRiemannianMetric I M) : Prop :=
  forall ε : Real, 0 < ε ->
    exists k0 : Nat, forall k : Nat, k0 <= k ->
      metricDerivNormSupOn (I := I) K p (gSeq k) gInf gRef < ε

def MetricCInfConvergenceOn
    (K : Set M)
    (gSeq : Nat -> SmoothRiemannianMetric I M)
    (gInf gRef : SmoothRiemannianMetric I M) : Prop :=
  forall p : Nat, MetricCPConvergenceOn (I := I) K p gSeq gInf gRef

def MetricCInfConvergenceOnCompacts
    (gSeq : Nat -> SmoothRiemannianMetric I M)
    (gInf gRef : SmoothRiemannianMetric I M) : Prop :=
  forall K : Set M, forall _hK : IsCompact K,
    MetricCInfConvergenceOn (I := I) K gSeq gInf gRef

structure MetricCInfConvergence
    (I : ModelWithCorners Real E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [IsManifold I ∞ M]
    where
  gSeq : Nat -> SmoothRiemannianMetric I M
  gInf : SmoothRiemannianMetric I M
  gRef : SmoothRiemannianMetric I M
  converges : MetricCInfConvergenceOnCompacts (I := I) gSeq gInf gRef

omit [SigmaCompactSpace M] in
theorem metricDerivNorm_self_eq_zero
    (g : SmoothRiemannianMetric I M) (a : Nat) (x : M) :
    metricDerivNorm (I := I) a g g g x = 0 := by
  rw [metricDerivNorm, metricDiffCovDerivAt, sub_self]
  simp [TensorInner.FiberMetric.normSq0S, TensorInner.FiberMetric.inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner]

omit [SigmaCompactSpace M] in
theorem metricDerivNormSupOn_self_le_zero
    (K : Set M) (p : Nat) (g : SmoothRiemannianMetric I M) :
    metricDerivNormSupOn (I := I) K p g g g ≤ 0 := by
  rw [metricDerivNormSupOn]
  exact Real.sSup_le (by
    rintro r ⟨a, _ha, x, _hx, rfl⟩
    rw [metricDerivNorm_self_eq_zero]) le_rfl


end DifferentialGeometry.Geometry.Metric.Convergence

namespace DifferentialGeometry.Geometry.Metric.Convergence

open scoped Manifold ContDiff

theorem metricDerivNormSupOn_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (K : Set M) (p : ℕ) (gk gInf gRef : SmoothRiemannianMetric I M) :
    0 ≤ metricDerivNormSupOn K p gk gInf gRef := by
  rw [metricDerivNormSupOn]
  exact Real.sSup_nonneg (by rintro r ⟨a, ha, x, hx, rfl⟩; rw [metricDerivNorm]; positivity)

end DifferentialGeometry.Geometry.Metric.Convergence
