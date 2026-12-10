module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric

public section


noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

attribute [local instance] Fintype.ofFinite


open scoped Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

section FixedDomain

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]

@[expose] def MetricUniformEquivalentOn
    (K : Set M)
    (gRef h : SmoothRiemannianMetric I M)
    (C : Real) : Prop :=
  1 <= C /\
    forall x : M, x ∈ K ->
      forall v : TangentSpace I x,
        C⁻¹ * gRef.inner x v v <= h.inner x v v /\
          h.inner x v v <= C * gRef.inner x v v

@[expose] def MetricUniformEquivalentOnWindow
    (K : Set M) (β ψ : Real)
    (gRef : SmoothRiemannianMetric I M)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (B : Real -> Real) : Prop :=
  forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
    MetricUniformEquivalentOn (I := I) K gRef (gSeq i t) (B t)

@[expose] def metricEquivalenceFactor (C A t t0 : Real) : Real :=
  C * Real.exp (2 * A * |t - t0|)

@[expose] noncomputable def metricCovDerivNorm
    (a : Nat) (h gRef : SmoothRiemannianMetric I M) (x : M) : Real :=
  Real.sqrt
    (TensorInner.FiberMetric.normSq0S (I := I) gRef x (a + 2)
      (metricCovDeriv (I := I) h gRef a x))

noncomputable def metricCovDerivNormWith
    (a : Nat) (h cov norm : SmoothRiemannianMetric I M) (x : M) : Real :=
  Real.sqrt
    (TensorInner.FiberMetric.normSq0S (I := I) norm x (a + 2)
      (metricCovDeriv (I := I) h cov a x))

@[expose] noncomputable def tensor02CovDeriv
    (A :
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (gRef : SmoothRiemannianMetric I M) :
    (a : Nat) ->
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (a + 2) :=
  Nat.rec
    (motive := fun a : Nat =>
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (a + 2))
    A
    (fun a Aprev => metricCovDerivStep (I := I) gRef a Aprev)

@[expose] noncomputable def tensor02CovDerivNormWith
    (a : Nat)
    (A :
      TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (cov norm : SmoothRiemannianMetric I M) (x : M) : Real :=
  Real.sqrt
    (TensorInner.FiberMetric.normSq0S (I := I) norm x (a + 2)
      (tensor02CovDeriv (I := I) A cov a x))

@[expose] noncomputable def metricCovDerivNormSupOn
    (K : Set M) (p : Nat)
    (h gRef : SmoothRiemannianMetric I M) : Real :=
  sSup {r : Real |
    exists a : Nat, a <= p ∧
      exists x : M, x ∈ K ∧
        metricCovDerivNorm (I := I) a h gRef x = r}

@[expose] def MetricCovDerivBoundOn
    (K : Set M) (p : Nat)
    (h gRef : SmoothRiemannianMetric I M)
    (C : Real) : Prop :=
  metricCovDerivNormSupOn (I := I) K p h gRef <= C

@[expose] def MetricCovDerivOrderBoundOn
    (K : Set M) (a : Nat)
    (h gRef : SmoothRiemannianMetric I M)
    (C : Real) : Prop :=
  forall x : M, x ∈ K -> metricCovDerivNorm (I := I) a h gRef x <= C

@[expose] def MetricCovDerivBoundsAtTimeOn
    (K : Set M) (t0 : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (C : Nat -> Real) : Prop :=
  forall i p : Nat, 0 < p ->
    MetricCovDerivBoundOn (I := I) K p (gSeq i t0) gRef (C p)

@[expose] def MetricCovDerivBoundsOnWindow
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (C : Nat -> Real) : Prop :=
  forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
    forall p : Nat, MetricCovDerivBoundOn (I := I) K p (gSeq i t) gRef (C p)

@[expose] def MetricCovDerivOrderBoundOnWindow
    (K : Set M) (β ψ : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (a : Nat) (C : Real) : Prop :=
  forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ ->
    MetricCovDerivOrderBoundOn (I := I) K a (gSeq i t) gRef C

@[expose] noncomputable def metricCovCumulativeConstant
    (C : Nat -> Real) (p : Nat) : Real :=
  (Finset.range (p + 1)).sup' (by
    refine ⟨0, ?_⟩
    simp) C

@[expose] noncomputable def lcMetricFamily
    (g : Real -> SmoothRiemannianMetric I M) :
    DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real where
  metric := g
  connection := fun t : Real =>
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) (g t)
  metricCompatible := fun t : Real =>
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
      (I := I) (g t)


end FixedDomain


end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
