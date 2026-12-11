module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation


open _root_.Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

section FixedDomain

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]

section MapLevel

variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N]
variable [T2Space N] [IsManifold I ∞ N] [SigmaCompactSpace N]

structure SmoothPullbackMetricTensor
    (Phi : M -> N) (h : SmoothRiemannianMetric I N) where
  tensor :
    TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2
  tensor_apply :
    forall x : M, forall v : Fin 2 -> TangentSpace I x,
      tensor x v =
        h.inner (Phi x)
          (mfderiv I I Phi x (v 0))
          (mfderiv I I Phi x (v 1))

structure MapMetricApproximation
    (K : Set M) (eps : Real) (p : Nat)
    (Phi : M -> N)
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) where
  eps_pos : 0 < eps
  eps_lt_one : eps < 1
  smooth : ContMDiff I I (∞ : WithTop ℕ∞) Phi
  pullbackTensor : SmoothPullbackMetricTensor (I := I) Phi h
  c0_small :
    forall x : M, x ∈ K ->
      DifferentialGeometry.Geometry.Metric.Convergence.metricTensorErrorNorm (I := I) pullbackTensor.tensor g x <= eps
  cov_deriv_small :
    forall a : Nat, 1 <= a -> a <= p ->
      forall x : M, x ∈ K ->
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) a pullbackTensor.tensor g g x <= eps

structure DiffeomorphMetricApproximation
    (K : Set M) (L : Set N) (eps : Real) (p : Nat)
    (Phi : M ≃ₘ⟮I, I⟯ N)
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) where
  forward : MapMetricApproximation (I := I) K eps p (Phi : M -> N) g h
  reverse : MapMetricApproximation (I := I) L eps p (Phi.symm : N -> M) h g

structure MapMetricApproximationOn
    (K : Set M) (eps : Real) (p : Nat)
    (Phi : M -> N)
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) where
  eps_pos : 0 < eps
  eps_lt_one : eps < 1
  smoothOn : ContMDiffOn I I (∞ : WithTop ℕ∞) Phi K
  pullback :
    TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2
  pullback_apply :
    forall x : M, x ∈ K -> forall v : Fin 2 -> TangentSpace I x,
      pullback x v =
        h.inner (Phi x)
          (mfderiv I I Phi x (v 0))
          (mfderiv I I Phi x (v 1))
  c0_small :
    forall x : M, x ∈ K ->
      DifferentialGeometry.Geometry.Metric.Convergence.metricTensorErrorNorm (I := I) pullback g x <= eps
  cov_deriv_small :
    forall a : Nat, 1 <= a -> a <= p ->
      forall x : M, x ∈ K ->
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) a pullback g g x <= eps

structure PartialDiffeomorphMetricApproximation
    (K : Set M) (eps : Real) (p : Nat)
    (Phi : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) where
  source_sub : K ⊆ Phi.source
  forward : MapMetricApproximationOn (I := I) K eps p (Phi : M -> N) g h
  reverse : MapMetricApproximationOn (I := I) ((Phi : M -> N) '' K) eps p (Phi.symm : N -> M) h g

structure MapMetricApproximationBoundsOn
    (K : Set M) (c0 cov : Real) (p : Nat)
    (Phi : M -> N)
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) where
  c0_nonneg : 0 <= c0
  cov_nonneg : 0 <= cov
  smoothOn : ContMDiffOn I I (∞ : WithTop ℕ∞) Phi K
  pullback :
    TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2
  pullback_apply :
    forall x : M, x ∈ K -> forall v : Fin 2 -> TangentSpace I x,
      pullback x v =
        h.inner (Phi x)
          (mfderiv I I Phi x (v 0))
          (mfderiv I I Phi x (v 1))
  c0_small :
    forall x : M, x ∈ K ->
      DifferentialGeometry.Geometry.Metric.Convergence.metricTensorErrorNorm (I := I) pullback g x <= c0
  cov_small :
    forall a : Nat, 1 <= a -> a <= p ->
      forall x : M, x ∈ K ->
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) a pullback g g x <= cov

def MapMetricApproximationBoundsOn.toMetricApproximation
    {K : Set M} {c0 cov eps : Real} {p : Nat} {Phi : M -> N}
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
    (D : MapMetricApproximationBoundsOn (I := I) K c0 cov p Phi g h)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hc0 : c0 <= eps) (hcov : cov <= eps) :
    MapMetricApproximationOn (I := I) K eps p Phi g h where
  eps_pos := heps0
  eps_lt_one := heps1
  smoothOn := D.smoothOn
  pullback := D.pullback
  pullback_apply := D.pullback_apply
  c0_small := fun x hx => le_trans (D.c0_small x hx) hc0
  cov_deriv_small := fun a h1 h2 x hx =>
    le_trans (D.cov_small a h1 h2 x hx) hcov

def MapMetricApproximationBoundsOn.toZeroOrderMetricApproximation
    {K : Set M} {c0 cov eps : ℝ} {p : ℕ} {Phi : M → N}
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
    (D : MapMetricApproximationBoundsOn (I := I) K c0 cov p Phi g h)
    (heps0 : 0 < eps) (heps1 : eps < 1) (hc0 : c0 ≤ eps) :
    MapMetricApproximationOn (I := I) K eps 0 Phi g h where
  eps_pos := heps0
  eps_lt_one := heps1
  smoothOn := D.smoothOn
  pullback := D.pullback
  pullback_apply := D.pullback_apply
  c0_small := fun x hx => (D.c0_small x hx).trans hc0
  cov_deriv_small := fun a ha hzero => False.elim (by omega)

structure PartialDiffeomorphMetricApproximationBounds
    (K : Set M) (c0 cov : Real) (p : Nat)
    (Phi : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) where
  source_sub : K ⊆ Phi.source
  forward : MapMetricApproximationBoundsOn (I := I) K c0 cov p (Phi : M -> N) g h
  reverse : MapMetricApproximationBoundsOn (I := I) ((Phi : M -> N) '' K) c0 cov p (Phi.symm : N -> M) h g

def PartialDiffeomorphMetricApproximationBounds.toMetricApproximation
    {K : Set M} {c0 cov eps : Real} {p : Nat}
    {Phi : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞)}
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
    (D : PartialDiffeomorphMetricApproximationBounds (I := I) K c0 cov p Phi g h)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hc0 : c0 <= eps) (hcov : cov <= eps) :
    PartialDiffeomorphMetricApproximation (I := I) K eps p Phi g h where
  source_sub := D.source_sub
  forward := D.forward.toMetricApproximation heps0 heps1 hc0 hcov
  reverse := D.reverse.toMetricApproximation heps0 heps1 hc0 hcov

def PartialDiffeomorphMetricApproximationBounds.toZeroOrderMetricApproximation
    {K : Set M} {c0 cov eps : ℝ} {p : ℕ}
    {Phi : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞)}
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
    (D : PartialDiffeomorphMetricApproximationBounds (I := I) K c0 cov p Phi g h)
    (heps0 : 0 < eps) (heps1 : eps < 1) (hc0 : c0 ≤ eps) :
    PartialDiffeomorphMetricApproximation (I := I) K eps 0 Phi g h where
  source_sub := D.source_sub
  forward := D.forward.toZeroOrderMetricApproximation heps0 heps1 hc0
  reverse := D.reverse.toZeroOrderMetricApproximation heps0 heps1 hc0

def MapMetricApproximationOn.toSeparateBounds
    {K : Set M} {eps : Real} {p : Nat} {Phi : M -> N}
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
    (D : MapMetricApproximationOn (I := I) K eps p Phi g h) :
    MapMetricApproximationBoundsOn (I := I) K eps eps p Phi g h where
  c0_nonneg := le_of_lt D.eps_pos
  cov_nonneg := le_of_lt D.eps_pos
  smoothOn := D.smoothOn
  pullback := D.pullback
  pullback_apply := D.pullback_apply
  c0_small := D.c0_small
  cov_small := D.cov_deriv_small

def PartialDiffeomorphMetricApproximation.toSeparateBounds
    {K : Set M} {eps : Real} {p : Nat}
    {Phi : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞)}
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
    (D : PartialDiffeomorphMetricApproximation (I := I) K eps p Phi g h) :
    PartialDiffeomorphMetricApproximationBounds (I := I) K eps eps p Phi g h where
  source_sub := D.source_sub
  forward := D.forward.toSeparateBounds
  reverse := D.reverse.toSeparateBounds

end MapLevel

end FixedDomain


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation
