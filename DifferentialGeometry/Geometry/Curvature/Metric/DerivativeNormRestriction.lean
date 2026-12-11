module

public import DifferentialGeometry.Geometry.Curvature.EmbeddingCurvatureJets
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormTensor
public import DifferentialGeometry.Geometry.Curvature.RicciRestriction

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature.RicciRestriction
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

theorem curvatureDerivativeNorm_of_injective_local_isometry [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f)
    (hmetric : ∀ (x : M) (v w : TangentSpace I x),
      g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    (k : ℕ) (x : M) :
    curvatureDerivativeNorm g k x = curvatureDerivativeNorm h k (f x) := by
  simpa only [curvatureDerivativeNorm, tensor0SFiberNorm,
    iteratedMetricCovariantDerivative_metricRm04At_eq_iteratedCurvatureTensor, iteratedCurvatureTensor_eq_iterCov] using
    curvature_jets_of_injective_local_isometry g h f hf hinj hmetric k x

theorem curvatureDerivativeNorm_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (k : ℕ) (x : U) :
    curvatureDerivativeNorm (g.restrictOpen U) k x = curvatureDerivativeNorm g k (x : M) := by
  have hRm : metricRm04 (g.restrictOpen U) = restrictOpen0S 4 (V := U) (metricRm04 g) := by
    apply DFunLike.ext
    intro y
    apply TensorField.tensor0SSpace_ext (I := I) 4 y
    intro slots
    change metricRm04 (g.restrictOpen U) y slots = metricRm04 g (y : M) slots
    simpa only [mfderiv_subtype_val_apply] using metricRm04_restrictOpen_eval g U y slots
  simp only [curvatureDerivativeNorm, tensor0SFiberNorm,
    iteratedMetricCovariantDerivative_metricRm04At_eq_iteratedCurvatureTensor, iteratedCurvatureTensor_eq_iterCov]
  rw [hRm, DifferentialGeometry.Geometry.Metric.Tensor.iter_cov_restrict_open]
  exact congrArg Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_restrictOpen_apply g U (4 + k) x _)

theorem curvatureDerivativeNorm_of_isometricOnOpen [SigmaCompactSpace M]
    (g₁ : SmoothRiemannianMetric I M)
    (h₁ : SmoothRiemannianMetric J N) (Φ : PartialDiffeomorph I J M N ∞)
    (S : TopologicalSpace.Opens M) (hSs : (S : Set M) ⊆ Φ.source)
    (hiso : ∀ x ∈ S, ∀ v w : TangentSpace I x,
      g₁.inner x v w = h₁.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    (k : ℕ) {x : M} (hx : x ∈ S) :
    curvatureDerivativeNorm g₁ k x = curvatureDerivativeNorm h₁ k (Φ x) := by
  have : SigmaCompactSpace S := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I S.isOpen)
  have hf : IsLocalDiffeomorph I J ∞ (fun y : S => Φ y.val) :=
    isLocalDiffeomorph_restrict_open S (fun y => Φ.isLocalDiffeomorphAt I J ∞ (hSs y.2))
  have hinj : Function.Injective (fun y : S => Φ y.val) := fun a b hab =>
    Subtype.ext (Φ.injOn (hSs a.2) (hSs b.2) hab)
  have hd : ∀ (y : S) (v : TangentSpace I y),
      mfderiv I J (fun y : S => Φ y.val) y v = mfderiv I J Φ y.val v := by
    intro y v
    have hΦd : MDifferentiableAt I J Φ y.val :=
      (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (hSs y.2))).mdifferentiableAt
        (by decide)
    have hval : MDifferentiableAt I I (Subtype.val : S → M) y :=
      ((contMDiff_subtype_val (I := I) (U := S)).contMDiffAt).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hcomp := mfderiv_comp (I' := I) y hΦd hval
    change mfderiv I J (Φ ∘ Subtype.val) y v = _
    rw [hcomp, ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
  have hmet : ∀ (y : S) (v w : TangentSpace I y),
      (g₁.restrictOpen S).inner y v w =
        h₁.inner ((fun y : S => Φ y.val) y) (mfderiv I J (fun y : S => Φ y.val) y v)
          (mfderiv I J (fun y : S => Φ y.val) y w) := by
    intro y v w
    rw [hd y v, hd y w]
    exact hiso y.val y.2 v w
  have h1 := curvatureDerivativeNorm_of_injective_local_isometry (g₁.restrictOpen S) h₁
    (fun y : S => Φ y.val) hf hinj hmet k ⟨x, hx⟩
  refine Eq.trans ?_ h1
  symm
  apply curvatureDerivativeNorm_restrictOpen

end DifferentialGeometry.Geometry.Curvature
