module

public import DifferentialGeometry.Geometry.Metric.Tensor.IsometryNorm
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens

public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff Topology
open TopologicalSpace
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N]

theorem covariantDerivative_norm_pullback
    (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞)) {U : Opens M}
    (hU : (U : Set M) ⊆ Φ.source)
    (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric I N)
    {r : ℕ}
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r)
    (B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := N) (n := (∞ : WithTop ℕ∞)) r)
    (hmetric : ∀ x ∈ (U : Set M), ∀ v w : TangentSpace I x,
      gM.inner x v w = gN.inner (Φ x) (mfderiv I I (Φ : M → N) x v)
        (mfderiv I I (Φ : M → N) x w))
    (hAB : ∀ x ∈ (U : Set M), ∀ v : Fin r → TangentSpace I x,
      A x v = B (Φ x) (fun q => mfderiv I I (Φ : M → N) x (v q)))
    (a : ℕ) (x : U) :
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gM (x : M) (r + a)
        (iterCov gM r A a (x : M))) =
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gN (Φ x) (r + a)
        (iterCov gN r B a (Φ x))) := by
  classical
  let W : Opens N := ⟨(Φ : M → N) '' (U : Set M), image_opens_isOpen Φ hU⟩
  let F : Diffeomorph I I U W (∞ : WithTop ℕ∞) :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hU
  have hF : ∀ (y : U) (v : TangentSpace I y),
      mfderiv I I (F : U → W) y v = mfderiv I I (Φ : M → N) (y : M) v :=
    fun y v => DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Φ hU y v
  have hmetric' : ∀ (y : U) (v w : TangentSpace I y),
      gM.inner (y : M) v w = gN.inner (F y : N)
        (mfderiv I I (F : U → W) y v) (mfderiv I I (F : U → W) y w) := by
    intro y v w
    rw [hF y v, hF y w]
    exact hmetric (y : M) y.2 v w
  have hAB' : ∀ (y : U) (v : Fin r → TangentSpace I y),
      A (y : M) v = B (F y : N)
        (fun q => mfderiv I I (F : U → W) y (v q)) := by
    intro y v
    rw [show (F y : N) = (Φ : M → N) (y : M) from rfl]
    rw [show (fun q => mfderiv I I (F : U → W) y (v q)) =
        (fun q => mfderiv I I (Φ : M → N) (y : M) (v q)) from
      funext fun q => hF y (v q)]
    exact hAB (y : M) y.2 v
  exact congrArg Real.sqrt
    (DifferentialGeometry.Geometry.Metric.Tensor.normSq0S_iterCov_of_metric_isometry_on_opens
      gM gN U W F hmetric' A B hAB' a x)

end Connection
end Geometry
end DifferentialGeometry
