module

public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorCovariantDerivative
public import DifferentialGeometry.Geometry.Metric.Pullback.TimeTower

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

theorem mixedTensorJetNorm_pullbackCross [SigmaCompactSpace M]
    (Phi : M ≃ₘ⟮I, J⟯ N) {times : Set ℝ} (htimes : UniqueDiffOn ℝ times)
    (A : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (B : ℕ → ℝ → Tensor0SField (I := J) (M := N) (n := ∞) 2)
    (hA : ∀ q t, t ∈ times → ∀ x : M,
      HasDerivWithinAt (fun s => A q s x) (A (q + 1) t x) times t)
    (hB : ∀ q t, t ∈ times → ∀ y : N,
      HasDerivWithinAt (fun s => B q s y) (B (q + 1) t y) times t)
    (hzero : ∀ t ∈ times, ∀ x : M, ∀ v : Fin 2 → TangentSpace I x,
      A 0 t x v = B 0 t (Phi x) (fun q => mfderiv I J Phi x (v q)))
    (gcov gnorm : ℝ → SmoothRiemannianMetric J N)
    (a q : ℕ) {t : ℝ} (ht : t ∈ times) (x : M) :
    tensor02CovDerivNormWith a (A q t)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gcov t) Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gnorm t) Phi) x =
      tensor02CovDerivNormWith a (B q t) (gcov t) (gnorm t) (Phi x) :=
  tensor02CovDerivNormWith_pullbackCross (gcov t) (gnorm t) Phi (A q t) (B q t)
    (DifferentialGeometry.Geometry.Metric.Pullback.timeTensorJets_pullbackCross Phi htimes A B hA hB hzero q ht) a x

end DifferentialGeometry.Geometry.Metric.Convergence
