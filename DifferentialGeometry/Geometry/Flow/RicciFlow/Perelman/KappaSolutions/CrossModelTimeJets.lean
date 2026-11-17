module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OpenChartTimeJets
public import DifferentialGeometry.Geometry.Metric.Pullback.TimeTower
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Set
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

private local instance timeTensorSourceC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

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
        (DifferentialGeometry.Diffeomorph.pullbackMetricCross (gcov t) Phi)
        (DifferentialGeometry.Diffeomorph.pullbackMetricCross (gnorm t) Phi) x =
      tensor02CovDerivNormWith a (B q t) (gcov t) (gnorm t) (Phi x) :=
  Geometry.Metric.Convergence.tensor02CovDerivNormWith_pullbackCross (gcov t) (gnorm t) Phi (A q t) (B q t)
    (DifferentialGeometry.Geometry.Metric.Pullback.timeTensorJets_pullbackCross Phi htimes A B hA hB hzero q ht) a x

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
