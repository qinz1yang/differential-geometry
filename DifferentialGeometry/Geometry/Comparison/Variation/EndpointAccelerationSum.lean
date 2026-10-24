import Mathlib.Algebra.BigOperators.Fin
import DifferentialGeometry.Geometry.Comparison.Variation.EndpointAccelerationGerm
import DifferentialGeometry.Geometry.Comparison.Variation.EndpointGerms
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackLocalIsoDifferentiable
import DifferentialGeometry.Geometry.Comparison.Variation.EndpointAccelerationChain

open Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped BigOperators

universe uM uE uH

theorem sum_variation_acceleration_boundary_eq_zero
    {n : ℕ} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Fin (n + 1) → Type uM} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    (g : (i : Fin (n + 1)) → ℝ → SmoothRiemannianMetric I (M i))
    (a b : Fin (n + 1) → ℝ)
    (f : (i : Fin (n + 1)) → ℝ → ℝ → M i)
    (hf : ∀ i : Fin n, ContMDiffAt 𝓘(ℝ, ℝ) I 2
      (fun e => f i.castSucc e (b i.castSucc)) 0)
    (F : (i : Fin n) → PartialDiffeomorph I I (M i.castSucc) (M i.succ) ∞)
    (hmetric : ∀ (i : Fin n) (x : M i.castSucc), x ∈ (F i).source →
      ∀ V W : TangentSpace I x,
      (g i.castSucc (b i.castSucc)).inner x V W =
        (g i.succ (a i.succ)).inner (F i x)
          (mfderiv I I (F i : M i.castSucc → M i.succ) x V)
          (mfderiv I I (F i : M i.castSucc → M i.succ) x W))
    (hjoin : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i : Fin n,
      f i.castSucc e (b i.castSucc) ∈ (F i).source ∧
      F i (f i.castSucc e (b i.castSucc)) = f i.succ e (a i.succ))
    (hvelocity : ∀ i : Fin n,
      (mfderiv I I (F i : M i.castSucc → M i.succ) (f i.castSucc 0 (b i.castSucc))
        (mfderiv 𝓘(ℝ, ℝ) I (f i.castSucc 0) (b i.castSucc) 1) : E) =
          mfderiv 𝓘(ℝ, ℝ) I (f i.succ 0) (a i.succ) 1)
    (p : M 0) (hfirst : (fun e => f 0 e (a 0)) =ᶠ[𝓝 (0 : ℝ)] fun _ => p)
    (hlast : mfderiv 𝓘(ℝ, ℝ) I (f (Fin.last n) 0) (b (Fin.last n)) 1 = 0) :
    (∑ i : Fin (n + 1),
      ((g i (b i)).inner (f i 0 (b i))
        (covDerivAlong (I := I) (g i (b i)) (fun e => f i e (b i))
          (fun e => mfderiv 𝓘(ℝ, ℝ) I (fun z => f i z (b i)) e 1) 0)
        (mfderiv 𝓘(ℝ, ℝ) I (f i 0) (b i) 1) -
      (g i (a i)).inner (f i 0 (a i))
        (covDerivAlong (I := I) (g i (a i)) (fun e => f i e (a i))
          (fun e => mfderiv 𝓘(ℝ, ℝ) I (fun z => f i z (a i)) e 1) 0)
        (mfderiv 𝓘(ℝ, ℝ) I (f i 0) (a i) 1))) = 0 := by
  have hfirstA : centralVariationAcceleration (g 0 (a 0)) (f 0) (a 0) = 0 :=
    centralVariationAcceleration_eq_zero_of_eventually_constant
      (g 0 (a 0)) (f 0) (a 0) p hfirst
  have hsum := sum_variation_acceleration_boundary_eq_endpoints
    g a b f hf F hmetric hjoin hvelocity
  simpa only [hfirstA, hlast, map_zero, zero_apply, sub_self] using hsum

end DifferentialGeometry.Geometry.Riemannian.Variation
