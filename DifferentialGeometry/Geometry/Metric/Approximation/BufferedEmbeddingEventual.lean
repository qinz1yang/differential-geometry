module

public import DifferentialGeometry.Geometry.Metric.Approximation.BufferedEmbeddingBinding
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.EventualCurvatureBounds
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Metric Bundle
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric.Approximation

open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry (pullbackMetricCoefficients)
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing (chartCoeff)

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem eventually_buffered_embedding_of_eventual_curvature_bounds (k : ℕ) (hk : 2 ≤ k)
    {N : Type*} [MetricSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ N] [CompleteSpace N]
    {n : ℕ∞ω} (G : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) n
      (EuclideanSpace ℝ (Fin k)) (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) : N → Type _))
    (hn : (2 : ℕ∞ω) ≤ n)
    (hG : letI : RiemannianBundle
            (fun x : N => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) x) :=
          ⟨G.toRiemannianMetric⟩
      IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) N)
    {r₀ v₀ : ℝ} (hr₀ : 0 < r₀) (hv₀ : 0 < v₀)
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin k)) (X i)]
    [∀ i, IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (X i)]
    [∀ i, T2Space (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (X i))]
    [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (q : ∀ i, X i) (hvol : ∀ i, ENNReal.ofReal v₀ ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g i) (q i) r₀)
    (K : ℕ) (A : ℝ → ℝ)
    (hev : letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) :=
        ⟨by simpa using (show k ≠ 0 by omega)⟩
      ∀ R > 0, ∀ᶠ i in atTop, ∀ j ≤ K,
        ∀ y ∈ riemannianBallOf (g i) (q i) R, curvDerivNorm j (g i) y ≤ A R)
    (f : ∀ i, N → X i) (p : N) (hp : ∀ i, f i p = q i)
    (U : ℕ → Set N) (hUo : ∀ i, IsOpen (U i))
    (hUK : ∀ K : Set N, IsCompact K → ∀ᶠ i in atTop, K ⊆ U i)
    {m : ℕ} (hm : 3 ≤ m)
    (hf : ∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) m
      (f i) (U i))
    (hconv : ∀ (z : N) (K : Set (EuclideanSpace ℝ (Fin k))), IsCompact K →
      K ⊆ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) z).target →
      Analysis.Calculus.MapConvergence.MapCPConvergenceOn K 2
        (fun i => pullbackMetricCoefficients (g i)
          (f i ∘ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) z).symm))
        (chartCoeff G z))
    (hdist : ∀ S ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball p S, ∀ y ∈ ball p S,
      |dist (f i x) (f i y) - dist x y| < ε)
    {r R : ℝ} (hrR : r < R) :
    ∀ᶠ i in atTop,
      (∃ d : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
          N (X i) m,
        d.source = ball p R ∧ d.target = f i '' ball p R ∧ (d : N → X i) = f i) ∧
      ball (q i) r ⊆ f i '' ball p R := by
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) :=
    ⟨by simpa using (show k ≠ 0 by omega)⟩
  obtain ⟨A', hA'pos, -, hA'⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.exists_uniform_curvature_bound_of_eventual K g hmetric q A hev
  refine eventually_buffered_embedding_of_basepoint_volume k hk G hn hG hr₀ hv₀ g hmetric q hvol
    ?_ f p hp U hUo hUK hm hf hconv hdist hrR
  intro S
  have hS : (0 : ℝ) < max S 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨A' (max S 1), hA'pos _, fun i y hy => ?_⟩
  have hy' : y ∈ riemannianBallOf (g i) (q i) (max S 1) := by
    change riemannianEDistOf (g i) (q i) y < ENNReal.ofReal (max S 1)
    rw [hmetric, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff hS).2 (lt_of_lt_of_le (mem_ball.mp hy) (le_max_left _ _))
  exact hA' (max S 1) hS i 0 (Nat.zero_le K) y hy'

end DifferentialGeometry.Geometry.Metric.Approximation
