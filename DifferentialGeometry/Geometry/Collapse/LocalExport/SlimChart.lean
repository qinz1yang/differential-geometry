module

public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import Mathlib.Topology.UniformSpace.Dini
public import DifferentialGeometry.Topology.Ehresmann.RealSlabTrivialization
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Basic
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

structure SlimChart (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (Δ σ : ℝ)
    {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
    (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β) where
  coord : M → ℝ
  domain : Set M
  isOpen_domain : IsOpen domain
  closedBall_subset_domain : closedBall p (10 ^ 6 * Δ) ⊆ domain
  contMDiffOn_coord : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ coord domain
  coord_center : coord p = 0
  lipschitz : LipschitzWith (Real.toNNReal (1 + σ)) coord
  value : ∀ x ∈ ball p (10 ^ 6 * Δ), |coord x - (α.toFun x).fst| < Δ / 100
  test : ∀ x ∈ ball p (10 ^ 6 * Δ), ∀ x' ∈ ball p (10 ^ 6 * Δ / σ), 10 ^ 6 * Δ < dist x x' →
    ∀ w : TangentSpace I x, g.inner x w w = 1 →
    intrinsicGeodesic g hEnorm x w (dist x x') = x' →
    |mvfderiv (I := I) coord x w - ((α.toFun x').fst - (α.toFun x).fst) / dist x x'| < σ
  enclosure : ∀ x ∈ ball p (10 ^ 6 * Δ), |coord x| ≤ 905 * 10 ^ 3 * Δ →
    dist x p < 91 / 100 * (10 ^ 6 * Δ)
  derivative : ∀ x ∈ ball p (91 / 100 * (10 ^ 6 * Δ)), ∃ w : TangentSpace I x,
    g.inner x w w = 1 ∧ 3 / 4 < mvfderiv (I := I) coord x w
  surjective : Icc (-(905 * 10 ^ 3 * Δ)) (905 * 10 ^ 3 * Δ) ⊆ coord '' ball p (10 ^ 6 * Δ)
  regular : ∀ x ∈ ball p (10 ^ 6 * Δ), |coord x| < 905 * 10 ^ 3 * Δ →
    ∃ w : E, mfderiv I 𝓘(ℝ, ℝ) coord x w ≠ 0
  isProperMap : IsProperMap (realSlabMap (ball p (10 ^ 6 * Δ)) isOpen_ball coord
    lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ))
  trivial : ∀ R (hR : 0 < R) (hRr : R < 905 * 10 ^ 3 * Δ),
    let f := realSlabMap (ball p (10 ^ 6 * Δ)) isOpen_ball coord
      lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ)
    let y₀ : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ) (905 * 10 ^ 3 * Δ) :=
      ⟨0, DifferentialGeometry.Topology.FiberBundle.zero_mem_normedBallOpens (hR.trans hRr)⟩
    let _ := regularFiberChartedSpace f y₀
      (contMDiff_realSlabMap isOpen_ball
        (contMDiffOn_coord.mono (ball_subset_closedBall.trans closedBall_subset_domain)) _)
      (fun x _ ↦ surjective_mfderiv_realSlabMap isOpen_ball
        (contMDiffOn_coord.mono (ball_subset_closedBall.trans closedBall_subset_domain)) regular x)
    let U : TopologicalSpace.Opens (realSlabOpens (ball p (10 ^ 6 * Δ)) isOpen_ball coord
        lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ)) :=
      ⟨f ⁻¹' DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ) (905 * 10 ^ 3 * Δ) R,
        (DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ) (905 * 10 ^ 3 * Δ) R).isOpen.preimage
          (continuous_realSlabMap isOpen_ball _ _)⟩
    ∃ (hy : y₀ ∈ DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ) (905 * 10 ^ 3 * Δ) R) (Θ : Diffeomorph
        (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ).prod 𝓘(ℝ, ℝ)) I
        ({x // f x = y₀} × DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ) (905 * 10 ^ 3 * Δ) R) U ∞),
      (∀ q, f (Θ q).1 = q.2.1) ∧ (∀ x, (Θ (x, ⟨y₀, hy⟩)).1 = x.1)
  cutoff : M → ℝ
  contMDiff_cutoff : ContMDiff I 𝓘(ℝ, ℝ) ∞ cutoff
  hasCompactSupport_cutoff : HasCompactSupport cutoff
  cutoff_mem_Icc : ∀ x, cutoff x ∈ Icc (0 : ℝ) 1
  cutoff_eq_one : ∀ x ∈ ball p (10 ^ 6 * Δ), |coord x| ≤ 8 * 10 ^ 5 * Δ → cutoff x = 1
  cutoff_ne_zero : ∀ x, cutoff x ≠ 0 → x ∈ ball p (10 ^ 6 * Δ) ∧ |coord x| < 89 * 10 ^ 4 * Δ
  tsupport_cutoff : tsupport cutoff ⊆
    {x | dist x p ≤ 91 / 100 * (10 ^ 6 * Δ) ∧ |coord x| ≤ 89 * 10 ^ 4 * Δ}

end DifferentialGeometry.Geometry.Collapse
