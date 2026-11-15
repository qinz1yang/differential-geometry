module

public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle MeasureTheory
open DifferentialGeometry.Topology.Manifold
open scoped _root_.Manifold ContDiff ENNReal

universe u

abbrev _root_.DifferentialGeometry.Topology.Manifold.ThreeSpaceModel := ThreeModel
abbrev _root_.DifferentialGeometry.Geometry.Neck.Cylinder := Sphere 2 × ℝ

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

def _root_.DifferentialGeometry.Geometry.Metric.metricDistance (g : SmoothRiemannianMetric ThreeSpaceModel M) (x y : M) : ℝ :=
  (riemannianEDistOf (I := ThreeSpaceModel) g x y).toReal

structure _root_.DifferentialGeometry.Geometry.Neck.CompactDomain (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M] where
  carrier : Set M
  compact : IsCompact carrier
  connected : IsConnected carrier
  regular_closed : closure (interior carrier) = carrier
  boundary_chart : ∀ x ∈ frontier carrier,
    ∃ F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel M ThreeSpace ∞,
      x ∈ F.source ∧ (F x) 0 = 0 ∧
      ∀ y ∈ F.source, (y ∈ carrier ↔ (F y) 0 ≤ 0)

structure _root_.DifferentialGeometry.Geometry.Metric.Comparison.MetricComparisonOn
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (h : ℝ → SmoothRiemannianMetric J N) (g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M)
    (F : N → M) (U : Set N) (times : Set ℝ) (order : ℕ) (eps : ℝ) where
  pullback : ℝ → Tensor0SField (I := J) (M := N) (n := ∞) 2
  pullback_eq : ∀ s, ∀ y ∈ U, ∀ (v : Fin 2 → TangentSpace J y),
    pullback s y v = (g s).inner (F y)
      (mfderiv J ThreeSpaceModel F y (v 0)) (mfderiv J ThreeSpaceModel F y (v 1))
  jet : ℕ → ℝ → Tensor0SField (I := J) (M := N) (n := ∞) 2
  jet_zero : ∀ s y v,
    jet 0 s y v = pullback s y v - (h s).inner y (v 0) (v 1)
  jet_succ : ∀ b s, s ∈ times → ∀ y ∈ U, ∀ v,
    jet (b + 1) s y v = derivWithin (fun a => jet b a y v) times s
  equivalence : ∀ s ∈ times, ∀ y ∈ U, ∀ v : TangentSpace J y,
    (1 - eps) * (h s).inner y v v ≤ pullback s y (fun _ => v) ∧
      pullback s y (fun _ => v) ≤ (1 + eps) * (h s).inner y v v
  close : ∀ a b, a + 2 * b ≤ order → ∀ s ∈ times, ∀ y ∈ U,
    tensor02CovDerivNormWith (I := J) a (jet b s) (h s) (h s) y ≤ eps

structure _root_.DifferentialGeometry.Geometry.Neck.ProjectivePresentation
    (Z : Type*) [TopologicalSpace Z] [ChartedSpace ThreeSpace Z] where
  quotient : Sphere 3 → Z
  smooth : ContMDiff (𝓡 3) ThreeSpaceModel ∞ quotient
  onto : Function.Surjective quotient
  fibers : ∀ a b : Sphere 3,
    quotient a = quotient b ↔ a = b ∨ (a : EuclideanSpace ℝ (Fin 4)) = -(b : EuclideanSpace ℝ (Fin 4))
  local_diffeo : ∀ a, Function.Bijective (mfderiv (𝓡 3) ThreeSpaceModel quotient a)

inductive _root_.DifferentialGeometry.Geometry.Neck.CapCore (X : Set M) : Type (u + 1)
  | ball (F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace M ∞)
      (contains : Metric.closedBall (0 : ThreeSpace) 1 ⊆ F.source)
      (image_eq : F '' Metric.closedBall (0 : ThreeSpace) 1 = X) : CapCore X
  | projective (Z : Type u) [TopologicalSpace Z] [ChartedSpace ThreeSpace Z]
      [IsManifold ThreeSpaceModel ∞ Z] [T2Space Z] [CompactSpace Z]
      (presentation : DifferentialGeometry.Geometry.Neck.ProjectivePresentation Z)
      (ball : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace Z ∞)
      (contains_ball : Metric.closedBall (0 : ThreeSpace) 2 ⊆ ball.source)
      (F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel Z M ∞)
      (contains : (ball '' Metric.ball (0 : ThreeSpace) 1)ᶜ ⊆ F.source)
      (image_eq : F '' (ball '' Metric.ball (0 : ThreeSpace) 1)ᶜ = X) : CapCore X

inductive _root_.DifferentialGeometry.Geometry.Neck.PositiveComponent (U : Set M) : Type (u + 1)
  | sphere (F : PartialDiffeomorph (𝓡 3) ThreeSpaceModel (Sphere 3) M ∞)
      (source_eq : F.source = Set.univ) (target_eq : F.target = U) : PositiveComponent U
  | projective (Z : Type u) [TopologicalSpace Z] [ChartedSpace ThreeSpace Z]
      [IsManifold ThreeSpaceModel ∞ Z] [T2Space Z] [CompactSpace Z]
      (presentation : DifferentialGeometry.Geometry.Neck.ProjectivePresentation Z)
      (F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel Z M ∞)
      (source_eq : F.source = Set.univ) (target_eq : F.target = U) : PositiveComponent U

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
