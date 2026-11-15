module

public import DifferentialGeometry.Topology.ThreeManifold.RelativeBallReplacement
public import DifferentialGeometry.Geometry.Neck.CapRegionStructure
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Gluing
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.Sheaves.EtaleSpace
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.Dini

@[expose] public section

noncomputable section

open Set Metric Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck


universe u

variable {Z M : Type u} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z] [T3Space Z]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [T2Space M]

theorem CapCore.nonempty_ball_replacement
    {Ω : Set Z} (cap : CapCore Ω)
    (b : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ThreeSpace Z ∞)
    (P : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Z M ∞)
    (G : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ThreeSpace M ∞)
    (hb : closedBall (0 : ThreeSpace) 1 ⊆ b.source)
    (hG : closedBall (0 : ThreeSpace) 1 ⊆ G.source)
    (hbΩ : b '' closedBall (0 : ThreeSpace) 1 ⊆ interior Ω)
    (hP : Ω \ b '' Metric.ball (0 : ThreeSpace) 1 ⊆ P.source)
    (hboundary : P '' (b '' sphere (0 : ThreeSpace) 1) = G '' sphere (0 : ThreeSpace) 1)
    (hinter : P '' (Ω \ b '' Metric.ball (0 : ThreeSpace) 1) ∩ G '' closedBall (0 : ThreeSpace) 1 ⊆
      G '' sphere (0 : ThreeSpace) 1) :
    Nonempty (CapCore (P '' (Ω \ b '' Metric.ball (0 : ThreeSpace) 1) ∪
      G '' closedBall (0 : ThreeSpace) 1)) ∧
      ∃ (J : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Z M ∞)
        (D : Diffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ThreeSpace ThreeSpace ∞),
        Ω ⊆ J.source ∧
        J '' Ω = P '' (Ω \ b '' Metric.ball (0 : ThreeSpace) 1) ∪ G '' closedBall (0 : ThreeSpace) 1 ∧
        D '' closedBall (0 : ThreeSpace) 1 = closedBall (0 : ThreeSpace) 1 ∧
        (∀ z ∈ closedBall (0 : ThreeSpace) 1, J (b z) = G (D z)) ∧
        ∃ O : Set Z, IsOpen O ∧ Ω \ b '' Metric.ball (0 : ThreeSpace) 1 ⊆ O ∧
          O ⊆ P.source ∧ EqOn J P O := by
  obtain ⟨J, D, hJ, hJimage, hD, hcap, O, hO, hKO, hOP, hJP⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_ball_replacement_eqOn_complement
      b P G hb hG cap.isCompact_carrier hbΩ hP hboundary hinter
  refine ⟨?_, J, D, hJ, hJimage, hD, hcap, O, hO, hKO, hOP, hJP⟩
  rw [← hJimage]
  exact cap.image_of_partialDiffeomorph J hJ

end DifferentialGeometry.Geometry.Neck

section

open Set Metric Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck


universe u
variable {Z M : Type u} {ι : Type*}
  [TopologicalSpace Z] [ChartedSpace ThreeSpace Z] [T3Space Z]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [T2Space M]

theorem CapCore.nonempty_finite_ball_replacement
    {Ω : Set Z} (cap : CapCore Ω) (s : Finset ι)
    (b : ι → PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ThreeSpace Z ∞)
    (G : ι → PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ThreeSpace M ∞)
    (hb : ∀ i ∈ s, closedBall (0 : ThreeSpace) 1 ⊆ (b i).source)
    (hG : ∀ i ∈ s, closedBall (0 : ThreeSpace) 1 ⊆ (G i).source)
    (hbΩ : ∀ i ∈ s, b i '' closedBall (0 : ThreeSpace) 1 ⊆ interior Ω)
    (hdisb : (s : Set ι).Pairwise (fun i j => Disjoint
      (b i '' closedBall (0 : ThreeSpace) 1) (b j '' closedBall (0 : ThreeSpace) 1)))
    (hdisG : (s : Set ι).Pairwise (fun i j => Disjoint
      (G i '' closedBall (0 : ThreeSpace) 1) (G j '' closedBall (0 : ThreeSpace) 1)))
    (P : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Z M ∞)
    (hP : Ω \ ⋃ i ∈ s, b i '' Metric.ball (0 : ThreeSpace) 1 ⊆ P.source)
    (hboundary : ∀ i ∈ s,
      P '' (b i '' sphere (0 : ThreeSpace) 1) = G i '' sphere (0 : ThreeSpace) 1)
    (hinter : ∀ i ∈ s, P '' (Ω \ ⋃ j ∈ s, b j '' Metric.ball (0 : ThreeSpace) 1) ∩
      G i '' closedBall (0 : ThreeSpace) 1 ⊆ G i '' sphere (0 : ThreeSpace) 1) :
    Nonempty (CapCore (P '' (Ω \ ⋃ i ∈ s, b i '' Metric.ball (0 : ThreeSpace) 1) ∪
      ⋃ i ∈ s, G i '' closedBall (0 : ThreeSpace) 1)) ∧
      ∃ J : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Z M ∞,
        Ω ⊆ J.source ∧
        J '' Ω = P '' (Ω \ ⋃ i ∈ s, b i '' Metric.ball (0 : ThreeSpace) 1) ∪
          ⋃ i ∈ s, G i '' closedBall (0 : ThreeSpace) 1 ∧
        (∀ i ∈ s, ∃ D : ThreeSpace ≃ₘ[ℝ] ThreeSpace,
          D '' closedBall (0 : ThreeSpace) 1 = closedBall (0 : ThreeSpace) 1 ∧
          ∀ z ∈ closedBall (0 : ThreeSpace) 1, J (b i z) = G i (D z)) ∧
        ∃ O : Set Z, IsOpen O ∧ (Ω \ ⋃ i ∈ s, b i '' Metric.ball (0 : ThreeSpace) 1) ⊆ O ∧
          O ⊆ P.source ∧ EqOn J P O := by
  obtain ⟨J,hJ,himage,hballs,O,hO,hKO,hOP,hJP⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_finite_ball_replacement_eqOn_complement
      s b G hb hG cap.isCompact_carrier hbΩ hdisb hdisG P hP hboundary hinter
  refine ⟨?_,J,hJ,himage,hballs,O,hO,hKO,hOP,hJP⟩
  rw [← himage]
  exact cap.image_of_partialDiffeomorph J hJ

end DifferentialGeometry.Geometry.Neck

end
