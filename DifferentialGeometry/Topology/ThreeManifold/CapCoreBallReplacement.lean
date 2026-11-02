import DifferentialGeometry.Topology.ThreeManifold.RelativeBallReplacement
import DifferentialGeometry.Geometry.Neck.CapRegionStructure
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Topology.Homotopy.LoopModel
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.PushoutI
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Gluing
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.Dini

noncomputable section

open Set Metric Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

variable {Z M : Type u} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z] [T3Space Z]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [T2Space M]

theorem CapCore.nonempty_ball_replacement
    {Ω : Set Z} (cap : CapCore Ω)
    (b : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace Z ∞)
    (P : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel Z M ∞)
    (G : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace M ∞)
    (hb : closedBall (0 : ThreeSpace) 1 ⊆ b.source)
    (hG : closedBall (0 : ThreeSpace) 1 ⊆ G.source)
    (hbΩ : b '' closedBall (0 : ThreeSpace) 1 ⊆ interior Ω)
    (hP : Ω \ b '' Metric.ball (0 : ThreeSpace) 1 ⊆ P.source)
    (hboundary : P '' (b '' sphere (0 : ThreeSpace) 1) = G '' sphere (0 : ThreeSpace) 1)
    (hinter : P '' (Ω \ b '' Metric.ball (0 : ThreeSpace) 1) ∩ G '' closedBall (0 : ThreeSpace) 1 ⊆
      G '' sphere (0 : ThreeSpace) 1) :
    Nonempty (CapCore (P '' (Ω \ b '' Metric.ball (0 : ThreeSpace) 1) ∪
      G '' closedBall (0 : ThreeSpace) 1)) ∧
      ∃ (J : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel Z M ∞)
        (D : Diffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace ThreeSpace ∞),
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

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

section

open Set Metric Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u
variable {Z M : Type u} {ι : Type*}
  [TopologicalSpace Z] [ChartedSpace ThreeSpace Z] [T3Space Z]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [T2Space M]

theorem CapCore.nonempty_finite_ball_replacement
    {Ω : Set Z} (cap : CapCore Ω) (s : Finset ι)
    (b : ι → PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace Z ∞)
    (G : ι → PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace M ∞)
    (hb : ∀ i ∈ s, closedBall (0 : ThreeSpace) 1 ⊆ (b i).source)
    (hG : ∀ i ∈ s, closedBall (0 : ThreeSpace) 1 ⊆ (G i).source)
    (hbΩ : ∀ i ∈ s, b i '' closedBall (0 : ThreeSpace) 1 ⊆ interior Ω)
    (hdisb : (s : Set ι).Pairwise (fun i j => Disjoint
      (b i '' closedBall (0 : ThreeSpace) 1) (b j '' closedBall (0 : ThreeSpace) 1)))
    (hdisG : (s : Set ι).Pairwise (fun i j => Disjoint
      (G i '' closedBall (0 : ThreeSpace) 1) (G j '' closedBall (0 : ThreeSpace) 1)))
    (P : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel Z M ∞)
    (hP : Ω \ ⋃ i ∈ s, b i '' Metric.ball (0 : ThreeSpace) 1 ⊆ P.source)
    (hboundary : ∀ i ∈ s,
      P '' (b i '' sphere (0 : ThreeSpace) 1) = G i '' sphere (0 : ThreeSpace) 1)
    (hinter : ∀ i ∈ s, P '' (Ω \ ⋃ j ∈ s, b j '' Metric.ball (0 : ThreeSpace) 1) ∩
      G i '' closedBall (0 : ThreeSpace) 1 ⊆ G i '' sphere (0 : ThreeSpace) 1) :
    Nonempty (CapCore (P '' (Ω \ ⋃ i ∈ s, b i '' Metric.ball (0 : ThreeSpace) 1) ∪
      ⋃ i ∈ s, G i '' closedBall (0 : ThreeSpace) 1)) ∧
      ∃ J : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel Z M ∞,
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

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
