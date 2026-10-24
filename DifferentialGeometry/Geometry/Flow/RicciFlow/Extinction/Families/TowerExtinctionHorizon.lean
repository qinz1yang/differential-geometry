import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Analysis.ODE.ScalarThreshold
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Nth
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.PushoutI
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Ascoli

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Extinction.Families

universe u

namespace ObservedHistory

end ObservedHistory

namespace ObservationTower

end ObservationTower

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Extinction.Families

theorem exists_pos_nat_gt_extinctionThreshold {c A : ℝ} :
    ∃ n : ℕ, 0 < n ∧ extinctionThreshold c A < (n : ℝ) := by
  refine ⟨Nat.ceil (extinctionThreshold c A) + 1, Nat.succ_pos _, ?_⟩
  have h1 : extinctionThreshold c A ≤ ((Nat.ceil (extinctionThreshold c A) : ℕ) : ℝ) :=
    Nat.le_ceil _
  have h2 : ((Nat.ceil (extinctionThreshold c A) : ℕ) : ℝ) <
      ((Nat.ceil (extinctionThreshold c A) + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  linarith

end DifferentialGeometry.RicciFlow.Extinction.Families
