import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscarded
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceFormCovering
import DifferentialGeometry.Geometry.Curvature.Metric.Conditions
import DifferentialGeometry.Topology.Manifold.Background
import DifferentialGeometry.Topology.Manifold.ClosedOriented
import DifferentialGeometry.Topology.ThreeManifold.StandardFactors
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
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Nth
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature (admitsConstantPositiveSectionalCurvature)
open DifferentialGeometry.Topology (ClosedOrientedManifold ConnectedClosedOrientedManifold
  finiteConnectedSum isSphereTwoTimesCircleFactor isStandardFactor
  isStandardFactor_of_isSphereTwoTimesCircleFactor)

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry in
theorem isStandardFactor_of_admitsConstantPositiveSectionalCurvature
    {M : ConnectedClosedOrientedManifold.{u} 3}
    (hM : admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := M.Carrier)) :
    isStandardFactor M :=
  hM.elim fun g hg => Or.inl
    (exists_orientedDiffeomorph_sphericalSpaceForm_of_constantPositiveSectionalCurvature
      M g hg)

namespace RetainedCoreObservationTower

end RetainedCoreObservationTower

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology

end DifferentialGeometry.RicciFlow.Surgery
