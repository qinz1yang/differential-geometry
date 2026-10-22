import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.GroupTheory.PushoutI
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Subpath
import DifferentialGeometry.Topology.Homology.IntegralChainMaps
import DifferentialGeometry.Topology.Homology.LowDegreeHurewiczNonvacuity
import DifferentialGeometry.Topology.ThreeManifold.StandardSphere

noncomputable section

universe u

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

theorem subsingleton_integralHomology_two_standardThreeSphereLift :
    Subsingleton
      (IntegralHomology DifferentialGeometry.Topology.standardThreeSphereLift.{u}.Carrier 2) :=
  DifferentialGeometry.Topology.subsingleton_integralSingularHomology_two_liftedHomotopySphere_two.{u}

end DifferentialGeometry.RicciFlow.Surgery.Topology
