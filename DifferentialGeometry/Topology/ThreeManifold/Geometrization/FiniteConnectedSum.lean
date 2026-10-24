import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphereExample
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteCongruence
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.RiemannMapping
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Visible
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Nth
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Dynamics.Flow
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Order.Bounds.Lattice
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Gluing
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.NatEmbedding
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.UniformSpace.OfCompactT2

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

def GeometrizationCertificate.connectedSum
    {M N : ConnectedClosedOrientedManifold.{u} 3}
    (C : GeometrizationCertificate M) (D : GeometrizationCertificate N) :
    GeometrizationCertificate (DifferentialGeometry.Topology.connectedSum M N) := by
  let L := C.primeData.factors
  let K := D.primeData.factors
  let e := (finiteConnectedSum_append_orientedDiffeomorph L K).some
  let f := (connectedSumOrientedTransport_holds
    (finiteConnectedSum L) M (finiteConnectedSum K) N
    ⟨C.primeData.reconstruction⟩ ⟨D.primeData.reconstruction⟩).some
  refine {
    primeData := {
      factors := L ++ K
      factors_nonempty := by
        intro h
        exact C.primeData.factors_nonempty (List.append_eq_nil_iff.mp h).1
      prime := by
        intro P hP
        rcases List.mem_append.mp hP with hP | hP
        · exact C.primeData.prime P hP
        · exact D.primeData.prime P hP
      reconstruction := e.trans f }
    geometricFactors := ?_ }
  intro i
  by_cases hi : i.val < L.length
  · have he : (L ++ K).get i = L.get ⟨i.val, hi⟩ := by
      simp only [List.get_eq_getElem, List.getElem_append_left hi]
    exact he.symm ▸ C.geometricFactors ⟨i.val, hi⟩
  · have hj : i.val - L.length < K.length := by
      have := i.isLt
      simp only [List.length_append] at this
      omega
    have he : (L ++ K).get i = K.get ⟨i.val - L.length, hj⟩ := by
      simp only [List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_gt hi)]
    exact he.symm ▸ D.geometricFactors ⟨i.val - L.length, hj⟩

theorem geometrizes_connectedSum
    {M N : ConnectedClosedOrientedManifold.{u} 3}
    (hM : Geometrizes M) (hN : Geometrizes N) :
    Geometrizes (connectedSum M N) := by
  obtain ⟨C⟩ := hM
  obtain ⟨D⟩ := hN
  exact ⟨C.connectedSum D⟩

def MarkedFactorReconstruction (M : ConnectedClosedOrientedManifold.{u} 3)
    (L : List (ConnectedClosedOrientedManifold.{u} 3)) : Prop :=
  Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
    (finiteConnectedSum L).toClosedOrientedManifold M.toClosedOrientedManifold)

end DifferentialGeometry.Topology.ThreeManifold
