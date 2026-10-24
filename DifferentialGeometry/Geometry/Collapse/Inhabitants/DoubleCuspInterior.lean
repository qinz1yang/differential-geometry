import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspProfile
import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Topology.Manifold.ImmersionInterior
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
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
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Gradient.Basic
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Finset.Interval
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Nonsingular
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
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.OfCompactT2

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

@[reducible] def doubleCuspInteriorDomain : TopologicalSpace.Opens (productSet.{u} 2) :=
  ⟨(𝓡∂ 3).interior (productSet.{u} 2), (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)⟩

def doubleCuspInteriorCoordinate : doubleCuspInteriorDomain.{u} → ℝ × Topology.Torus :=
  fun x => doubleCuspCoordinate x.val

theorem doubleCuspInteriorCoordinate_localDiffeomorph :
    IsLocalDiffeomorph (𝓡∂ 3) (𝓘(ℝ, ℝ).prod torusModel) ∞
      doubleCuspInteriorCoordinate.{u} := by
  apply isLocalDiffeomorph_restrict_open doubleCuspInteriorDomain.{u}
  intro p
  apply isLocalDiffeomorphAt_of_isInteriorPoint_of_injective_mfderiv
    doubleCuspCoordinate_smooth.{u}
  · exact p.property
  · simp
  · exact doubleCuspCoordinate_immersion.{u} p.val

private theorem doubleCuspInteriorCoordinate_derivative
    (x : doubleCuspInteriorDomain.{u}) (v : TangentSpace (𝓡∂ 3) x) :
    mfderiv (𝓡∂ 3) (𝓘(ℝ, ℝ).prod torusModel) doubleCuspInteriorCoordinate.{u} x v =
      mfderiv (𝓡∂ 3) (𝓘(ℝ, ℝ).prod torusModel) doubleCuspCoordinate.{u} x.val v := by
  change mfderiv (𝓡∂ 3) (𝓘(ℝ, ℝ).prod torusModel)
    (doubleCuspCoordinate.{u} ∘ Subtype.val) x v = _
  rw [mfderiv_comp x (doubleCuspCoordinate_smooth.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := (𝓡∂ 3)) (n := ∞)).mdifferentiableAt (by simp))]
  change mfderiv (𝓡∂ 3) (𝓘(ℝ, ℝ).prod torusModel) doubleCuspCoordinate.{u} x.val
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) Subtype.val x v) = _
  rw [mfderiv_subtype_val_apply]

private theorem doubleCuspInterior_metric_eq (a : ℝ) (ha : 0 < a) :
    localPullMetric (doubleCuspMetric.{u} a ha)
        (Subtype.val : doubleCuspInteriorDomain.{u} → productSet.{u} 2)
        (isLocalDiffeomorph_subtype_val doubleCuspInteriorDomain.{u}) =
      localPullMetric (doubleCuspRealMetric a ha) doubleCuspInteriorCoordinate.{u}
        doubleCuspInteriorCoordinate_localDiffeomorph.{u} := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner, localPullMetric_inner,
    mfderiv_subtype_val_apply, mfderiv_subtype_val_apply,
    doubleCuspInteriorCoordinate_derivative, doubleCuspInteriorCoordinate_derivative]
  rfl

theorem doubleCuspMetric_sectional_interior (a : ℝ) (ha : 0 < a) (C : ℝ)
    (hC : ∀ q : ℝ × Topology.Torus, SectionalBoundedBelowAt (doubleCuspRealMetric a ha) q (-C))
    (p : productSet.{u} 2) (hp : p ∈ annulusCircleCarrier.{u}.interior) :
    SectionalBoundedBelowAt (doubleCuspMetric.{u} a ha) p (-C) := by
  change (𝓡∂ 3).IsInteriorPoint p at hp
  let x : doubleCuspInteriorDomain.{u} := ⟨p, hp⟩
  intro v w
  let vv : TangentSpace (𝓡∂ 3) x := v
  let ww : TangentSpace (𝓡∂ 3) x := w
  have h1 := metricRm04StandardAt_localPullMetric (doubleCuspMetric.{u} a ha)
    (Subtype.val : doubleCuspInteriorDomain.{u} → productSet.{u} 2)
    (isLocalDiffeomorph_subtype_val doubleCuspInteriorDomain.{u}) x vv ww ww vv
  have h2 := metricRm04StandardAt_localPullMetric (doubleCuspRealMetric a ha)
    doubleCuspInteriorCoordinate.{u} doubleCuspInteriorCoordinate_localDiffeomorph.{u}
    x vv ww ww vv
  have heq := congrArg (fun g => metricRm04StandardAt g x vv ww ww vv)
    (doubleCuspInterior_metric_eq a ha)
  have hcurv := (h1.symm.trans heq).trans h2
  simp only [mfderiv_subtype_val_apply, doubleCuspInteriorCoordinate_derivative] at hcurv
  have hcx : doubleCuspInteriorCoordinate x = doubleCuspCoordinate.{u} p := rfl
  rw [hcx] at hcurv
  rw [hcurv]
  change (-C) * ((doubleCuspMetric.{u} a ha).inner p v v *
    (doubleCuspMetric.{u} a ha).inner p w w -
    (doubleCuspMetric.{u} a ha).inner p v w ^ 2) ≤ _
  simpa only [doubleCuspMetric, SmoothRiemannianMetric.pullback_inner] using
    hC (doubleCuspCoordinate.{u} p)
      (mfderiv (𝓡∂ 3) (𝓘(ℝ, ℝ).prod torusModel) doubleCuspCoordinate.{u} p v)
      (mfderiv (𝓡∂ 3) (𝓘(ℝ, ℝ).prod torusModel) doubleCuspCoordinate.{u} p w)

end DifferentialGeometry.Geometry.Collapse
