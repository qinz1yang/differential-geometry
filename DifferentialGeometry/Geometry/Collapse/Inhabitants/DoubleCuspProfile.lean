import DifferentialGeometry.Analysis.Calculus.Cutoff.IntervalProfiles
import DifferentialGeometry.Geometry.Curvature.Product
import DifferentialGeometry.Geometry.Hyperbolic.Cusp
import DifferentialGeometry.Geometry.Metric.AddCircle
import DifferentialGeometry.Topology.Manifold.AddCircle.Circle
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TorusMonodromy
import DifferentialGeometry.Geometry.Collapse.Inhabitants.CuspMetric
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import DifferentialGeometry.Topology.Manifold.Interval.Tangent
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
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

open Set Function DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Manifold.Interval
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

def doubleCuspLogProfile (r : ℝ) : ℝ :=
  -r / 2 + (r - 120) * (1 - Analysis.descendingIntervalProfile 119 121 r)

theorem doubleCuspLogProfile_smooth : ContDiff ℝ ∞ doubleCuspLogProfile :=
  (contDiff_id.neg.div_const 2).add ((contDiff_id.sub contDiff_const).mul
    (contDiff_const.sub (Analysis.contDiff_descendingIntervalProfile 119 121)))

theorem doubleCuspLogProfile_left {r : ℝ} (hr : r ≤ 119) :
    doubleCuspLogProfile r = -r / 2 := by
  rw [doubleCuspLogProfile, Analysis.descendingIntervalProfile_one (by norm_num) hr]
  ring

theorem doubleCuspLogProfile_right {r : ℝ} (hr : 121 ≤ r) :
    doubleCuspLogProfile r = -(240 - r) / 2 := by
  rw [doubleCuspLogProfile, Analysis.descendingIntervalProfile_zero (by norm_num) hr]
  ring

def doubleCuspWarp (a r : ℝ) : ℝ := a * Real.exp (doubleCuspLogProfile r)

theorem doubleCuspWarp_smooth (a : ℝ) : ContDiff ℝ ∞ (doubleCuspWarp a) :=
  contDiff_const.mul (Real.contDiff_exp.comp doubleCuspLogProfile_smooth)

theorem doubleCuspWarp_pos {a : ℝ} (ha : 0 < a) (r : ℝ) : 0 < doubleCuspWarp a r :=
  mul_pos ha (Real.exp_pos (doubleCuspLogProfile r))

def doubleCuspRealMetric (a : ℝ) (ha : 0 < a) :
    SmoothRiemannianMetric (𝓘(ℝ, ℝ).prod torusModel) (ℝ × Topology.Torus) :=
  (DifferentialGeometry.euclideanMetric (E := ℝ)).warpedProduct standardCuspTorusMetric
    (doubleCuspWarp a) (doubleCuspWarp_smooth a).contMDiff (doubleCuspWarp_pos ha)

def doubleCuspHeight (r : unitInterval) : ℝ := 240 * r.val

theorem doubleCuspHeight_smooth : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ doubleCuspHeight :=
  contMDiff_const.mul contMDiff_subtypeVal_Icc

theorem doubleCuspHeight_derivative (r : unitInterval) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) doubleCuspHeight r =
      (240 : ℝ) • mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) r :=
  (((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt
    (by simp)).hasMFDerivAt.const_smul (240 : ℝ)).mfderiv

theorem doubleCuspHeight_immersion (r : unitInterval) :
    Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) doubleCuspHeight r) := by
  rw [doubleCuspHeight_derivative]
  intro v w h
  apply (tangentCoordinateIcc r).injective
  rw [tangentCoordinateIcc_apply, tangentCoordinateIcc_apply]
  apply congrArg (NormedSpace.fromTangentSpace (r : ℝ))
  exact (smul_right_injective _ (by norm_num : (240 : ℝ) ≠ 0)) h

def doubleCuspCylinderCoordinate (p : Topology.Torus × unitInterval) : ℝ × Topology.Torus :=
  (doubleCuspHeight p.2, p.1)

theorem doubleCuspCylinderCoordinate_smooth :
    ContMDiff torusMonodromyCylinderModel (𝓘(ℝ, ℝ).prod torusModel) ∞
      doubleCuspCylinderCoordinate :=
  (doubleCuspHeight_smooth.comp contMDiff_snd).prodMk contMDiff_fst

theorem doubleCuspCylinderCoordinate_immersion (p : Topology.Torus × unitInterval) :
    Injective (mfderiv torusMonodromyCylinderModel (𝓘(ℝ, ℝ).prod torusModel)
      doubleCuspCylinderCoordinate p) := by
  change Injective (mfderiv torusMonodromyCylinderModel (𝓘(ℝ, ℝ).prod torusModel)
    (fun p : Topology.Torus × unitInterval => (doubleCuspHeight p.2, p.1)) p)
  have hd : mfderiv torusMonodromyCylinderModel (𝓘(ℝ, ℝ).prod torusModel)
      (fun p : Topology.Torus × unitInterval => (doubleCuspHeight p.2, p.1)) p = _ :=
    mfderiv_prodMk (I := torusMonodromyCylinderModel)
    ((doubleCuspHeight_smooth.comp contMDiff_snd).mdifferentiableAt (by simp))
    ((contMDiff_fst (n := ∞)).mdifferentiableAt (by simp)) (x := p)
  rw [hd]
  change Injective
    ((mfderiv torusMonodromyCylinderModel 𝓘(ℝ, ℝ)
      (doubleCuspHeight ∘ Prod.snd) p).prod
      (mfderiv torusMonodromyCylinderModel torusModel
        (Prod.fst : Topology.Torus × unitInterval → Topology.Torus) p))
  rw [mfderiv_comp p (doubleCuspHeight_smooth.mdifferentiableAt (by simp))
    mdifferentiableAt_snd, mfderiv_snd, mfderiv_fst]
  intro v w h
  exact Prod.ext (congrArg Prod.snd h)
    (doubleCuspHeight_immersion p.2 (congrArg Prod.fst h))

def doubleCuspCoordinate : (productSet.{u} 2) → ℝ × Topology.Torus :=
  doubleCuspCylinderCoordinate ∘ torusMonodromyPolarDiffeomorph.{u}

theorem doubleCuspCoordinate_smooth :
    ContMDiff (𝓡∂ 3) (𝓘(ℝ, ℝ).prod torusModel) ∞ doubleCuspCoordinate.{u} :=
  doubleCuspCylinderCoordinate_smooth.comp torusMonodromyPolarDiffeomorph.{u}.contMDiff

theorem doubleCuspCoordinate_immersion (p : (productSet.{u} 2)) :
    Injective (mfderiv (𝓡∂ 3) (𝓘(ℝ, ℝ).prod torusModel) doubleCuspCoordinate.{u} p) := by
  rw [doubleCuspCoordinate, mfderiv_comp p
    (doubleCuspCylinderCoordinate_smooth.mdifferentiableAt (by simp))
    (torusMonodromyPolarDiffeomorph.{u}.contMDiff.mdifferentiableAt (by simp))]
  apply (doubleCuspCylinderCoordinate_immersion _).comp
  rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe
    torusMonodromyPolarDiffeomorph.{u} (by simp)]
  exact (torusMonodromyPolarDiffeomorph.{u}.mfderivToContinuousLinearEquiv
    (by simp) p).injective

def doubleCuspMetric (a : ℝ) (ha : 0 < a) :
    SmoothRiemannianMetric (𝓡∂ 3) (productSet.{u} 2) :=
  (doubleCuspRealMetric a ha).pullback doubleCuspCoordinate.{u}
    doubleCuspCoordinate_smooth.{u} doubleCuspCoordinate_immersion.{u}

end DifferentialGeometry.Geometry.Collapse
