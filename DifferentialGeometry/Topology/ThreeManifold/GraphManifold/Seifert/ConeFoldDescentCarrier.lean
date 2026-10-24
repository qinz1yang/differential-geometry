import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledCarrier
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Interior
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
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.UniformSpace.OfCompactT2

set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

def descentCarrier (c : ConeFilling) : CompactCarrier.{u} := c.filledCarrier

namespace ConeFilling

variable (c : ConeFilling)

def carrierVal (x : (descentCarrier.{u} c).Carrier) : PlaneLift.{u} × Circle :=
  Subtype.val (show c.filledSet.{u} from x)

theorem mem_pieceInterior_iff (x : (descentCarrier.{u} c).Carrier) :
    x ∈ (descentCarrier.{u} c).pieceInterior ⊤ ↔
      ConeFilling.filledFunction (c.conePoint (c.carrierVal x)) < 0 := by
  change (True ∧ (𝓡∂ 3).IsInteriorPoint (show c.filledSet.{u} from x)) ↔ _
  rw [true_and]
  exact c.filledSet_isInteriorPoint_iff _

def toDescentInterior {x : PlaneLift.{u} × Circle}
    (hx : ConeFilling.filledFunction (c.conePoint x) < 0) :
    (descentCarrier.{u} c).pieceInterior ⊤ :=
  ⟨show c.filledSet.{u} from ⟨x, hx.le⟩, (c.mem_pieceInterior_iff _).2 hx⟩

def descentIncl (y : (descentCarrier.{u} c).pieceInterior ⊤) : PlaneLift.{u} × Circle :=
  c.carrierVal y

theorem descentIncl_toDescentInterior {x : PlaneLift.{u} × Circle}
    (hx : ConeFilling.filledFunction (c.conePoint x) < 0) :
    c.descentIncl (c.toDescentInterior hx) = x :=
  rfl

theorem filledFunction_descentIncl (y : (descentCarrier.{u} c).pieceInterior ⊤) :
    ConeFilling.filledFunction (c.conePoint (c.descentIncl y)) < 0 :=
  (c.mem_pieceInterior_iff _).1 y.2

theorem descentIncl_injective : Function.Injective c.descentIncl.{u} := by
  intro y y' h
  exact Subtype.ext (Subtype.ext h)

theorem toDescentInterior_descentIncl (y : (descentCarrier.{u} c).pieceInterior ⊤) :
    c.toDescentInterior (c.filledFunction_descentIncl y) = y :=
  c.descentIncl_injective rfl

theorem isInducing_descentIncl : Topology.IsInducing c.descentIncl.{u} :=
  (Topology.IsInducing.subtypeVal (t := c.filledSet.{u})).comp
    (Topology.IsInducing.subtypeVal
      (t := ((descentCarrier.{u} c).pieceInterior ⊤ : Set (descentCarrier.{u} c).Carrier)))

theorem continuous_descentIncl : Continuous c.descentIncl.{u} :=
  c.isInducing_descentIncl.continuous

theorem mem_interior_filledSet {x : PlaneLift.{u} × Circle}
    (hx : ConeFilling.filledFunction (c.conePoint x) < 0) : x ∈ interior c.filledSet := by
  have ho : IsOpen {x : PlaneLift.{u} × Circle |
      ConeFilling.filledFunction (c.conePoint x) < 0} :=
    isOpen_lt c.contMDiff_filledFunction_conePoint.continuous continuous_const
  exact interior_maximal (t := {x : PlaneLift.{u} × Circle |
      ConeFilling.filledFunction (c.conePoint x) < 0})
    (fun x (hx : ConeFilling.filledFunction (c.conePoint x) < 0) => hx.le) ho hx

theorem isLocalDiffeomorph_descentIncl :
    letI := Manifold.interiorChartedSpace (descentCarrier.{u} c).model ∞
      (M := (descentCarrier.{u} c).pieceInterior ⊤)
    IsLocalDiffeomorph (𝓡 3) PlaneCircleModel ∞ c.descentIncl.{u} := by
  let _ := Manifold.interiorChartedSpace (descentCarrier.{u} c).model ∞
      (M := (descentCarrier.{u} c).pieceInterior ⊤)
  intro y
  have h1 := (Manifold.interiorAtlasDiffeomorph (descentCarrier.{u} c).model ∞
      (M := (descentCarrier.{u} c).pieceInterior ⊤)).symm.isLocalDiffeomorph y
  have h2 := isLocalDiffeomorph_subtype_val (I := (descentCarrier.{u} c).model)
    ((descentCarrier.{u} c).pieceInterior ⊤) y
  have h3 : IsLocalDiffeomorphAt (𝓡∂ 3) PlaneCircleModel ∞
      (Subtype.val : c.filledSet.{u} → PlaneLift.{u} × Circle) (y.1 : c.filledSet.{u}) :=
    c.filledAtlas.isLocalDiffeomorphAt_subtype_val
      (c.mem_interior_filledSet (c.filledFunction_descentIncl y))
  exact h1.comp _ _ (h2.comp _ _ h3)

end ConeFilling

end DifferentialGeometry.Topology.ThreeManifold.Seifert
