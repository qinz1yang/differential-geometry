import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PlanarModels
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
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
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

private def singlePieceTorusPresentation (C : CompactCarrier.{u}) [ConnectedSpace C.Carrier]
    {n : ℕ} (E : BoundaryTori C n) (hb : C.model.boundary C.Carrier = E.image) :
    TorusPresentation C where
  cutCarrier := C
  components := singleComponents C (connectedSpace_pieceInterior_top C)
  pairing := emptyTorusPairing C
  externalCount := n
  external := E
  cutExternal := E
  external_exhausted := hb
  cut_boundary_exhausted := by
    rw [iUnion_block_emptyTorusPairing, empty_union]
    exact hb
  external_disjoint := by
    rw [iUnion_block_emptyTorusPairing]
    exact empty_disjoint E.image
  reconstruction := emptyTorusPairingHomeomorph C
  quotient_smooth := contMDiff_id
  quotient_oriented x := by
    refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
    · change v = mfderiv C.model C.model (id : C.Carrier → C.Carrier) x v
      rw [mfderiv_id]
      rfl
    · change Orientation.map (Fin 3) (LinearEquiv.refl ℝ (TangentSpace C.model x))
        (C.orientation.orientation x) = C.orientation.orientation x
      rw [Orientation.map_refl]
      rfl
  interiorImage := C.interior
  interiorDiffeomorph := Diffeomorph.refl C.model C.interior ∞
  interior_map x := rfl
  seam j := j.elim0
  seam_source j := j.elim0
  seam_zero j := j.elim0
  seam_positive j := j.elim0
  seam_negative j := j.elim0
  seam_interior j := j.elim0
  seam_disjoint j := j.elim0
  marked_collar i p hp := rfl
  external_seam_disjoint i j := j.elim0
  leftPiece j := j.elim0
  rightPiece j := j.elim0
  left_owned j := j.elim0
  right_owned j := j.elim0
  externalPiece i := ⟨0, Nat.one_pos⟩
  external_owned i := subset_univ _

def singlePieceRawPresentation (C : CompactCarrier.{u}) [ConnectedSpace C.Carrier]
    (F : CircleFibration C ⊤) {n : ℕ} (E : BoundaryTori C n)
    (hb : C.model.boundary C.Carrier = E.image) : RawGraphPresentation C :=
  (singlePieceTorusPresentation C E hb).withFibration fun i => Fin.cases F (fun j => j.elim0) i

theorem singlePieceRawPresentation_components_count
    (C : CompactCarrier.{u}) [ConnectedSpace C.Carrier]
    (F : CircleFibration C ⊤) {n : ℕ} (E : BoundaryTori C n)
    (hb : C.model.boundary C.Carrier = E.image) :
    (singlePieceRawPresentation C F E hb).components.count = 1 := rfl

theorem singlePieceRawPresentation_pairing_count
    (C : CompactCarrier.{u}) [ConnectedSpace C.Carrier]
    (F : CircleFibration C ⊤) {n : ℕ} (E : BoundaryTori C n)
    (hb : C.model.boundary C.Carrier = E.image) :
    (singlePieceRawPresentation C F E hb).pairing.count = 0 := rfl

theorem singlePieceRawPresentation_external_count
    (C : CompactCarrier.{u}) [ConnectedSpace C.Carrier]
    (F : CircleFibration C ⊤) {n : ℕ} (E : BoundaryTori C n)
    (hb : C.model.boundary C.Carrier = E.image) :
    (singlePieceRawPresentation C F E hb).externalCount = n := rfl

theorem singlePieceRawPresentation_external_collar
    (C : CompactCarrier.{u}) [ConnectedSpace C.Carrier]
    (F : CircleFibration C ⊤) {n : ℕ} (E : BoundaryTori C n)
    (hb : C.model.boundary C.Carrier = E.image) (i : Fin n)
    (p : Torus × EuclideanHalfSpace 1) :
    (singlePieceRawPresentation C F E hb).external.collar i p = E.collar i p := rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
