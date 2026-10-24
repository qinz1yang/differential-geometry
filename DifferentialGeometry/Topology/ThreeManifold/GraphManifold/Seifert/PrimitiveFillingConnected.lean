import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PrimitiveFillingData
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
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.PrimitiveFillingPresentation

variable {W : CompactCarrier.{u}} {n r : ℕ} (B : PrimitiveFillingPresentation W n r)

theorem left_piece (m : Fin n) :
    B.presentation.leftPiece (B.seam m) = B.piece (some m) := by
  have h := ((B.solid m).port 0).property
  rw [B.solid_port] at h
  exact h

theorem right_piece (m : Fin n) : B.presentation.rightPiece (B.seam m) = B.piece none := by
  have h := (B.product.port (B.port (.inr m))).property
  rw [B.filled_port] at h
  exact h

theorem external_piece (a : Fin r) :
    B.presentation.externalPiece (B.free a) = B.piece none := by
  have h := (B.product.port (B.port (.inl a))).property
  rw [B.free_port] at h
  exact h

include B in
theorem connectedSpace : ConnectedSpace W.Carrier := by
  let T := B.presentation
  have hcut : Continuous T.cutMap := T.quotient_smooth.continuous
  let I : Option (Fin n) → Set W.Carrier := fun i =>
    T.cutMap '' (T.components.piece (B.piece i) : Set T.cutCarrier.Carrier)
  have hI (i : Option (Fin n)) : IsConnected (I i) :=
    (isConnected_iff_connectedSpace.mpr (T.components.connected (B.piece i))).image _
      hcut.continuousOn
  obtain ⟨z, hz⟩ := (hI none).nonempty
  have hmeet (i : Option (Fin n)) : (I none ∩ I i).Nonempty := by
    cases i with
    | none => exact ⟨z, hz, hz⟩
    | some m =>
      let j := B.seam m
      let t : Torus := 1
      have hl : (T.pairing.leftParam j t).val ∈ T.components.piece (B.piece (some m)) := by
        rw [← B.left_piece m]
        exact T.left_owned j (T.pairing.leftParam j t).property
      have hr : (T.pairing.rightParam j (T.pairing.matching j t)).val ∈
          T.components.piece (B.piece none) := by
        rw [← B.right_piece m]
        exact T.right_owned j (T.pairing.rightParam j (T.pairing.matching j t)).property
      have he : T.cutMap (T.pairing.leftParam j t).val =
          T.cutMap (T.pairing.rightParam j (T.pairing.matching j t)).val := by
        apply congrArg T.reconstruction
        change T.pairing.quotientMap (T.pairing.leftParam j t) =
          T.pairing.quotientMap (T.pairing.rightParam j (T.pairing.matching j t))
        rw [← T.pairing.matching_eq]
        exact Quotient.sound
          (T.pairing.gluing.rel_of_mem_left (T.pairing.leftParam j t).property)
      exact ⟨T.cutMap (T.pairing.leftParam j t).val,
        ⟨(T.pairing.rightParam j (T.pairing.matching j t)).val, hr, he.symm⟩,
        ⟨(T.pairing.leftParam j t).val, hl, rfl⟩⟩
  have hu : (⋃ i : Option (Fin n), I none ∪ I i) = univ := by
    apply eq_univ_of_forall
    intro w
    obtain ⟨x, hx⟩ := Quotient.exists_rep (T.reconstruction.symm w)
    have hw : T.cutMap x = w := by
      change T.reconstruction (Quotient.mk _ x) = w
      rw [hx, Homeomorph.apply_symm_apply]
    have hx' : x ∈ ⋃ i, (T.components.piece i : Set T.cutCarrier.Carrier) := by
      rw [T.components.covers]
      exact mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    apply mem_iUnion.mpr
    refine ⟨B.piece.symm i, Or.inr ?_⟩
    exact ⟨x, by simpa only [Equiv.apply_symm_apply] using hi, hw⟩
  apply connectedSpace_iff_univ.mpr
  refine ⟨⟨z, mem_univ z⟩, ?_⟩
  rw [← hu]
  exact isPreconnected_iUnion ⟨z, mem_iInter.mpr fun i => Or.inl hz⟩ fun i =>
    (hI none).isPreconnected.union' (hmeet i) (hI i).isPreconnected

end DifferentialGeometry.Topology.ThreeManifold.Seifert.PrimitiveFillingPresentation
