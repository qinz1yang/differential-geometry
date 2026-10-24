import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Blocks
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Order.CompletePartialOrder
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

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

structure PrimitiveFillingPresentation (W : CompactCarrier.{u}) (n r : ℕ) where
  presentation : TorusPresentation W
  piece : Option (Fin n) ≃ Fin presentation.components.count
  product : ProductFibredPiece presentation (piece none) (r + n)
  solid : (m : Fin n) → SolidTorusPiece presentation (piece (some m))
  port : Fin r ⊕ Fin n ≃ Fin (r + n)
  seam : Fin n ≃ Fin presentation.pairing.count
  free : Fin r ≃ Fin presentation.externalCount
  free_port : ∀ a, (product.port (port (.inl a))).val = .inr (.inr (free a))
  filled_port : ∀ m, (product.port (port (.inr m))).val = .inr (.inl (seam m))
  solid_port : ∀ m, ((solid m).port 0).val = .inl (seam m)
  slope : Fin n → PrimitiveSlope
  slope_eq : ∀ m, torusUnit (presentation.pairing.matching (seam m)) • meridianSlope = slope m

structure PrimitiveFillingPieces (C : CompactCarrier.{u}) (D : C.Components)
    (P : TorusPairing C) {r : ℕ} (E : BoundaryTori C r) (n : ℕ) where
  piece : Option (Fin n) ≃ Fin D.count
  base : PlanarBase.{u} (r + n)
  host : (base.surface.Carrier × Circle) ≃ₘ⟮
    (SurfaceModel.model base.surface.kind).prod (𝓡 1), C.model⟯ D.piece (piece none)
  solidBase : Fin n → PlanarBase.{u} 1
  solid : (m : Fin n) → ((solidBase m).surface.Carrier × Circle) ≃ₘ⟮
    (SurfaceModel.model (solidBase m).surface.kind).prod (𝓡 1), C.model⟯
      D.piece (piece (some m))
  port : Fin r ⊕ Fin n ≃ Fin (r + n)
  seam : Fin n ≃ Fin P.count
  host_free : ∀ a p, p ∈ halfCollarSource → E.collar a p =
    (host (base.collar (port (.inl a)) (p.1.1, p.2), p.1.2)).val
  host_filled : ∀ m p, p ∈ halfCollarSource → P.rightCollar (seam m) p =
    (host (base.collar (port (.inr m)) (p.1.1, p.2), p.1.2)).val
  solid_collar : ∀ m p, p ∈ halfCollarSource → P.leftCollar (seam m) p =
    (solid m ((solidBase m).collar 0 (p.1.1, p.2), p.1.2)).val
  slope : Fin n → PrimitiveSlope
  slope_eq : ∀ m, torusUnit (P.matching (seam m)) • meridianSlope = slope m
  boundary_exhausted : C.model.boundary C.Carrier = (⋃ j, P.gluing.block j) ∪ E.image
  external_disjoint : Disjoint (⋃ j, P.gluing.block j) E.image

def primitiveFillingCorrection
    (φ φ' ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) :
    Torus ≃ₘ⟮torusModel, torusModel⟯ Torus :=
  (φ.trans ψ).trans φ'.symm

theorem primitiveFillingCorrection_square
    (φ φ' ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) (t : Torus) :
    φ' (primitiveFillingCorrection φ φ' ψ t) = ψ (φ t) :=
  φ'.apply_symm_apply (ψ (φ t))

private theorem primitiveFillingUnit_trans
    (φ ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) :
    torusUnit (φ.trans ψ) = torusUnit ψ * torusUnit φ := by
  apply Units.ext
  exact torusMatrix_trans φ ψ

private theorem primitiveFillingUnit_symm
    (φ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus) :
    torusUnit φ.symm = (torusUnit φ)⁻¹ := by
  apply Units.ext
  rfl

theorem primitiveFillingCorrection_preserves_meridian
    (φ φ' ψ : Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
    (α α' : PrimitiveSlope) (hφ : torusUnit φ • meridianSlope = α)
    (hφ' : torusUnit φ' • meridianSlope = α') (hψ : torusUnit ψ • α = α') :
    torusUnit (primitiveFillingCorrection φ φ' ψ) • meridianSlope = meridianSlope := by
  rw [primitiveFillingCorrection, primitiveFillingUnit_trans, primitiveFillingUnit_trans,
    primitiveFillingUnit_symm, mul_smul, mul_smul, hφ, hψ, ← hφ']
  exact inv_smul_smul (torusUnit φ') meridianSlope

namespace PrimitiveFillingPresentation

variable {W : CompactCarrier.{u}} {n r : ℕ} (B : PrimitiveFillingPresentation W n r)

theorem components_count : B.presentation.components.count = n + 1 := by
  rw [← Fintype.card_fin B.presentation.components.count, ← Fintype.card_congr B.piece,
    Fintype.card_option, Fintype.card_fin]

theorem pairing_count : B.presentation.pairing.count = n :=
  (Fin.equiv_iff_eq.mp ⟨B.seam⟩).symm

theorem external_count : B.presentation.externalCount = r :=
  (Fin.equiv_iff_eq.mp ⟨B.free⟩).symm

theorem correction_preserves_meridian {W' : CompactCarrier.{u}}
    (B' : PrimitiveFillingPresentation W' n r)
    (ψ : Fin r ⊕ Fin n → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus))
    (hψ : ∀ m, torusUnit (ψ (.inr m)) • B.slope m = B'.slope m) (m : Fin n) :
    torusUnit (primitiveFillingCorrection (B.presentation.pairing.matching (B.seam m))
      (B'.presentation.pairing.matching (B'.seam m)) (ψ (.inr m))) • meridianSlope =
        meridianSlope :=
  primitiveFillingCorrection_preserves_meridian _ _ _ _ _ (B.slope_eq m) (B'.slope_eq m)
    (hψ m)

end PrimitiveFillingPresentation

namespace PrimitiveFillingPieces

variable {C : CompactCarrier.{u}} {D : C.Components} {P : TorusPairing C} {n r : ℕ}
  {E : BoundaryTori C r} (A : PrimitiveFillingPieces C D P E n)

theorem left_owned (j : Fin P.count) :
    P.gluing.left j ⊆ D.piece (A.piece (some (A.seam.symm j))) := by
  intro x hx
  obtain ⟨t, ht⟩ := (P.leftParam j).surjective ⟨x, hx⟩
  have hm : P.leftCollar (A.seam (A.seam.symm j)) (t, halfZero) ∈
      D.piece (A.piece (some (A.seam.symm j))) := by
    rw [A.solid_collar (A.seam.symm j) (t, halfZero) (zero_mem_halfCollarSource t)]
    exact Subtype.property _
  rw [Equiv.apply_symm_apply, P.left_zero, ht] at hm
  exact hm

theorem right_owned (j : Fin P.count) : P.gluing.right j ⊆ D.piece (A.piece none) := by
  intro x hx
  obtain ⟨t, ht⟩ := (P.rightParam j).surjective ⟨x, hx⟩
  have hm : P.rightCollar (A.seam (A.seam.symm j)) (t, halfZero) ∈
      D.piece (A.piece none) := by
    rw [A.host_filled (A.seam.symm j) (t, halfZero) (zero_mem_halfCollarSource t)]
    exact Subtype.property _
  rw [Equiv.apply_symm_apply, P.right_zero, ht] at hm
  exact hm

theorem external_owned (a : Fin r) : range (E.torusMap a) ⊆ D.piece (A.piece none) := by
  rintro x ⟨t, rfl⟩
  change E.collar a (t, halfZero) ∈ D.piece (A.piece none)
  rw [A.host_free a (t, halfZero) (zero_mem_halfCollarSource t)]
  exact Subtype.property _

end PrimitiveFillingPieces

end DifferentialGeometry.Topology.ThreeManifold.Seifert
