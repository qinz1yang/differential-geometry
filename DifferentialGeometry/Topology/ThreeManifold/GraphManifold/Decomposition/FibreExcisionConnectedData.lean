import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibreExcisionRaw
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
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

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem RawGraphPresentation.connected_space_of_components_count_eq_one
    {K : CompactCarrier.{u}} (G : RawGraphPresentation K)
    (hc : G.components.count = 1) : ConnectedSpace K.Carrier := by
  let i : Fin G.components.count := ⟨0, by omega⟩
  let : ConnectedSpace (G.components.piece i) := G.components.connected i
  have hs : Function.Surjective
      (Subtype.val : G.components.piece i → G.cutCarrier.Carrier) := by
    intro x
    have hx : x ∈ ⋃ j, (G.components.piece j : Set G.cutCarrier.Carrier) := by
      rw [G.components.covers]
      trivial
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    have hji : j = i := Fin.ext (by have hjb := j.isLt; have hib := i.isLt; omega)
    exact ⟨⟨x, hji ▸ hj⟩, rfl⟩
  let : ConnectedSpace G.cutCarrier.Carrier := hs.connectedSpace continuous_subtype_val
  have hq : Function.Surjective (G.reconstruction ∘ G.pairing.quotientMap) :=
    G.reconstruction.surjective.comp Quotient.mk_surjective
  exact hq.connectedSpace (G.reconstruction.continuous.comp G.pairing.quotientMap.continuous)

private theorem connected_of_single_raw_component {K : CompactCarrier.{u}}
    (G : RawGraphPresentation K) (hc : G.components.count = 1) : ConnectedSpace K.Carrier := by
  exact G.connected_space_of_components_count_eq_one hc

theorem boundaryTori_one_collar_cast {K : CompactCarrier.{u}} {n : ℕ}
    (Γ : BoundaryTori K n) (hn : n = 1) (i : Fin 1) :
    (hn ▸ Γ : BoundaryTori K 1).collar i = Γ.collar (Fin.cast hn.symm i) := by
  subst n
  rfl

theorem boundaryTori_one_image_cast {K : CompactCarrier.{u}} {n : ℕ}
    (Γ : BoundaryTori K n) (hn : n = 1) : (hn ▸ Γ : BoundaryTori K 1).image = Γ.image := by
  subst n
  rfl

theorem exists_fibredExcisionConnectedData
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (F : CircleFibration (NoCuts.carrier M) ⊤) :
    ∃ φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
        (PlaneLift.{u} × Circle) M.Carrier ∞,
    {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source ∧
    ∃ (K : CompactCarrier.{u}) (ι : K.Carrier → M.Carrier)
      (G : RawGraphPresentation K),
      K.kind = .withBoundary ∧
      IsSmoothEmbedding K.model (𝓡 3) ∞ ι ∧
      range ι = (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 1})ᶜ ∧
      (∀ x, Function.Bijective (mfderiv K.model (𝓡 3) ι x)) ∧
      (∀ x, ∃ D : TangentSpace K.model x ≃L[ℝ] TangentSpace (𝓡 3) (ι x),
        D.toContinuousLinearMap = mfderiv K.model (𝓡 3) ι x ∧
        Orientation.map (Fin 3) D.toLinearEquiv (K.orientation.orientation x) =
          M.orientation.orientation (ι x)) ∧
      G.components.count = 1 ∧ G.pairing.count = 0 ∧
      ∃ hcount : G.externalCount = 1,
      (∀ (i : Fin G.externalCount) (p : Torus × EuclideanHalfSpace 1),
        p ∈ halfCollarSource →
        ι (G.external.collar i p) =
          φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2)) ∧
      ConnectedSpace K.Carrier ∧
      ∃ Γ : BoundaryTori K 1,
        (∀ i : Fin 1, Γ.collar i = G.external.collar (Fin.cast hcount.symm i)) ∧
        K.model.boundary K.Carrier = Γ.image ∧
        ∀ p : Torus × EuclideanHalfSpace 1, p ∈ halfCollarSource →
          ι (Γ.collar 0 p) =
            φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2) := by
  obtain ⟨φ, h3, K, ι, G, hK, hι, hr, hbij, hO, hc, hp, hn, hrad⟩ :=
    exists_fibredExcisionRaw M F
  let Γ : BoundaryTori K 1 := hn ▸ G.external
  have hcollar : ∀ i : Fin 1, Γ.collar i = G.external.collar (Fin.cast hn.symm i) :=
    boundaryTori_one_collar_cast G.external hn
  have hb : K.model.boundary K.Carrier = Γ.image :=
    G.external_exhausted.trans (boundaryTori_one_image_cast G.external hn).symm
  refine ⟨φ, h3, K, ι, G, hK, hι, hr, hbij, hO, hc, hp, hn, hrad,
    connected_of_single_raw_component G hc, Γ, hcollar, hb, ?_⟩
  intro p hps
  rw [hcollar]
  exact hrad (Fin.cast hn.symm 0) p hps

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
