import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RegularFibreOpenSaturatedTube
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

open Set DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RawGraphPresentation

variable {W : CompactCarrier.{u}} (G : RawGraphPresentation W)
variable (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) G.cutCarrier.model
  (PlaneLift.{u} × Circle) G.cutCarrier.Carrier ∞)
variable (h3 : {p | ‖p.1.down‖ ≤ 3} ⊆ φ.source)
variable (hI : φ.target ⊆ G.cutCarrier.interior)

private def tubeInteriorPoint : G.cutCarrier.interior :=
  ⟨φ (ULift.up 0, 1), hI (φ.toPartialEquiv.map_source (h3 (by simp)))⟩

private def rawInteriorPartialDiffeomorph :
    PartialDiffeomorph G.cutCarrier.model W.model G.cutCarrier.Carrier W.Carrier ∞ :=
  let x := G.tubeInteriorPoint φ h3 hI
  let a := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph
    G.cutCarrier.model G.cutCarrier.interior ⟨x⟩
  let b := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph
    W.model G.interiorImage ⟨G.interiorDiffeomorph x⟩
  (a.symm.trans G.interiorDiffeomorph.toPartialDiffeomorph).trans b

private theorem rawInteriorPartialDiffeomorph_source :
    (G.rawInteriorPartialDiffeomorph φ h3 hI).source = G.cutCarrier.interior := by
  let x := G.tubeInteriorPoint φ h3 hI
  let a := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph
    G.cutCarrier.model G.cutCarrier.interior ⟨x⟩
  let b := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph
    W.model G.interiorImage ⟨G.interiorDiffeomorph x⟩
  ext y
  change ((y ∈ a.target ∧ a.symm y ∈ univ) ∧
    G.interiorDiffeomorph (a.symm y) ∈ b.source) ↔ y ∈ G.cutCarrier.interior
  rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target,
    DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_source]
  simp only [mem_univ, and_true]
  rfl

private theorem rawInteriorPartialDiffeomorph_apply (y : G.cutCarrier.Carrier)
    (hy : y ∈ G.cutCarrier.interior) :
    G.rawInteriorPartialDiffeomorph φ h3 hI y = G.reconstruction (G.pairing.quotientMap y) := by
  let x := G.tubeInteriorPoint φ h3 hI
  change (G.interiorDiffeomorph
    ((DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph
      G.cutCarrier.model G.cutCarrier.interior ⟨x⟩).symm y)).val = _
  rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply]
  exact G.interior_map ⟨y, hy⟩

private theorem rawInteriorPartialDiffeomorph_target :
    (G.rawInteriorPartialDiffeomorph φ h3 hI).target ⊆ G.interiorImage := by
  intro y hy
  let x := G.tubeInteriorPoint φ h3 hI
  have hb := hy.1
  change y ∈ (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph
    W.model G.interiorImage ⟨G.interiorDiffeomorph x⟩).target at hb
  rwa [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target] at hb

def transportRegularFibreTube :
    PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) W.model
      (PlaneLift.{u} × Circle) W.Carrier ∞ :=
  φ.trans (G.rawInteriorPartialDiffeomorph φ h3 hI)

theorem transportRegularFibreTube_source :
    (G.transportRegularFibreTube φ h3 hI).source = φ.source := by
  ext p
  change (p ∈ φ.source ∧ φ p ∈ (G.rawInteriorPartialDiffeomorph φ h3 hI).source) ↔
    p ∈ φ.source
  rw [G.rawInteriorPartialDiffeomorph_source]
  exact ⟨And.left, fun hp => ⟨hp, hI (φ.toPartialEquiv.map_source hp)⟩⟩

theorem transportRegularFibreTube_closedRadius :
    {p | ‖p.1.down‖ ≤ 3} ⊆ (G.transportRegularFibreTube φ h3 hI).source := by
  rw [G.transportRegularFibreTube_source]
  exact h3

theorem transportRegularFibreTube_apply (p : PlaneLift.{u} × Circle) (hp : p ∈ φ.source) :
    G.transportRegularFibreTube φ h3 hI p = G.reconstruction (G.pairing.quotientMap (φ p)) :=
  G.rawInteriorPartialDiffeomorph_apply φ h3 hI (φ p) (hI (φ.toPartialEquiv.map_source hp))

theorem transportRegularFibreTube_target :
    (G.transportRegularFibreTube φ h3 hI).target ⊆ G.interiorImage := by
  intro y hy
  exact G.rawInteriorPartialDiffeomorph_target φ h3 hI hy.1

theorem transportRegularFibreTube_interior :
    (G.transportRegularFibreTube φ h3 hI).target ⊆ W.interior := by
  intro y hy
  let ψ := G.transportRegularFibreTube φ h3 hI
  have hx := ψ.toPartialEquiv.map_target hy
  have hlocal := ψ.isLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1)) W.model ∞ hx
  have hi := (hlocal.isInteriorPoint_iff (by simp : (∞ : ℕ∞ω) ≠ 0)).mp
    BoundarylessManifold.isInteriorPoint
  rwa [ψ.toPartialEquiv.right_inv hy] at hi

theorem transportRegularFibreTube_image (S : Set (PlaneLift.{u} × Circle))
    (hS : S ⊆ φ.source) :
    (G.transportRegularFibreTube φ h3 hI) '' S =
      (G.reconstruction ∘ G.pairing.quotientMap) '' (φ '' S) := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨φ p, ⟨p, hp, rfl⟩, (G.transportRegularFibreTube_apply φ h3 hI p (hS hp)).symm⟩
  · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, G.transportRegularFibreTube_apply φ h3 hI p (hS hp)⟩

theorem transportRegularFibreTube_closedDisc_image :
    (G.transportRegularFibreTube φ h3 hI) '' {p | ‖p.1.down‖ ≤ 1} =
      (G.reconstruction ∘ G.pairing.quotientMap) '' (φ '' {p | ‖p.1.down‖ ≤ 1}) :=
  G.transportRegularFibreTube_image φ h3 hI {p | ‖p.1.down‖ ≤ 1}
    (fun p hp => h3 (by
      change ‖p.1.down‖ ≤ 3
      exact le_trans hp (by norm_num)))

theorem transportRegularFibreTube_openDisc_image :
    (G.transportRegularFibreTube φ h3 hI) '' {p | ‖p.1.down‖ < 1} =
      (G.reconstruction ∘ G.pairing.quotientMap) '' (φ '' {p | ‖p.1.down‖ < 1}) :=
  G.transportRegularFibreTube_image φ h3 hI {p | ‖p.1.down‖ < 1}
    (fun p hp => h3 (by
      change ‖p.1.down‖ ≤ 3
      exact le_trans (le_of_lt hp) (by norm_num)))

theorem exists_rawSaturatedFibreTube (i : Fin G.components.count) :
    ∃ β : PartialDiffeomorph 𝓘(ℝ, ℂ) (SurfaceModel.model (G.fibration i).base.kind)
        PlaneLift.{u} (G.fibration i).base.Carrier ∞,
    ∃ φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) G.cutCarrier.model
        (PlaneLift.{u} × Circle) G.cutCarrier.Carrier ∞,
    ∃ ψ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) W.model
        (PlaneLift.{u} × Circle) W.Carrier ∞,
      {z | ‖z.down‖ ≤ 3} ⊆ β.source ∧
      φ.source = β.source ×ˢ univ ∧
      φ.target ⊆ (G.components.piece i ⊓ G.cutCarrier.interior :
        TopologicalSpace.Opens G.cutCarrier.Carrier) ∧
      β.target ⊆ (SurfaceModel.model (G.fibration i).base.kind).interior
        (G.fibration i).base.Carrier ∧
      (∀ (z : PlaneLift.{u}) (t : Circle), z ∈ β.source →
        ∃ hu : φ (z, t) ∈ G.components.piece i,
          (G.fibration i).projection ⟨φ (z, t), hu⟩ = β z) ∧
      φ.target = Subtype.val '' {x : G.components.piece i |
        (G.fibration i).projection x ∈ β.target} ∧
      φ '' {p | ‖p.1.down‖ ≤ 1} = Subtype.val '' {x : G.components.piece i |
        (G.fibration i).projection x ∈ β '' {z | ‖z.down‖ ≤ 1}} ∧
      φ '' {p | ‖p.1.down‖ < 1} = Subtype.val '' {x : G.components.piece i |
        (G.fibration i).projection x ∈ β '' {z | ‖z.down‖ < 1}} ∧
      ψ.source = φ.source ∧
      {p | ‖p.1.down‖ ≤ 3} ⊆ ψ.source ∧
      ψ.target ⊆ (G.interiorImage ⊓ W.interior : TopologicalSpace.Opens W.Carrier) ∧
      (∀ p, p ∈ φ.source → ψ p = G.reconstruction (G.pairing.quotientMap (φ p))) ∧
      ψ '' {p | ‖p.1.down‖ ≤ 1} = (G.reconstruction ∘ G.pairing.quotientMap) ''
        (Subtype.val '' {x : G.components.piece i |
          (G.fibration i).projection x ∈ β '' {z | ‖z.down‖ ≤ 1}}) ∧
      ψ '' {p | ‖p.1.down‖ < 1} = (G.reconstruction ∘ G.pairing.quotientMap) ''
        (Subtype.val '' {x : G.components.piece i |
          (G.fibration i).projection x ∈ β '' {z | ‖z.down‖ < 1}}) := by
  obtain ⟨β, φ, hβ, hsource, htarget, hbase, hprojection, hsat, hclosed, hopen⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleFibration.exists_openSaturatedRegularFibreTube (G.fibration i)
  have h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source := by
    intro p hp
    rw [hsource]
    exact ⟨hβ hp, mem_univ p.2⟩
  have hI : φ.target ⊆ G.cutCarrier.interior := fun x hx => (htarget hx).2
  let ψ := G.transportRegularFibreTube φ h3 hI
  refine ⟨β, φ, ψ, hβ, hsource, htarget, hbase, hprojection, hsat, hclosed, hopen,
    G.transportRegularFibreTube_source φ h3 hI,
    G.transportRegularFibreTube_closedRadius φ h3 hI, ?_,
    G.transportRegularFibreTube_apply φ h3 hI, ?_, ?_⟩
  · intro x hx
    exact ⟨G.transportRegularFibreTube_target φ h3 hI hx,
      G.transportRegularFibreTube_interior φ h3 hI hx⟩
  · exact (G.transportRegularFibreTube_closedDisc_image φ h3 hI).trans
      (congrArg (fun S : Set G.cutCarrier.Carrier =>
        (G.reconstruction ∘ G.pairing.quotientMap) '' S) hclosed)
  · exact (G.transportRegularFibreTube_openDisc_image φ h3 hI).trans
      (congrArg (fun S : Set G.cutCarrier.Carrier =>
        (G.reconstruction ∘ G.pairing.quotientMap) '' S) hopen)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RawGraphPresentation
