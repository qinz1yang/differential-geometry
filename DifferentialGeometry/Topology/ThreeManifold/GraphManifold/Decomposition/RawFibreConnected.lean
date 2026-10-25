import Mathlib.Topology.Connected.TotallyDisconnected
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibrePairingTopology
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
import DifferentialGeometry.Geometry.Fibration.PuncturedTotalSpace
import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RawGraphPresentation

variable {M : ConnectedClosedOrientedManifold.{u} 3}
  (G : RawGraphPresentation (NoCuts.carrier M))
variable (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) G.cutCarrier.model
  (PlaneLift.{u} × Circle) G.cutCarrier.Carrier ∞)
variable (h3 : {p | ‖p.1.down‖ ≤ 3} ⊆ φ.source)
variable (hI : φ.target ⊆ G.cutCarrier.interior)
variable (K : CompactCarrier.{u}) (ι : K.Carrier → G.cutCarrier.Carrier)
variable (hι : _root_.Topology.IsEmbedding ι)
variable (hrange : range ι = G.FibreCutComplement φ)
variable (D : K.Components) (hc : D.count = G.components.count)
variable (hm : ∀ j x, x ∈ D.piece (Fin.cast hc.symm j) ↔ ι x ∈ G.components.piece j)

include D hc hm in
theorem fibreRetainedQuotient_connected :
    ConnectedSpace (Quotient (G.fibreRetainedGluing φ h3 hI K ι hι hrange).setoid) := by
  have hm0 := hm
  let ψ := G.transportRegularFibreTube φ h3 hI
  let T : Set M.Carrier := ψ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1}
  have hsource : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1} ⊆ ψ.source := by
    intro p hp
    exact G.transportRegularFibreTube_closedRadius φ h3 hI (by
      change ‖p.1.down‖ ≤ 3
      exact le_trans hp (by norm_num))
  have hdiscSet : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1} =
      ((Homeomorph.ulift.symm : ℂ ≃ₜ PlaneLift.{u}) '' Metric.closedBall (0 : ℂ) 1) ×ˢ
        (univ : Set Circle) := by
    ext p
    rcases p with ⟨⟨z⟩, t⟩
    simp [Metric.mem_closedBall, dist_zero_right, Homeomorph.ulift]
  have hdiscCompact : IsCompact {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1} := by
    rw [hdiscSet]
    exact ((isCompact_closedBall (0 : ℂ) 1).image Homeomorph.ulift.symm.continuous).prod
      isCompact_univ
  have hTclosed : IsClosed T :=
    (hdiscCompact.image_of_continuousOn (ψ.contMDiffOn.continuousOn.mono hsource)).isClosed
  have hdiscInterior : interior {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1} =
      {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 1} := by
    rw [hdiscSet, interior_prod_eq, interior_univ, ← Homeomorph.image_interior,
      interior_closedBall (0 : ℂ) one_ne_zero]
    ext p
    rcases p with ⟨⟨z⟩, t⟩
    simp [Metric.mem_ball, dist_zero_right, Homeomorph.ulift]
  have hTint : interior T = ψ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 1} := by
    have h := OpenPartialHomeomorph.image_interior_of_subset_source ψ.toOpenPartialHomeomorph hsource
    change ψ '' interior {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1} =
      interior (ψ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1}) at h
    rw [hdiscInterior] at h
    simpa [T] using h.symm
  have hfrontier : frontier T = ψ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ = 1} := by
    rw [frontier, hTclosed.closure_eq, hTint]
    ext y
    constructor
    · rintro ⟨hyT, hyOpen⟩
      obtain ⟨p, hp, rfl⟩ := hyT
      refine ⟨p, ?_, rfl⟩
      exact le_antisymm hp (not_lt.mp fun hlt => hyOpen ⟨p, hlt, rfl⟩)
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, le_of_eq hp, rfl⟩, ?_⟩
      rintro ⟨q, hq, heq⟩
      have hq' : ‖q.1.down‖ < 1 := hq
      have hp' : ‖p.1.down‖ = 1 := hp
      have hqsrc : q ∈ ψ.source := hsource (le_of_lt hq')
      have hpsrc : p ∈ ψ.source := hsource (le_of_eq hp')
      have hqp : q = p := ψ.toPartialEquiv.injOn hqsrc hpsrc heq
      subst q
      exact (ne_of_lt hq) hp
  have hsphere : IsConnected {p : PlaneLift.{u} × Circle | ‖p.1.down‖ = 1} := by
    have hset : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ = 1} =
        ((Homeomorph.ulift.symm : ℂ ≃ₜ PlaneLift.{u}) '' Metric.sphere (0 : ℂ) 1) ×ˢ
          (univ : Set Circle) := by
      ext p
      rcases p with ⟨⟨z⟩, t⟩
      simp [Homeomorph.ulift]
    rw [hset]
    exact ((isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) (0 : ℂ) zero_le_one).image _
        (Homeomorph.ulift.symm.continuous.continuousOn)).prod
      (isConnected_univ : IsConnected (univ : Set Circle))
  have hfront : IsConnected (frontier T) := by
    rw [hfrontier]
    exact hsphere.image ψ (ψ.contMDiffOn.continuousOn.mono (by
      intro p hp
      exact hsource (le_of_eq hp)))
  have hconn : IsConnected (interior T)ᶜ :=
    DifferentialGeometry.Geometry.Fibration.isConnected_compl_openTube hfront
  have hAmbient : IsConnected (G.FibreAmbientComplement φ h3 hI : Set M.Carrier) := by
    rw [show (G.FibreAmbientComplement φ h3 hI : Set M.Carrier) =
        (ψ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 1})ᶜ by rfl]
    rw [← hTint]
    exact hconn
  let : ConnectedSpace (G.FibreAmbientComplement φ h3 hI) := Subtype.connectedSpace hAmbient
  let e := G.fibreRetainedQuotientHomeomorph φ h3 hI K ι hι hrange
  exact e.symm.surjective.connectedSpace e.symm.continuous

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RawGraphPresentation
