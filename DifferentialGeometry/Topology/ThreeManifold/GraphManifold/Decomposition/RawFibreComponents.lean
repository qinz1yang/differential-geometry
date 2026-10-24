import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibreBaseWithBoundaryExcision
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibreRestriction
import DifferentialGeometry.Topology.Embedding.Lift
import DifferentialGeometry.Topology.Manifold.ConnectedInterior
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Order.CompletePartialOrder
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
import DifferentialGeometry.Geometry.Fibration.PuncturedTotalSpace

set_option autoImplicit false

noncomputable section

open Set Function Manifold Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RawGraphPresentation

variable {W : CompactCarrier.{u}} (G : RawGraphPresentation W)
variable (i : Fin G.components.count)
variable (β : PartialDiffeomorph 𝓘(ℝ, ℂ) (SurfaceModel.model (G.fibration i).base.kind)
  PlaneLift.{u} (G.fibration i).base.Carrier ∞)
variable (hβ : {z : PlaneLift.{u} | ‖z.down‖ ≤ 3} ⊆ β.source)
variable (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) G.cutCarrier.model
  (PlaneLift.{u} × Circle) G.cutCarrier.Carrier ∞)
variable (hsource : φ.source = β.source ×ˢ univ)
variable (hUi : φ.target ⊆ (G.components.piece i ⊓ G.cutCarrier.interior :
  TopologicalSpace.Opens G.cutCarrier.Carrier))
variable (hopen : φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 1} =
  Subtype.val '' {x : G.components.piece i |
    (G.fibration i).projection x ∈ β '' {z : PlaneLift.{u} | ‖z.down‖ < 1}})
variable (K : CompactCarrier.{u}) (ι : K.Carrier → G.cutCarrier.Carrier)
variable (hι : IsSmoothEmbedding K.model G.cutCarrier.model ∞ ι)
variable (hrange : range ι = (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 1})ᶜ)
variable (O : PartialDiffeomorph G.cutCarrier.model K.model
  G.cutCarrier.Carrier K.Carrier ∞)
variable (hOs : O.source = (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1})ᶜ)
variable (hO : ∀ x ∈ O.source, ι (O x) = x)

def rawFibrePreimagePiece (j : Fin G.components.count) : TopologicalSpace.Opens K.Carrier :=
  TopologicalSpace.Opens.comap ⟨ι, hι.contMDiff.continuous⟩ (G.components.piece j)

theorem rawFibrePreimagePiece_mem (j : Fin G.components.count) (x : K.Carrier) :
    x ∈ G.rawFibrePreimagePiece K ι hι j ↔ ι x ∈ G.components.piece j := Iff.rfl

include hβ hsource hUi hOs in
private theorem unselected_retained (j : Fin G.components.count) (hji : j ≠ i)
    (x : G.components.piece j) : x.val ∈ O.source := by
  rw [hOs]
  rintro ⟨p, hp, he⟩
  have hps : p ∈ φ.source := by
    rw [hsource]
    refine ⟨hβ ?_, mem_univ p.2⟩
    change ‖p.1.down‖ ≤ 3
    change ‖p.1.down‖ ≤ 1 at hp
    linarith
  have hpi : φ p ∈ G.components.piece i := (hUi (φ.map_source hps)).1
  have hxi : x.val ∈ G.components.piece i := he ▸ hpi
  exact (Set.disjoint_left.mp (G.components.disjoint hji)) x.property hxi

def rawFibreUnselectedDiffeomorph (j : Fin G.components.count) (hji : j ≠ i) :
    G.rawFibrePreimagePiece K ι hι j ≃ₘ⟮K.model, G.cutCarrier.model⟯
      G.components.piece j where
  toFun x := ⟨ι x.val, x.property⟩
  invFun y := ⟨O y.val, by
    change ι (O y.val) ∈ G.components.piece j
    rw [hO _ (G.unselected_retained i β hβ φ hsource hUi K O hOs j hji y)]
    exact y.property⟩
  left_inv x := by
    apply Subtype.ext
    apply hι.isEmbedding.injective
    exact hO _ (G.unselected_retained i β hβ φ hsource hUi K O hOs j hji
      ⟨ι x.val, x.property⟩)
  right_inv y := Subtype.ext
    (hO _ (G.unselected_retained i β hβ φ hsource hUi K O hOs j hji y))
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    (hι.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    intro y
    exact (O.contMDiffOn.contMDiffAt (O.open_source.mem_nhds
      (G.unselected_retained i β hβ φ hsource hUi K O hOs j hji y))).comp y
        contMDiff_subtype_val.contMDiffAt

theorem rawFibreUnselectedDiffeomorph_apply (j : Fin G.components.count) (hji : j ≠ i)
    (x : G.rawFibrePreimagePiece K ι hι j) :
    G.rawFibreUnselectedDiffeomorph (i := i) (β := β) (hβ := hβ) (φ := φ)
      (hsource := hsource) (hUi := hUi) K ι hι O hOs hO j hji x =
      ι x.val := rfl

section Selected

variable (B : CompactSurface.{u}) (b : C(B.Carrier, (G.fibration i).base.Carrier))
variable (hb : IsSmoothEmbedding (SurfaceModel.model B.kind)
  (SurfaceModel.model (G.fibration i).base.kind) ∞ b)
variable (hbij : ∀ y, Bijective (mfderiv (SurfaceModel.model B.kind)
  (SurfaceModel.model (G.fibration i).base.kind) b y))
variable (hbrange : range b = (β '' {z : PlaneLift.{u} | ‖z.down‖ < 1})ᶜ)

include hopen hrange hbrange in
private theorem selected_projection_range (x : G.rawFibrePreimagePiece K ι hι i) :
    (G.fibration i).projection ⟨ι x.val, x.property⟩ ∈ range b := by
  rw [hbrange]
  intro hx
  have hi : ι x.val ∈ range ι := mem_range_self x.val
  rw [hrange] at hi
  apply hi
  rw [hopen]
  exact ⟨⟨ι x.val, x.property⟩, hx, rfl⟩

include hopen hrange hbrange in
private theorem selected_restriction_range
    (y : ((G.fibration i).fibreRestrictionCarrier B b hb.isEmbedding.injective
      hb.contMDiff hbij).Carrier) :
    (G.fibration i).fibreRestrictionInclusion B b hb.isEmbedding.injective
      hb.contMDiff hbij y ∈ range ι := by
  change y.val.val ∈ range ι
  rw [hrange, hopen]
  rintro ⟨z, hz, he⟩
  have hp : (G.fibration i).projection y.val ∈ range b := y.property
  exact (hbrange ▸ hp)
    ((congrArg (G.fibration i).projection (Subtype.ext he)) ▸ hz)

def rawFibreSelectedComparison :
    G.rawFibrePreimagePiece K ι hι i ≃ₘ⟮K.model,
      ((G.fibration i).fibreRestrictionCarrier B b hb.isEmbedding.injective
        hb.contMDiff hbij).model⟯
      ((G.fibration i).fibreRestrictionCarrier B b hb.isEmbedding.injective
        hb.contMDiff hbij).Carrier := by
  let F := G.fibration i
  let R := F.fibreRestrictionCarrier B b hb.isEmbedding.injective hb.contMDiff hbij
  let r := F.fibreRestrictionInclusion B b hb.isEmbedding.injective hb.contMDiff hbij
  let U := G.rawFibrePreimagePiece K ι hι i
  have hr : range r ⊆ range ι := by
    rintro z ⟨y, rfl⟩
    exact G.selected_restriction_range i β φ hopen K ι hrange B b hb hbij hbrange y
  let g := hι.lift r hr
  have hg := hι.contMDiff_lift
    (F.fibreRestrictionInclusion_smooth B b hb.isEmbedding.injective hb.contMDiff hbij) hr
  let f : U → G.cutCarrier.Carrier := ι ∘ Subtype.val
  have hf : ContMDiff K.model G.cutCarrier.model ∞ f :=
    hι.contMDiff.comp contMDiff_subtype_val
  have hu (x : U) : f x ∈ G.components.piece i := x.property
  have hp (x : U) : F.projection ⟨f x, hu x⟩ ∈ range b :=
    G.selected_projection_range i β φ hopen K ι hι hrange B b hbrange x
  let e := F.fibreRestrictionLift B b hb.isEmbedding.injective hb.contMDiff hbij f hu hp
  have he := F.fibreRestrictionLift_smooth B b hb.isEmbedding.injective hb.contMDiff hbij
    hb f hf hu hp
  have hgU (y : R.Carrier) : g y ∈ U := by
    change ι (g y) ∈ G.components.piece i
    rw [hι.comp_lift hr y]
    exact y.val.property
  refine
    { toFun := e
      invFun := fun y => ⟨g y, hgU y⟩
      left_inv := ?_
      right_inv := ?_
      contMDiff_toFun := he
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp hg }
  · intro x
    apply Subtype.ext
    apply hι.isEmbedding.injective
    exact hι.comp_lift hr (e x)
  · intro y
    apply Subtype.ext
    apply Subtype.ext
    exact hι.comp_lift hr y

theorem rawFibreSelectedComparison_apply (x : G.rawFibrePreimagePiece K ι hι i) :
    (G.rawFibreSelectedComparison (i := i) (β := β) (φ := φ) (hopen := hopen)
      K ι hι hrange B b hb hbij hbrange x).val.val =
      ι x.val := rfl

end Selected

include hβ hsource hUi hopen hrange in
private theorem selected_fibration :
    Nonempty (CircleFibration K (G.rawFibrePreimagePiece K ι hι i)) ∧
      ConnectedSpace (G.rawFibrePreimagePiece K ι hι i) := by
  obtain ⟨B, b, γ, hBk, hbsm, hb, hbinj, hbij, hbrange, hγs, hγ, hbd, hdisj⟩ :=
    (G.fibration i).base.exists_puncture_of_interiorChart_with_embedding β hβ
  let F := G.fibration i
  let R := F.fibreRestrictionCarrier B b hb.isEmbedding.injective hb.contMDiff hbij
  let e := G.rawFibreSelectedComparison (i := i) (β := β) (φ := φ) (hopen := hopen)
    K ι hι hrange B b hb hbij hbrange
  let et := e.trans (topOpensDiffeomorph (I := R.model) R.Carrier).symm
  let H := (F.fibreRestriction B b hb.isEmbedding.injective hb.contMDiff hbij).ofDiffeomorph et
  refine ⟨⟨H⟩, ?_⟩
  let U : Set G.cutCarrier.Carrier := G.components.piece i
  let Acl : Set G.cutCarrier.Carrier := φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1}
  let Aop : Set G.cutCarrier.Carrier := φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 1}
  have hUopen : IsOpen U := (G.components.piece i).isOpen
  have hdiscSource : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1} ⊆ φ.source := by
    intro p hp
    rw [hsource]
    exact ⟨hβ (by change ‖p.1.down‖ ≤ 3; exact le_trans hp (by norm_num)), mem_univ p.2⟩
  have hAclU : Acl ⊆ U := by
    rintro x ⟨p, hp, rfl⟩
    exact (hUi (φ.map_source (hdiscSource hp))).1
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
  have hAclClosed : IsClosed Acl :=
    (hdiscCompact.image_of_continuousOn
      (φ.contMDiffOn.continuousOn.mono hdiscSource)).isClosed
  have hdiscInterior : interior {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1} =
      {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 1} := by
    rw [hdiscSet, interior_prod_eq, interior_univ, ← Homeomorph.image_interior,
      interior_closedBall (0 : ℂ) one_ne_zero]
    ext p
    rcases p with ⟨⟨z⟩, t⟩
    simp [Metric.mem_ball, dist_zero_right, Homeomorph.ulift]
  have hAclInt : interior Acl = Aop := by
    have h := DifferentialGeometry.Geometry.Fibration.image_interior_of_subset_source
      φ.toOpenPartialHomeomorph hdiscSource
    change φ '' interior {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 1} = interior Acl at h
    rw [hdiscInterior] at h
    simpa [Acl, Aop] using h.symm
  have hAclFrontier : frontier Acl =
      φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ = 1} := by
    rw [frontier, hAclClosed.closure_eq, hAclInt]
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
      have hqsrc : q ∈ φ.source := hdiscSource (le_of_lt hq')
      have hpsrc : p ∈ φ.source := hdiscSource (le_of_eq hp')
      have hqp : q = p := φ.toPartialEquiv.injOn hqsrc hpsrc heq
      subst q
      exact (ne_of_lt hq') hp'
  have hSphere : IsConnected (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ = 1}) := by
    have hset : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ = 1} =
        ((Homeomorph.ulift.symm : ℂ ≃ₜ PlaneLift.{u}) '' Metric.sphere (0 : ℂ) 1) ×ˢ
          (univ : Set Circle) := by
      ext p
      rcases p with ⟨⟨z⟩, t⟩
      simp [Homeomorph.ulift]
    have hbase : IsConnected
        (((Homeomorph.ulift.symm : ℂ ≃ₜ PlaneLift.{u}) '' Metric.sphere (0 : ℂ) 1) ×ˢ
          (univ : Set Circle)) :=
      ((isConnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank (by simp)) (0 : ℂ) zero_le_one).image _
          (Homeomorph.ulift.symm.continuous.continuousOn)).prod
        (isConnected_univ : IsConnected (univ : Set Circle))
    have hconnSet : IsConnected {p : PlaneLift.{u} × Circle | ‖p.1.down‖ = 1} := by
      rw [hset]
      exact hbase
    have hsourceSet : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ = 1} ⊆ φ.source := by
      intro p hp
      have hp' : ‖p.1.down‖ = 1 := hp
      exact hdiscSource (le_of_eq hp')
    exact hconnSet.image φ (φ.contMDiffOn.continuousOn.mono hsourceSet)
  have hfront : IsConnected (frontier (Subtype.val ⁻¹' Acl : Set U)) := by
    rw [← hUopen.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val Acl, hAclFrontier]
    refine hSphere.preimage_of_isOpenMap Subtype.val_injective hUopen.isOpenMap_subtype_val ?_
    rintro x hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hp' : ‖p.1.down‖ = 1 := hp
    exact ⟨⟨φ p, hAclU ⟨p, le_of_eq hp', rfl⟩⟩, rfl⟩
  have hconnU : IsConnected (interior (Subtype.val ⁻¹' Acl : Set U))ᶜ :=
    @DifferentialGeometry.Geometry.Fibration.isConnected_compl_openTube U _
      (G.components.connected i) _ hfront
  have hinteriorU : interior (Subtype.val ⁻¹' Acl : Set U) = Subtype.val ⁻¹' Aop := by
    rw [← hUopen.isOpenMap_subtype_val.preimage_interior_eq_interior_preimage
      continuous_subtype_val Acl, hAclInt]
  let A : Set G.cutCarrier.Carrier := {x | x ∈ U ∧ x ∉ Aop}
  have hAeq : A = Subtype.val '' ((interior (Subtype.val ⁻¹' Acl : Set U))ᶜ) := by
    ext x
    constructor
    · rintro ⟨hxU, hxAop⟩
      refine ⟨⟨x, hxU⟩, ?_, rfl⟩
      rw [hinteriorU]
      exact hxAop
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.property, ?_⟩
      rw [hinteriorU] at hy
      exact hy
  have hAconn : IsConnected A := by
    rw [hAeq]
    exact hconnU.image Subtype.val continuous_subtype_val.continuousOn
  have hpre : (ι ⁻¹' A : Set K.Carrier) = (G.rawFibrePreimagePiece K ι hι i : Set K.Carrier) := by
    ext x
    constructor
    · intro hx
      exact hx.1
    · intro hx
      refine ⟨hx, ?_⟩
      have hxr : ι x ∈ range ι := mem_range_self x
      rwa [hrange] at hxr
  have hAsub : A ⊆ range ι := by
    rintro x ⟨-, hx⟩
    rw [hrange]
    exact hx
  let eι := hι.isEmbedding.homeomorphOfSubsetRange hAsub
  let eRaw : G.rawFibrePreimagePiece K ι hι i ≃ₜ A :=
    (Homeomorph.setCongr hpre.symm).trans eι
  let : ConnectedSpace A := Subtype.connectedSpace hAconn
  exact eRaw.symm.surjective.connectedSpace eRaw.symm.continuous

private theorem rawFibreInteriorConnected (U : TopologicalSpace.Opens K.Carrier)
    (hc : ConnectedSpace U) : ConnectedSpace (K.pieceInterior U) := by
  let := hc
  have he : (K.pieceInterior U : Set K.Carrier) = K.model.interior K.Carrier ∩ U := by
    ext x
    exact and_comm
  apply isConnected_iff_connectedSpace.mp
  rw [he]
  have hp : IsPreconnected (U : Set K.Carrier) :=
    isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have hd := DifferentialGeometry.Topology.Manifold.dense_manifold_interior
    (I := K.model) (M := U)
  obtain ⟨x, hx⟩ := hd.nonempty
  refine ⟨⟨x.val, ?_, x.property⟩,
    DifferentialGeometry.Topology.Manifold.isPreconnected_manifold_interior_inter_open U hp⟩
  exact K.model.isInteriorPoint_iff_isInteriorPoint_val.mp hx

include hβ hsource hUi hopen hι hrange hOs hO in
theorem exists_rawFibreComponents :
    ∃ D : K.Components, Nonempty (∀ j, CircleFibration K (D.piece j)) ∧
      ∃ hc : D.count = G.components.count,
        ∀ (j : Fin G.components.count) (x : K.Carrier),
          x ∈ D.piece (Fin.cast hc.symm j) ↔ ι x ∈ G.components.piece j := by
  obtain ⟨⟨Hselected⟩, hselected⟩ := G.selected_fibration i β hβ φ hsource hUi hopen K ι hι hrange
  have hc (j : Fin G.components.count) :
      ConnectedSpace (G.rawFibrePreimagePiece K ι hι j) := by
    by_cases hji : j = i
    · subst j
      exact hselected
    · let e := G.rawFibreUnselectedDiffeomorph (i := i) (β := β) (hβ := hβ) (φ := φ)
        (hsource := hsource) (hUi := hUi) K ι hι O hOs hO j hji
      have := G.components.connected j
      exact e.symm.surjective.connectedSpace e.symm.continuous
  have hF (j : Fin G.components.count) : CircleFibration K (G.rawFibrePreimagePiece K ι hι j) := by
    by_cases hji : j = i
    · subst j
      exact Hselected
    · exact (G.fibration j).ofDiffeomorph
        (G.rawFibreUnselectedDiffeomorph (i := i) (β := β) (hβ := hβ) (φ := φ)
          (hsource := hsource) (hUi := hUi) K ι hι O hOs hO j hji)
  let D : K.Components :=
    { count := G.components.count
      count_pos := G.components.count_pos
      piece := G.rawFibrePreimagePiece K ι hι
      closed := fun j => (G.components.closed j).preimage hι.contMDiff.continuous
      connected := hc
      disjoint := by
        intro j k hjk
        apply Set.disjoint_left.mpr
        intro x hxj hxk
        exact Set.disjoint_left.mp (G.components.disjoint hjk) hxj hxk
      covers := by
        ext x
        constructor
        · intro hx
          exact mem_univ x
        · intro hx
          have hi : ι x ∈ ⋃ j, (G.components.piece j : Set G.cutCarrier.Carrier) := by
            rw [G.components.covers]
            exact mem_univ _
          obtain ⟨j, hj⟩ := mem_iUnion.mp hi
          exact mem_iUnion.mpr ⟨j, hj⟩
      interior_connected := fun j => rawFibreInteriorConnected K
        (G.rawFibrePreimagePiece K ι hι j) (hc j) }
  exact ⟨D, ⟨hF⟩, rfl, fun j x => Iff.rfl⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RawGraphPresentation
