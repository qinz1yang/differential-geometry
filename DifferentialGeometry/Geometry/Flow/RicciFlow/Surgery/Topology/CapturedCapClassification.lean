module

public import DifferentialGeometry.Topology.ThreeManifold.CapCoverClassification
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapRegionStructure
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PositiveComponentModels
public import DifferentialGeometry.Geometry.Neck.ProjectivePresentation
public import DifferentialGeometry.Topology.Manifold.ClosedBall.Extension
public import DifferentialGeometry.Topology.ThreeManifold.RelativeBallReplacement
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Gluing
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.Sheaves.EtaleSpace
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.Dini
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.ThreeManifold.CappingCover
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Components
public import DifferentialGeometry.Topology.VanKampen.SimplyConnectedUnion
public import DifferentialGeometry.Topology.Manifold.ImmersionImageNhds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapChildGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PoincareStandardGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurgeryEventRealization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingSpatialNeck
public import DifferentialGeometry.Topology.ThreeManifold.SphericalCapping
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutBandCapSide
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff

public section

section

noncomputable section

section

open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

universe u
variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

include G in
theorem exists_protected_anchor_outside_of_scalar_gt
    (U : Set (H.event i).incoming.terminalRegularOpen)
    (hscalar : ∀ y ∈ U,
      ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ <
        metricScalarAt (H.event i).terminal.metric y)
    (z : (H.event i).transition.trace.tubes.core)
    (hz : z ∈ (H.event i).transition.trace.retainedCore) :
    ∃ y : (H.event i).incoming.terminalRegularOpen,
      ∃ hy : y.val ∈ (H.event i).transition.trace.tubes.core,
        ConnectedComponents.mk (⟨y.val, hy⟩ : (H.event i).transition.trace.tubes.core) =
          ConnectedComponents.mk z ∧
        metricScalarAt (H.event i).terminal.metric y ≤
          ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ ∧
        y.val ∉ (Subtype.val : (H.event i).incoming.terminalRegularOpen →
          (H.stage i.castSucc).Carrier) '' U := by
  obtain ⟨y, hy, hcomponent, hlow⟩ := G.retained_meets_protected
    (ConnectedComponents.mk z) ⟨z, rfl, hz⟩
  refine ⟨y, hy, hcomponent, hlow, ?_⟩
  rintro ⟨w, hw, heq⟩
  have hwy : w = y := Subtype.ext heq
  exact (hscalar y (hwy ▸ hw)).not_ge hlow

end DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

theorem exists_capCore_in_cutCore_of_terminal_cap_boundary_capture
    {U : Set E.incoming.terminalRegularOpen} (cap : DifferentialGeometry.Topology.ThreeManifold.CapCore U)
    (j : E.transition.trace.tubes.Index)
    (hinside : ∀ side : Bool, range (E.transition.trace.tubes.boundarySphere (j, side)) ⊆
      (Subtype.val : E.incoming.terminalRegularOpen → P.Carrier) '' interior U) :
    ∃ (b : E.transition.trace.tubes.Boundary) (K : Set P.Carrier), Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K) ∧
      K ⊆ (Subtype.val : E.incoming.terminalRegularOpen → P.Carrier) '' interior U ∧
      frontier K = range (E.transition.trace.tubes.boundarySphere b) ∧
      K ⊆ E.transition.trace.tubes.core := by
  have hsmooth : ∀ b : E.transition.trace.tubes.Boundary, IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞
      (E.transition.trace.tubes.boundarySphere b) :=
    fun b => DifferentialGeometry.Topology.ThreeManifold.isSmoothEmbedding_boundarySphere E.transition.trace.tubes
      b (E.transition.tube_smooth b.1)
  have hinterior := DifferentialGeometry.Topology.Embedding.image_interior_of_isOpenEmbedding
    E.incoming.terminalRegularOpen.isOpenEmbedding' U
  obtain ⟨b, K, hK, hKU, hfront, hcore⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.exists_capCore_in_cutCore_of_captured_boundary_spheres
      E.transition.trace.tubes j cap.nonempty_image_open.some hsmooth
      (fun side => hinterior ▸ hinside side)
  exact ⟨b, K, hK, hinterior.symm ▸ hKU, hfront, hcore⟩

end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent

end

section

open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

universe u
variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

include G in
theorem exists_discarded_capCore_component_of_terminal_cap_boundary_capture
    {U : Set (H.event i).incoming.terminalRegularOpen} (cap : DifferentialGeometry.Topology.ThreeManifold.CapCore U)
    (hscalar : ∀ y ∈ interior U,
      ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ <
        metricScalarAt (H.event i).terminal.metric y)
    (j : (H.event i).transition.trace.tubes.Index)
    (hinside : ∀ side : Bool, range ((H.event i).transition.trace.tubes.boundarySphere (j, side)) ⊆
      (Subtype.val : (H.event i).incoming.terminalRegularOpen → (H.stage i.castSucc).Carrier) ''
        interior U) :
    ∃ (b : (H.event i).transition.trace.tubes.Boundary) (K : Set (H.stage i.castSucc).Carrier), Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K) ∧
      K ⊆ (Subtype.val : (H.event i).incoming.terminalRegularOpen → (H.stage i.castSucc).Carrier) ''
        interior U ∧
      frontier K = range ((H.event i).transition.trace.tubes.boundarySphere b) ∧
      K ⊆ (H.event i).transition.trace.tubes.core ∧
      (∀ z : (H.event i).transition.trace.tubes.core, z.val ∈ K →
        connectedComponent z = (Subtype.val : (H.event i).transition.trace.tubes.core →
          (H.stage i.castSucc).Carrier) ⁻¹' K) ∧
      ∀ z : (H.event i).transition.trace.tubes.core, z.val ∈ K →
        z ∉ (H.event i).transition.trace.retainedCore := by
  obtain ⟨b, K, hK, hKU, hfront, hcore⟩ :=
    (H.event i).exists_capCore_in_cutCore_of_terminal_cap_boundary_capture cap j hinside
  have hcomponent (z : (H.event i).transition.trace.tubes.core) (hz : z.val ∈ K) :
      connectedComponent z = (Subtype.val : (H.event i).transition.trace.tubes.core →
        (H.stage i.castSucc).Carrier) ⁻¹' K :=
    DifferentialGeometry.Topology.ThreeManifold.connectedComponent_eq_preimage_of_capCore_of_boundarySphere (H.event i).transition.trace.tubes
      hK.some hcore b hfront ((H.event i).transition.tube_smooth b.1) z hz
  refine ⟨b, K, hK, hKU, hfront, hcore, hcomponent, ?_⟩
  intro z hz hretained
  obtain ⟨y, hy, heq, _, hyout⟩ := G.exists_protected_anchor_outside_of_scalar_gt (interior U) hscalar z hretained
  have hyz : (⟨y.val, hy⟩ : (H.event i).transition.trace.tubes.core) ∈ connectedComponent z :=
    ConnectedComponents.coe_eq_coe'.mp heq
  have hyK : y.val ∈ K := by
    change (⟨y.val, hy⟩ : (H.event i).transition.trace.tubes.core) ∈
      (Subtype.val : (H.event i).transition.trace.tubes.core → (H.stage i.castSucc).Carrier) ⁻¹' K
    rw [← hcomponent z hz]
    exact hyz
  exact hyout (hKU hyK)

end DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

end
end

end

noncomputable section

section

open Set
open scoped Manifold
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

theorem image_capCore_union_cap_eq_componentSet
    {K : Set M.Carrier} (cap : DifferentialGeometry.Topology.ThreeManifold.CapCore K) (hK : K ⊆ T.core)
    (b : T.Boundary) (hfront : frontier K = range (T.boundarySphere b))
    (x : T.core) (hx : x.val ∈ K) :
    C.coreInclusion '' (Subtype.val ⁻¹' K : Set T.core) ∪ range (C.cap b) =
      N.componentSet (ConnectedComponents.mk (C.coreInclusion x)) := by
  have hcomp : connectedComponent x = (Subtype.val ⁻¹' K : Set T.core) :=
    DifferentialGeometry.Topology.ThreeManifold.connectedComponent_eq_preimage_of_capCore_of_boundarySphere T.toTopological
      cap hK b hfront (T.smooth b.1) x hx
  rw [ClosedOrientedManifold.componentSet_mk, ← hcomp]
  apply C.image_coreComponent_union_cap_eq_connectedComponent x b
  · intro z
    rw [hcomp]
    change T.boundarySphere b z ∈ K
    exact cap.isCompact_carrier.isClosed.frontier_subset (hfront.symm ▸ mem_range_self z)
  · intro b' hb'
    obtain ⟨z, hz⟩ := hb'
    rw [hcomp] at hz
    exact T.toTopological.eq_of_boundarySphere_mem_of_frontier_eq hK b hfront hz

end DifferentialGeometry.Topology.SphericalCapping

end

section

open Set
open DifferentialGeometry.Geometry.Metric.SolutionBasic (SolutionFamily)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

theorem isPoincareStandard_component_of_capCore_frontier
    {K : Set M.Carrier} (cap : DifferentialGeometry.Topology.ThreeManifold.CapCore K) (hK : K ⊆ T.core)
    (b : T.Boundary) (hfront : frontier K = range (T.boundarySphere b))
    (x : T.core) (hx : x.val ∈ K) :
    isPoincareStandard (N.component (ConnectedComponents.mk (C.coreInclusion x))).Carrier :=
  C.isPoincareStandard_component_of_capCore_and_cap_cover cap hK b _
    (C.image_capCore_union_cap_eq_componentSet cap hK b hfront x hx)

theorem exists_isPoincareStandard_component_of_spatialNeck_center_close
    {J : Analysis.TimeInterval.RealTimeInterval} {S : SolutionFamily (I := ThreeManifold.CapCore.ThreeSpaceModel) (M := M.Carrier)}
    {eps epsc t : ℝ} {x p : M.Carrier} {U : Set M.Carrier} (cap : LocalCap S J epsc x t U)
    (hdepth : ∀ y ∈ cap.tube,
      10000 / Real.sqrt (S.scalar t x) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x y)
    (nk : Geometry.Neck.SpatialNeck (S.metric t) eps p) (a : T.Index)
    (hmap : ∀ q : ThreeManifold.TubeDomain, q.2.val ∈ Icc (-1 : ℝ) 1 →
      T.tube a q = nk.map (q.1, q.2.val))
    (hclose : riemannianEDistOf (S.metric t) x p +
      ENNReal.ofReal (7 * Real.sqrt (1 + eps) / Real.sqrt (metricScalarAt (S.metric t) p)) <
        ENNReal.ofReal (10000 / Real.sqrt (S.scalar t x)))
    (hanchor : ∀ j : T.Index, j ≠ a → ∃ z ∈ T.removedBand j, z ∉ interior cap.core.carrier) :
    ∃ (side : Bool) (K : Set M.Carrier), Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K) ∧
      K ⊆ interior cap.core.carrier ∧ frontier K = range (T.boundarySphere (a, side)) ∧
      K ⊆ T.core ∧ ∀ z : T.core, z.val ∈ K →
        isPoincareStandard (N.component (ConnectedComponents.mk (C.coreInclusion z))).Carrier := by
  obtain ⟨side, K, hK, hKU, hfront, hcore⟩ :=
    T.toTopological.exists_capCore_in_cutCore_of_spatialNeck_center_close
      cap hdepth nk a hmap hclose hanchor
  exact ⟨side, K, hK, hKU, hfront, hcore, fun z hz =>
    C.isPoincareStandard_component_of_capCore_frontier
      hK.some hcore (a, side) hfront z hz⟩

end DifferentialGeometry.Topology.SphericalCapping

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem isPoincareStandard_discardedComponent_of_capCore_frontier
    {K : Set M.Carrier} (cap : DifferentialGeometry.Topology.ThreeManifold.CapCore K) (hK : K ⊆ E.tubes.core)
    (b : E.tubes.Boundary) (hfront : frontier K = range (E.tubes.boundarySphere b))
    (x : E.tubes.core) (hx : x.val ∈ K) (d : E.discarded.Carrier)
    (hd : E.presentation (E.capping.coreInclusion x) = Sum.inr d) :
    isPoincareStandard (E.discarded.component (ConnectedComponents.mk d)).Carrier := by
  have hstd := E.capping.isPoincareStandard_component_of_capCore_frontier
    cap hK b hfront x hx
  obtain ⟨e⟩ := E.cappedDiscardedPresentationRealization x d hd
  exact isPoincareStandard_of_diffeomorph e.val.symm hstd

end DifferentialGeometry.Topology.SphericalCutCapTransition

end

section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.SolutionBasic (SolutionFamily)
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem exists_isPoincareStandard_discardedComponent_of_capCore_frontier
    (hc : SmoothCutCapCompletion E)
    {K : Set P.Carrier} (cap : DifferentialGeometry.Topology.ThreeManifold.CapCore K) (hcore : K ⊆ E.trace.tubes.core)
    (b : E.trace.tubes.Boundary) (hfront : frontier K = range (E.trace.tubes.boundarySphere b))
    (z : E.trace.tubes.core) (hz : z.val ∈ K) (hn : z ∉ E.trace.retainedCore) :
    ∃ d : D.Carrier, E.trace.presentation (E.trace.capping.coreInclusion z) = Sum.inr d ∧
      DifferentialGeometry.Topology.isPoincareStandard
        (D.toClosedOrientedManifold.component (ConnectedComponents.mk d)).Carrier := by
  obtain ⟨d, hd⟩ : ∃ d : D.Carrier,
      E.trace.presentation (E.trace.capping.coreInclusion z) = Sum.inr d := by
    cases hp : E.trace.presentation (E.trace.capping.coreInclusion z) with
    | inl q => exact (hn ⟨q, hp⟩).elim
    | inr d => exact ⟨d, rfl⟩
  refine ⟨d, hd, ?_⟩
  let X := SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition E hc
  have hdx : X.presentation (X.capping.coreInclusion z) = Sum.inr d :=
    (congrArg E.presentation
      (Surgery.ofSmoothCutCapTransition_coreInclusion E hc z)).trans
        ((congrFun E.presentation_eq _).trans hd)
  exact X.isPoincareStandard_discardedComponent_of_capCore_frontier
    cap hcore b hfront z hz d hdx

theorem exists_isPoincareStandard_discardedComponent_of_capCore_frontier_of_scalar_gap
    (hc : SmoothCutCapCompletion E)
    {J : Analysis.TimeInterval.RealTimeInterval} {S : SolutionFamily (I := ThreeManifold.CapCore.ThreeSpaceModel) (M := P.Carrier)}
    {eps C1 C2 t : ℝ} {x : P.Carrier}
    (W : CanonicalWitness S J eps C1 C2 x t)
    {K : Set P.Carrier} (cap : DifferentialGeometry.Topology.ThreeManifold.CapCore K) (hKU : K ⊆ W.domain.carrier)
    (hcore : K ⊆ E.trace.tubes.core) (b : E.trace.tubes.Boundary)
    (hfront : frontier K = range (E.trace.tubes.boundarySphere b))
    (z : E.trace.tubes.core) (hz : z.val ∈ K)
    (hlow : z ∈ E.trace.retainedCore →
      ∃ y : E.trace.tubes.core, ConnectedComponents.mk y = ConnectedComponents.mk z ∧
        C2 * S.scalar t y.val < S.scalar t x) :
    ∃ d : D.Carrier, E.trace.presentation (E.trace.capping.coreInclusion z) = Sum.inr d ∧
      DifferentialGeometry.Topology.isPoincareStandard
        (D.toClosedOrientedManifold.component (ConnectedComponents.mk d)).Carrier := by
  have hcomponent : connectedComponent z = (Subtype.val ⁻¹' K : Set E.trace.tubes.core) :=
    DifferentialGeometry.Topology.ThreeManifold.connectedComponent_eq_preimage_of_capCore_of_boundarySphere E.trace.tubes
      cap hcore b hfront (E.tube_smooth b.1) z hz
  have hC2 : 0 < C2 := zero_lt_one.trans_le W.one_le_comparison_constant
  have hn : z ∉ E.trace.retainedCore := by
    intro hret
    obtain ⟨y, hy, hscalar⟩ := hlow hret
    have hyK : y.val ∈ K := by
      change y ∈ (Subtype.val ⁻¹' K : Set E.trace.tubes.core)
      rw [← hcomponent]
      exact ConnectedComponents.coe_eq_coe'.mp hy
    have hbound := mul_le_mul_of_nonneg_left (W.scalar_bounds y.val (hKU hyK)).1 hC2.le
    rw [← mul_assoc, mul_inv_cancel₀ hC2.ne', one_mul] at hbound
    exact hscalar.not_ge hbound
  exact E.exists_isPoincareStandard_discardedComponent_of_capCore_frontier
    hc cap hcore b hfront z hz hn

theorem exists_isPoincareStandard_discardedComponent_of_spatialNeck_center_close
    (hc : SmoothCutCapCompletion E)
    {J : Analysis.TimeInterval.RealTimeInterval} {S : SolutionFamily (I := ThreeManifold.CapCore.ThreeSpaceModel) (M := P.Carrier)}
    {eps epsc C1 C2 t : ℝ} {x p : P.Carrier}
    (W : CanonicalWitness S J epsc C1 C2 x t)
    (cap : LocalCap S J epsc x t W.domain.carrier)
    (hdepth : ∀ y ∈ cap.tube,
      10000 / Real.sqrt (S.scalar t x) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x y)
    (nk : Geometry.Neck.SpatialNeck (S.metric t) eps p) (a : E.trace.tubes.Index)
    (hmap : ∀ q : TubeDomain, q.2.val ∈ Icc (-1 : ℝ) 1 →
      E.trace.tubes.tube a q = nk.map (q.1, q.2.val))
    (hclose : riemannianEDistOf (S.metric t) x p +
      ENNReal.ofReal (7 * Real.sqrt (1 + eps) / Real.sqrt (metricScalarAt (S.metric t) p)) <
        ENNReal.ofReal (10000 / Real.sqrt (S.scalar t x)))
    (hanchor : ∀ j : E.trace.tubes.Index, j ≠ a →
      ∃ z ∈ E.trace.tubes.removedBand j, z ∉ interior cap.core.carrier)
    (hlow : ∀ z : E.trace.tubes.core, z ∈ E.trace.retainedCore →
      ∃ y : E.trace.tubes.core, ConnectedComponents.mk y = ConnectedComponents.mk z ∧
        C2 * S.scalar t y.val < S.scalar t x) :
    ∃ (side : Bool) (K : Set P.Carrier), Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K) ∧
      K ⊆ interior cap.core.carrier ∧ frontier K = range (E.trace.tubes.boundarySphere (a, side)) ∧
      K ⊆ E.trace.tubes.core ∧ ∀ z : E.trace.tubes.core, z.val ∈ K →
        ∃ d : D.Carrier, E.trace.presentation (E.trace.capping.coreInclusion z) = Sum.inr d ∧
          DifferentialGeometry.Topology.isPoincareStandard
            (D.toClosedOrientedManifold.component (ConnectedComponents.mk d)).Carrier := by
  obtain ⟨side, K, hK, hKU, hfront, hcore⟩ :=
    E.trace.tubes.exists_capCore_in_cutCore_of_spatialNeck_center_close
      cap hdepth nk a hmap hclose hanchor
  refine ⟨side, K, hK, hKU, hfront, hcore, ?_⟩
  intro z hz
  exact E.exists_isPoincareStandard_discardedComponent_of_capCore_frontier_of_scalar_gap
    hc W hK.some (hKU.trans (interior_subset.trans (cap.core_inside.trans interior_subset)))
    hcore (a, side) hfront z hz (hlow z)

end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

end

end

section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

universe u
variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

include G in
theorem exists_isPoincareStandard_discardedComponent_of_terminal_cap_boundary_capture
    (hc : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion (H.event i).transition)
    {U : Set (H.event i).incoming.terminalRegularOpen} (cap : DifferentialGeometry.Topology.ThreeManifold.CapCore U)
    (hscalar : ∀ y ∈ interior U,
      ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ <
        metricScalarAt (H.event i).terminal.metric y)
    (j : (H.event i).transition.trace.tubes.Index)
    (hinside : ∀ side : Bool, range ((H.event i).transition.trace.tubes.boundarySphere (j, side)) ⊆
      (Subtype.val : (H.event i).incoming.terminalRegularOpen → (H.stage i.castSucc).Carrier) ''
        interior U) :
    ∃ (b : (H.event i).transition.trace.tubes.Boundary) (K : Set (H.stage i.castSucc).Carrier), Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K) ∧
      K ⊆ (Subtype.val : (H.event i).incoming.terminalRegularOpen → (H.stage i.castSucc).Carrier) ''
        interior U ∧
      frontier K = range ((H.event i).transition.trace.tubes.boundarySphere b) ∧
      K ⊆ (H.event i).transition.trace.tubes.core ∧
      ∀ z : (H.event i).transition.trace.tubes.core, z.val ∈ K →
        ∃ d : (H.event i).discarded.Carrier,
          (H.event i).transition.trace.presentation
            ((H.event i).transition.trace.capping.coreInclusion z) = Sum.inr d ∧
          DifferentialGeometry.Topology.isPoincareStandard
            ((H.event i).discarded.toClosedOrientedManifold.component
              (ConnectedComponents.mk d)).Carrier := by
  obtain ⟨b, K, hK, hKU, hfront, hcore, _, hdiscard⟩ :=
    G.exists_discarded_capCore_component_of_terminal_cap_boundary_capture cap hscalar j hinside
  refine ⟨b, K, hK, hKU, hfront, hcore, ?_⟩
  intro z hz
  exact (H.event i).transition.exists_isPoincareStandard_discardedComponent_of_capCore_frontier
    hc hK.some hcore b hfront z hz (hdiscard z hz)

end DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

end

section

open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

universe u
variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (R : GeometricCutoffRecord H i parameters)

include R in
theorem exists_late_isPoincareStandard_discardedComponent_of_cap
    (hc : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion (H.event i).transition)
    {eps η : ℝ} (hsmall : eps < 1 / 11) (heps : ∀ j, R.delta j ≤ eps) (hη : 0 < η) :
    ∃ d ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ t ∈ Ioo d (H.time i.succ), ∀ (epsc C1 C2 : ℝ) (x : (H.stage i.castSucc).Carrier),
        ∀ (W : CanonicalWitness (H.event i).incoming.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ (H.event i).incoming.lt) epsc C1 C2 x t)
          (cap : LocalCap (H.event i).incoming.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ (H.event i).incoming.lt) epsc x t W.domain.carrier),
          (∀ y ∈ cap.tube, 10000 / Real.sqrt ((H.event i).incoming.flow.scalar t x) ≤
            DifferentialGeometry.Geometry.Neck.metricDistance ((H.event i).incoming.flow.metric t) x y) →
          ∀ j : (H.event i).transition.trace.tubes.Index,
            riemannianEDistOf ((H.event i).incoming.flow.metric t) x (R.neck j).center.val +
              ENNReal.ofReal (7 * Real.sqrt (1 + eps) /
                Real.sqrt (metricScalarAt ((H.event i).incoming.flow.metric t) (R.neck j).center.val)) <
              ENNReal.ofReal (10000 / Real.sqrt ((H.event i).incoming.flow.scalar t x)) →
            C2 * (((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ + η) <
              (H.event i).incoming.flow.scalar t x →
            ∃ (b : (H.event i).transition.trace.tubes.Boundary)
              (K : Set (H.stage i.castSucc).Carrier), Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K) ∧
              K ⊆ interior cap.core.carrier ∧
              frontier K = range ((H.event i).transition.trace.tubes.boundarySphere b) ∧
              K ⊆ (H.event i).transition.trace.tubes.core ∧
              ∀ z : (H.event i).transition.trace.tubes.core, z.val ∈ K →
                ∃ y : (H.event i).discarded.Carrier,
                  (H.event i).transition.trace.presentation
                    ((H.event i).transition.trace.capping.coreInclusion z) = Sum.inr y ∧
                  DifferentialGeometry.Topology.isPoincareStandard
                    ((H.event i).discarded.toClosedOrientedManifold.component
                      (ConnectedComponents.mk y)).Carrier := by
  obtain ⟨d₀, hd₀, hnecks⟩ := R.exists_late_spatialNecks hsmall heps
  obtain ⟨d₁, hd₁, hgap⟩ := R.exists_late_retained_component_scalar_gap hη
  refine ⟨max d₀ d₁, ⟨hd₀.1.trans (le_max_left _ _), max_lt hd₀.2 hd₁.2⟩, ?_⟩
  intro t ht epsc C1 C2 x W cap hdepth j hclose hhigh
  have ht₀ : t ∈ Ioo d₀ (H.time i.succ) := ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
  have ht₁ : t ∈ Ioo d₁ (H.time i.succ) := ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩
  obtain ⟨nk, _, hmap⟩ := hnecks t ht₀ j
  have hinside := (H.event i).transition.trace.tubes.closedBand_subset_cap_core_interior_of_spatialNeck_center_close
    cap hdepth nk j (fun q _ => (hmap q).symm) hclose
  have hsmooth : ∀ b : (H.event i).transition.trace.tubes.Boundary,
      IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ ((H.event i).transition.trace.tubes.boundarySphere b) :=
    fun b => DifferentialGeometry.Topology.ThreeManifold.isSmoothEmbedding_boundarySphere (H.event i).transition.trace.tubes b
      ((H.event i).transition.tube_smooth b.1)
  obtain ⟨b, K, hK, hKU, hfront, hcore⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.exists_capCore_in_cutCore_of_captured_boundary_spheres
      (H.event i).transition.trace.tubes j cap.coreModel hsmooth
      ((H.event i).transition.trace.tubes.central_and_boundary_spheres_subset_of_closedBand_subset
        j hinside).2
  refine ⟨b, K, hK, hKU, hfront, hcore, ?_⟩
  intro z hz
  exact (H.event i).transition.exists_isPoincareStandard_discardedComponent_of_capCore_frontier_of_scalar_gap
    hc W hK.some (hKU.trans (interior_subset.trans (cap.core_inside.trans interior_subset)))
    hcore b hfront z hz (hgap t ht₁ C2 (zero_le_one.trans W.one_le_comparison_constant) x hhigh z)

end DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

end
