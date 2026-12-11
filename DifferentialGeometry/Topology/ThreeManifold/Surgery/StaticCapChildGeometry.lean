module

public import DifferentialGeometry.Topology.ClosedBall.OpenAnnulus
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.WorldBridges
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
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
public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCarrierCollaredStarCover
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCarrierCoreCapCoverFrontier
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCarrierSeamCollarReduction.Defs
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCoreNeighborhood

@[expose] public section

section ChildCapInteriorSource


noncomputable section

open Set

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

universe u



variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem childCap_image_compl_range_sphereToThreeBall (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) :
    E.childCap c b '' (Set.range Topology.Manifold.sphereToThreeBall)ᶜ =
      Set.range (E.childCap c b) \ Set.range (E.childCoreInclusion c) := by
  have hrange : E.childCap c b '' Set.range Topology.Manifold.sphereToThreeBall =
      Set.range (E.childSeamSphere c b) := by
    rw [← Set.range_comp]
    congr 1
    exact funext (E.childCap_boundary_eq c b)
  rw [compl_eq_univ_sdiff, Set.image_sdiff (E.childCap_isEmbedding c b).injective,
    Set.image_univ, hrange, ← E.range_childCoreInclusion_inter_range_childCap]
  ext x
  simp only [Set.mem_sdiff, Set.mem_inter_iff]
  tauto

private theorem isOpen_range_childCap_sdiff_range_childCoreInclusion (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) :
    IsOpen (Set.range (E.childCap c b) \ Set.range (E.childCoreInclusion c)) := by
  rw [← E.childCap_image_compl_range_sphereToThreeBall c b]
  exact E.isOpen_childCap_image_of_disjoint_boundary c b
    (isCompact_range Topology.Manifold.sphereToThreeBall.continuous).isClosed.isOpen_compl (Set.Subset.refl _)

def childCapInterior (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    Set (SmoothCutCapTransition.ChildCarrier c) :=
  Set.range (E.childCap c b) \ Set.range (E.childCoreInclusion c)

theorem isOpen_childCapInterior (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    IsOpen (E.childCapInterior c b) :=
  E.isOpen_range_childCap_sdiff_range_childCoreInclusion c b

theorem pairwise_disjoint_childCapInterior (c : ConnectedComponents Q.Carrier) :
    Pairwise fun b b' => Disjoint (E.childCapInterior c b) (E.childCapInterior c b') := by
  intro b b' hne
  exact (E.disjoint_range_childCap hne).mono Set.sdiff_subset Set.sdiff_subset

theorem childCoreNeighborhood_union_iUnion_childCapInterior
    (c : ConnectedComponents Q.Carrier) {r : ℝ} (hr : r < 1) :
    E.childCoreNeighborhood c r ∪ ⋃ b : E.ChildCapBoundary c, E.childCapInterior c b = univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hcore : x ∈ Set.range (E.childCoreInclusion c)
  · exact Or.inl (E.range_childCoreInclusion_subset_childCoreNeighborhood c hr hcore)
  · have hcov : x ∈ Set.range (E.childCoreInclusion c) ∪
        ⋃ b : E.ChildCapBoundary c, Set.range (E.childCap c b) := by
      rw [E.range_childCoreInclusion_union_range_childCap]
      trivial
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hcov.resolve_left hcore)
    exact Or.inr (Set.mem_iUnion.mpr ⟨b, hb, hcore⟩)

theorem childCap_not_mem_core_iff (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) (x : Topology.Manifold.ThreeBall) :
    E.childCap c b x ∉ Set.range (E.childCoreInclusion c) ↔ ‖x.1‖ < 1 := by
  have hxle : ‖x.1‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using x.2
  have hmem : E.childCap c b x ∈
      E.childCap c b '' (Set.range Topology.Manifold.sphereToThreeBall)ᶜ ↔
        x ∉ Set.range Topology.Manifold.sphereToThreeBall := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact (E.childCap_isEmbedding c b).injective hyx ▸ hy
    · exact fun hx => ⟨x, hx, rfl⟩
  rw [E.childCap_image_compl_range_sphereToThreeBall] at hmem
  simp only [Set.mem_sdiff, Set.mem_range_self, true_and] at hmem
  rw [hmem]
  constructor
  · intro hx
    apply lt_of_le_of_ne hxle
    intro hn
    exact hx ⟨⟨x.1, by simpa using hn⟩, Subtype.ext rfl⟩
  · rintro hx ⟨y, hy⟩
    have hn : ‖x.1‖ = 1 := by
      rw [← hy]
      exact norm_eq_of_mem_sphere y
    exact (ne_of_lt hx) hn

theorem childCap_mem_childCapInterior_iff (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) (x : Topology.Manifold.ThreeBall) :
    E.childCap c b x ∈ E.childCapInterior c b ↔ ‖x.1‖ < 1 := by
  change (_ ∈ Set.range (E.childCap c b) ∧ _) ↔ _
  simp only [Set.mem_range_self, true_and, E.childCap_not_mem_core_iff]

def childCapInteriorMap (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) :
    C(Metric.ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1,
      E.childCapInterior c b) where
  toFun x := ⟨E.childCap c b ⟨x.1, Metric.ball_subset_closedBall x.2⟩,
    ⟨Set.mem_range_self _, (E.childCap_not_mem_core_iff c b _).mpr (by simpa only [Metric.mem_ball, dist_zero_right] using x.2)⟩⟩
  continuous_toFun :=
    ((E.childCap c b).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

def childCapInteriorHomeomorph (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) :
    Metric.ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 ≃ₜ
      E.childCapInterior c b := by
  have he : _root_.Topology.IsEmbedding (E.childCapInteriorMap c b) := by
    apply _root_.Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    change _root_.Topology.IsEmbedding (E.childCap c b ∘ _)
    apply (E.childCap_isEmbedding c b).comp
    apply _root_.Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    exact _root_.Topology.IsEmbedding.subtypeVal
  apply he.toHomeomorphOfSurjective
  intro x
  obtain ⟨z, hz⟩ := x.2.1
  have hn : ‖z.1‖ < 1 := (E.childCap_not_mem_core_iff c b z).mp (hz ▸ x.2.2)
  refine ⟨⟨z.1, by simpa only [Metric.mem_ball, dist_zero_right] using hn⟩, ?_⟩
  exact Subtype.ext hz

theorem simplyConnectedSpace_childCapInterior (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) :
    SimplyConnectedSpace (E.childCapInterior c b) := by
  let : ContractibleSpace (Metric.ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1) :=
    Metric.contractibleSpace_ball (by norm_num)
  exact (E.childCapInteriorHomeomorph c b).symm.toHomotopyEquiv.simplyConnectedSpace

@[simp] theorem childCapInteriorHomeomorph_apply_val (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) (x : Metric.ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1) :
    ((E.childCapInteriorHomeomorph c b x : E.childCapInterior c b) : SmoothCutCapTransition.ChildCarrier c) =
      E.childCap c b ⟨x.1, Metric.ball_subset_closedBall x.2⟩ := rfl

def annulusToThreeBall (r : ℝ) :
    C({x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // r < ‖x‖ ∧ ‖x‖ < 1}, Topology.Manifold.ThreeBall) where
  toFun x := ⟨x.1, mem_closedBall_zero_iff.mpr x.2.2.le⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def childCapOpenAnnulusMap (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) (r : ℝ) :
    C({x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // r < ‖x‖ ∧ ‖x‖ < 1},
      ↥(E.childCoreNeighborhood c r ∩ E.childCapInterior c b)) where
  toFun x := ⟨E.childCap c b (annulusToThreeBall r x),
    ⟨(E.childCap_mem_childCoreNeighborhood_iff c b r _).mpr x.2.1,
      (E.childCap_mem_childCapInterior_iff c b _).mpr x.2.2⟩⟩
  continuous_toFun :=
    ((E.childCap c b).continuous.comp (annulusToThreeBall r).continuous).subtype_mk _

def childCoreNeighborhoodCapInteriorHomeomorph (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) (r : ℝ) :
    {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // r < ‖x‖ ∧ ‖x‖ < 1} ≃ₜ
      ↥(E.childCoreNeighborhood c r ∩ E.childCapInterior c b) := by
  have he : _root_.Topology.IsEmbedding (E.childCapOpenAnnulusMap c b r) := by
    apply _root_.Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    change _root_.Topology.IsEmbedding (E.childCap c b ∘ annulusToThreeBall r)
    apply (E.childCap_isEmbedding c b).comp
    apply _root_.Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    exact _root_.Topology.IsEmbedding.subtypeVal
  apply he.toHomeomorphOfSurjective
  intro x
  obtain ⟨z, hz⟩ := x.2.2.1
  have hlo : r < ‖z.1‖ := (E.childCap_mem_childCoreNeighborhood_iff c b r z).mp (hz ▸ x.2.1)
  have hhi : ‖z.1‖ < 1 := (E.childCap_mem_childCapInterior_iff c b z).mp (hz ▸ x.2.2)
  refine ⟨⟨z.1, hlo, hhi⟩, ?_⟩
  exact Subtype.ext hz

@[simp] theorem childCoreNeighborhoodCapInteriorHomeomorph_apply_val
    (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) (r : ℝ)
    (x : {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // r < ‖x‖ ∧ ‖x‖ < 1}) :
    ((E.childCoreNeighborhoodCapInteriorHomeomorph c b r x :
      ↥(E.childCoreNeighborhood c r ∩ E.childCapInterior c b)) : SmoothCutCapTransition.ChildCarrier c) =
      E.childCap c b ⟨x.1, mem_closedBall_zero_iff.mpr x.2.2.le⟩ := rfl

theorem simplyConnectedSpace_childCoreNeighborhood_inter_childCapInterior
    (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) {r : ℝ}
    (hr1 : r < 1) :
    SimplyConnectedSpace ↥(E.childCoreNeighborhood c r ∩ E.childCapInterior c b) := by
  let : SimplyConnectedSpace (Metric.sphere (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1) :=
    DifferentialGeometry.Topology.sphereTwoSimplyConnectedSpace
  let : SimplyConnectedSpace ({x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // r < ‖x‖ ∧ ‖x‖ < 1}) := by
    by_cases hr : 0 ≤ r
    · exact DifferentialGeometry.Topology.simplyConnectedSpace_annulus hr hr1
    · have hr0 : r < 0 := lt_of_not_ge hr
      have hmodel : {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace | r < ‖x‖ ∧ ‖x‖ < 1} =
          Metric.ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 := by
        ext x
        simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
        exact and_iff_right (hr0.trans_le (norm_nonneg x))
      let : ContractibleSpace (Metric.ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1) :=
        Metric.contractibleSpace_ball (by norm_num)
      exact (Homeomorph.setCongr hmodel).toHomotopyEquiv.simplyConnectedSpace
  exact (E.childCoreNeighborhoodCapInteriorHomeomorph c b r).symm.toHomotopyEquiv.simplyConnectedSpace



end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

end
end ChildCapInteriorSource

section MetricCutCapEventWitnessesSource


section

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

universe u

end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

end

end

end MetricCutCapEventWitnessesSource


section StaticNeckChildCoreSource


noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

universe u

namespace CutCapTopology

variable {M Q D N : Type*} [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace D]
  [TopologicalSpace N]

end CutCapTopology

namespace GeometricCutoffRecord

end GeometricCutoffRecord

end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

end
end StaticNeckChildCoreSource
