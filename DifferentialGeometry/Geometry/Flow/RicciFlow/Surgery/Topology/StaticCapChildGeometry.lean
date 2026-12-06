module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCoreNeighborhood
public import DifferentialGeometry.Topology.ClosedBall.OpenAnnulus
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.WorldBridges
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapWitnessReparametrization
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
public import DifferentialGeometry.Geometry.Manifold.OrientedThreeStage.Components
public import DifferentialGeometry.Topology.VanKampen.SimplyConnectedUnion
public import DifferentialGeometry.Topology.Manifold.ImmersionImageNhds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff

@[expose] public section

section ChildCapInteriorSource


noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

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
    C(Metric.ball (0 : ThreeSpace) 1,
      E.childCapInterior c b) where
  toFun x := ⟨E.childCap c b ⟨x.1, Metric.ball_subset_closedBall x.2⟩,
    ⟨Set.mem_range_self _, (E.childCap_not_mem_core_iff c b _).mpr (by simpa only [Metric.mem_ball, dist_zero_right] using x.2)⟩⟩
  continuous_toFun :=
    ((E.childCap c b).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

def childCapInteriorHomeomorph (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) :
    Metric.ball (0 : ThreeSpace) 1 ≃ₜ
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
  let : ContractibleSpace (Metric.ball (0 : ThreeSpace) 1) :=
    Metric.contractibleSpace_ball (by norm_num)
  exact (E.childCapInteriorHomeomorph c b).symm.toHomotopyEquiv.simplyConnectedSpace

@[simp] theorem childCapInteriorHomeomorph_apply_val (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) (x : Metric.ball (0 : ThreeSpace) 1) :
    ((E.childCapInteriorHomeomorph c b x : E.childCapInterior c b) : SmoothCutCapTransition.ChildCarrier c) =
      E.childCap c b ⟨x.1, Metric.ball_subset_closedBall x.2⟩ := rfl

def annulusToThreeBall (r : ℝ) :
    C({x : ThreeSpace // r < ‖x‖ ∧ ‖x‖ < 1}, Topology.Manifold.ThreeBall) where
  toFun x := ⟨x.1, mem_closedBall_zero_iff.mpr x.2.2.le⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def childCapOpenAnnulusMap (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) (r : ℝ) :
    C({x : ThreeSpace // r < ‖x‖ ∧ ‖x‖ < 1},
      ↥(E.childCoreNeighborhood c r ∩ E.childCapInterior c b)) where
  toFun x := ⟨E.childCap c b (annulusToThreeBall r x),
    ⟨(E.childCap_mem_childCoreNeighborhood_iff c b r _).mpr x.2.1,
      (E.childCap_mem_childCapInterior_iff c b _).mpr x.2.2⟩⟩
  continuous_toFun :=
    ((E.childCap c b).continuous.comp (annulusToThreeBall r).continuous).subtype_mk _

def childCoreNeighborhoodCapInteriorHomeomorph (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) (r : ℝ) :
    {x : ThreeSpace // r < ‖x‖ ∧ ‖x‖ < 1} ≃ₜ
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
    (x : {x : ThreeSpace // r < ‖x‖ ∧ ‖x‖ < 1}) :
    ((E.childCoreNeighborhoodCapInteriorHomeomorph c b r x :
      ↥(E.childCoreNeighborhood c r ∩ E.childCapInterior c b)) : SmoothCutCapTransition.ChildCarrier c) =
      E.childCap c b ⟨x.1, mem_closedBall_zero_iff.mpr x.2.2.le⟩ := rfl

theorem simplyConnectedSpace_childCoreNeighborhood_inter_childCapInterior
    (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) {r : ℝ}
    (hr1 : r < 1) :
    SimplyConnectedSpace ↥(E.childCoreNeighborhood c r ∩ E.childCapInterior c b) := by
  let : SimplyConnectedSpace (Metric.sphere (0 : ThreeSpace) 1) :=
    DifferentialGeometry.Topology.sphereTwoSimplyConnectedSpace
  let : SimplyConnectedSpace ({x : ThreeSpace // r < ‖x‖ ∧ ‖x‖ < 1}) := by
    by_cases hr : 0 ≤ r
    · exact DifferentialGeometry.Topology.simplyConnectedSpace_annulus hr hr1
    · have hr0 : r < 0 := lt_of_not_ge hr
      have hmodel : {x : ThreeSpace | r < ‖x‖ ∧ ‖x‖ < 1} =
          Metric.ball (0 : ThreeSpace) 1 := by
        ext x
        simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
        exact and_iff_right (hr0.trans_le (norm_nonneg x))
      let : ContractibleSpace (Metric.ball (0 : ThreeSpace) 1) :=
        Metric.contractibleSpace_ball (by norm_num)
      exact (Homeomorph.setCongr hmodel).toHomotopyEquiv.simplyConnectedSpace
  exact (E.childCoreNeighborhoodCapInteriorHomeomorph c b r).symm.toHomotopyEquiv.simplyConnectedSpace

end SmoothCutCapTransition

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end ChildCapInteriorSource

section MetricCutCapEventWitnessesSource


section

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private def sphereTwoPoint : Sphere 2 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, PiLp.norm_single]
    norm_num⟩

theorem nonempty_source_of_metricCutCapEvent {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : MetricCutCapEvent P Q a s) : Nonempty P.Carrier :=
  E.transition.source_nonempty

theorem nontrivial_of_metricCutCapEvent {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : MetricCutCapEvent P Q a s) :
    Nonempty E.transition.trace.tubes.Index ∨ Nonempty E.discarded.Carrier :=
  E.transition.trace.nontrivial

theorem nonempty_cutCapTopology_of_metricCutCapEvent {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : MetricCutCapEvent P Q a s) :
    Nonempty (CutCapTopology P.Carrier Q.Carrier E.discarded.Carrier E.capped.Carrier) :=
  ⟨E.transition.trace⟩

theorem isEmpty_metricCutCapEvent_of_isEmpty_source {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (hP : IsEmpty P.Carrier) : IsEmpty (MetricCutCapEvent P Q a s) :=
  ⟨fun E => hP.false E.transition.source_nonempty.some⟩

private theorem isEmpty_cutCapTopology_pempty : IsEmpty (CutCapTopology PEmpty PEmpty PEmpty PEmpty) :=
  ⟨fun E => by
    rcases E.nontrivial with h | h
    · obtain ⟨a⟩ := h
      exact PEmpty.elim ((E.tubes.tube a) (sphereTwoPoint, ⟨0, by norm_num, by norm_num⟩))
    · exact PEmpty.elim h.some⟩

theorem nonempty_smoothCutCapTransition_of_metricCutCapEvent
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s) :
    Nonempty (SmoothCutCapTransition P Q E.discarded E.capped) :=
  ⟨E.transition⟩

theorem nonempty_incomingSlab_of_metricCutCapEvent {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : MetricCutCapEvent P Q a s) : Nonempty (P.IncomingSlab a s) :=
  ⟨E.incoming⟩

theorem nonempty_terminalLimitMetric_of_metricCutCapEvent {P Q : OrientedThreeStage.{u}}
    {a s : ℝ} (E : MetricCutCapEvent P Q a s) :
    Nonempty E.incoming.TerminalLimitMetric :=
  ⟨E.terminal⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end

end MetricCutCapEventWitnessesSource

section StaticCapCoordinatesSource


set_option autoImplicit false
noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.StaticCapWitness

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]
  {g : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}
  {neck : NormalizedNeck g δ k} {fixed : StaticCapScaffold} {D : ℝ} {m : ℕ} {ε : ℝ}

def HasRadialCoordinates (S : StaticCapWitness neck fixed D m ε) : Prop :=
  (∀ (x : ThreeSpace) (hx : x ∈ standardCapWindow D) (hc : x ∈ standardCapClosedCore),
    S.window ⟨x, hx⟩ = S.capChart ⟨x, hc⟩) ∧
  (∀ (x : neckRetainedCollar δ)
    (hx : (Geometry.Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace) ∈ standardCapWindow D),
    S.window ⟨(Geometry.Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace), hx⟩ = S.retained x)

theorem HasRadialCoordinates.reparametrizeCapOfLinearIsometry
    {S : StaticCapWitness neck fixed D m ε} (hS : S.HasRadialCoordinates)
    (A : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
    (a : Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
    (ha : ∀ y : Sphere 2, (a y : ThreeSpace) = A y) :
    (S.reparametrizeCapOfLinearIsometry A a ha).HasRadialCoordinates := by
  exact hS

end DifferentialGeometry.RicciFlow.Surgery.Topology.StaticCapWitness

end
end StaticCapCoordinatesSource

section StaticNeckChildCoreSource


noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace CutCapTopology

variable {M Q D N : Type*} [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace D]
  [TopologicalSpace N]

theorem isClopen_retainedCore (E : CutCapTopology M Q D N) : IsClopen E.retainedCore := by
  have hcont : Continuous
      (fun x : E.tubes.core => E.presentation (E.capping.coreInclusion x)) :=
    E.presentation.continuous.comp E.capping.coreInclusion.continuous
  have hset : E.retainedCore =
      (fun x : E.tubes.core => E.presentation (E.capping.coreInclusion x)) ⁻¹'
        Set.range (Sum.inl : Q → Q ⊕ D) := by
    ext x
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, hq.symm⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, hq.symm⟩
  rw [hset]
  exact isClopen_range_inl.preimage hcont

theorem connectedComponent_subset_compl_retainedCore (E : CutCapTopology M Q D N)
    (x : E.tubes.core) (hx : x ∉ E.retainedCore) :
    connectedComponent x ⊆ E.retainedCoreᶜ :=
  (isClopen_retainedCore E).compl.connectedComponent_subset hx

end CutCapTopology

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

theorem staticNeckChart_eq_neckChart (b : (H.event i).RetainedBoundaryIndex)
    (x : neckBuffer (G.static b).delta) :
    ((G.static b).neck.chart x).1 =
      ((G.neck b.1.1).chart ⟨(x.1.1, (if b.1.2 then (1 : ℝ) else -1) * (1 + x.1.2)),
        G.recenter_in_buffer b x⟩).1 :=
  congrArg Subtype.val (G.recenter_chart b x (G.recenter_in_buffer b x))

theorem staticNeck_delta_inv_le_delta_inv (b : (H.event i).RetainedBoundaryIndex) :
    ((G.static b).delta)⁻¹ ≤ (G.delta b.1.1)⁻¹ := by
  have hα : 0 < G.delta b.1.1 := G.delta_pos b.1.1
  have hc4 : (4 : ℝ) ≤ parameters.recenterConstant := parameters.recenterConstant_ge_four
  have hle : G.delta b.1.1 ≤ (G.static b).delta := by
    rw [G.recenter_delta b]
    nlinarith
  exact inv_anti₀ hα hle

theorem mem_removedBand_of_neckChart_abs_lt_one
    (α : (H.event i).transition.trace.tubes.Index) (z : neckBuffer (G.delta α))
    (hz : |z.1.2| < 1) :
    ((G.neck α).chart z).1 ∈ (H.event i).transition.trace.tubes.removedBand α := by
  obtain ⟨hz1, hz2⟩ := abs_lt.mp hz
  let w : TubeDomain := (z.1.1, ⟨z.1.2, ⟨by linarith, by linarith⟩⟩)
  have hw : (w.1, ↑w.2) ∈ neckBuffer (G.delta α) := G.tube_in_buffer α w
  have hwz : (⟨(w.1, ↑w.2), hw⟩ : neckBuffer (G.delta α)) = z :=
    Subtype.ext (Prod.ext rfl rfl)
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · linarith
  · linarith
  · rw [G.tube_eq α w hw, hwz]

theorem mem_core_of_neckChart_one_le_abs
    (α : (H.event i).transition.trace.tubes.Index) (z : neckBuffer (G.delta α))
    (hz : 1 ≤ |z.1.2|) :
    ((G.neck α).chart z).1 ∈ (H.event i).transition.trace.tubes.core := by
  rw [TubeSystem.core, mem_compl_iff, mem_iUnion]
  rintro ⟨β, hβ⟩
  rw [TubeSystem.removedBand, mem_image] at hβ
  obtain ⟨w, ⟨hw1, hw2⟩, hweq⟩ := hβ
  have hβeq : β = α := by
    by_contra hne
    have h1 : ((H.event i).transition.trace.tubes.tube β) w =
        ((G.neck β).chart ⟨(w.1, ↑w.2), G.tube_in_buffer β w⟩).1 :=
      G.tube_eq β w (G.tube_in_buffer β w)
    have h2 : (G.neck β).chart ⟨(w.1, ↑w.2), G.tube_in_buffer β w⟩ = (G.neck α).chart z :=
      Subtype.ext (h1.symm.trans hweq)
    have hmemα : (G.neck α).chart z ∈ Set.range (G.neck α).chart := Set.mem_range_self _
    exact Set.disjoint_left.mp (G.buffer_disjoint (Ne.symm hne)) hmemα
      ⟨⟨(w.1, ↑w.2), G.tube_in_buffer β w⟩, h2⟩
  subst β
  have h1 : ((H.event i).transition.trace.tubes.tube α) w =
      ((G.neck α).chart ⟨(w.1, ↑w.2), G.tube_in_buffer α w⟩).1 :=
    G.tube_eq α w (G.tube_in_buffer α w)
  have h2 : (G.neck α).chart ⟨(w.1, ↑w.2), G.tube_in_buffer α w⟩ = (G.neck α).chart z :=
    Subtype.ext (h1.symm.trans hweq)
  have h3 := (G.neck α).chart_smooth.isEmbedding.injective h2
  have h4 : (w.2 : ℝ) = z.1.2 := congrArg (fun t : neckBuffer (G.delta α) => t.1.2) h3
  rw [h4] at hw1 hw2
  have := abs_lt.mpr ⟨hw1, hw2⟩
  linarith [hz]

theorem staticNeckChart_notMem_retainedCore_of_coordinate_le_neg_two
    (b : (H.event i).RetainedBoundaryIndex)
    (hret : (H.event i).RetainedBoundary (b.1.1, b.1.2))
    (x : neckBuffer (G.static b).delta) (hx2 : x.1.2 ≤ -2)
    (q : (H.event i).transition.trace.tubes.core)
    (hq : (q : (H.stage i.castSucc).Carrier) = ((G.static b).neck.chart x).1) :
    q ∉ (H.event i).transition.trace.retainedCore := by
  classical
  set u : ℝ := x.1.2 with hu
  have hu2 : u ≤ -2 := hx2
  have hu_upper : u < ((G.static b).delta)⁻¹ + 1 := x.2.2
  have hu_lower : -(((G.static b).delta)⁻¹ + 1) < u := by linarith [x.2.1]
  set s₀ : ℝ := (if b.1.2 then (1 : ℝ) else -1) * (1 + u) with hs₀
  have hsign1 : |(if b.1.2 then (1 : ℝ) else -1)| = 1 := by cases b.1.2 <;> norm_num
  have hs₀_abs : 1 ≤ |s₀| := by
    rw [hs₀, abs_mul, hsign1, one_mul, abs_of_nonpos (by linarith : 1 + u ≤ 0)]
    linarith
  have hs₀pos_iff : (0 < s₀) ↔ b.1.2 = false := by
    rcases hb : b.1.2
    · rw [hs₀, hb]
      simp
      linarith
    · rw [hs₀, hb]
      simp
      linarith
  set c₀ : ℝ := if 0 < s₀ then 1 else -1 with hc₀
  have hc₀_abs : |c₀| = 1 := by rw [hc₀]; split <;> norm_num
  set side' : Bool := decide (0 < s₀) with hside'
  have hbL : ((TubeSystem.boundaryLevel side' : Icc (-2 : ℝ) 2) : ℝ) = c₀ := by
    rw [hc₀, hside']
    by_cases h : 0 < s₀ <;> simp [TubeSystem.boundaryLevel, h]
  have hnret : ¬ (H.event i).RetainedBoundary (b.1.1, side') := by
    have hone := G.one_retained_side b.1.1
    rcases hb : b.1.2
    · rw [hb] at hret
      have hs₀pos : 0 < s₀ := hs₀pos_iff.mpr hb
      have hside't : side' = true := by rw [hside', decide_eq_true hs₀pos]
      rw [hside't]
      intro h
      exact (hone.mp h) hret
    · rw [hb] at hret
      have hs₀neg : ¬ (0 < s₀) := fun h => by
        rw [hs₀pos_iff] at h
        simp [hb] at h
      have hside'f : side' = false := by rw [hside', decide_eq_false hs₀neg]
      rw [hside'f]
      exact hone.mp hret
  obtain ⟨y₀, hy₀⟩ := not_forall.mp hnret
  let J : Set ℝ := Icc (min s₀ c₀) (max s₀ c₀)
  have hs₀J : s₀ ∈ J := ⟨min_le_left _ _, le_max_left _ _⟩
  have hc₀J : c₀ ∈ J := ⟨min_le_right _ _, le_max_right _ _⟩
  have hJ : ∀ h ∈ J, 1 ≤ |h| := by
    intro h hh
    have hh' : h ∈ Icc (min s₀ c₀) (max s₀ c₀) := hh
    by_cases hpos : 0 < s₀
    · have hc₀one : c₀ = 1 := by rw [hc₀]; exact ite_eq_left hpos
      have hs₀one : 1 ≤ s₀ := by
        have := abs_of_pos hpos
        linarith [hs₀_abs, this]
      have hmin : min s₀ c₀ = 1 := by rw [hc₀one]; exact min_eq_right hs₀one
      rw [hmin] at hh'
      rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hh'.1)]
      exact hh'.1
    · have hc₀neg : c₀ = -1 := by rw [hc₀]; exact ite_eq_right hpos
      have hs₀neg : s₀ ≤ -1 := by
        have := abs_of_nonpos (le_of_not_gt hpos)
        linarith [hs₀_abs, this]
      have hmax : max s₀ c₀ = -1 := by rw [hc₀neg]; exact max_eq_right hs₀neg
      rw [hmax] at hh'
      rw [abs_of_nonpos (le_trans hh'.2 (by norm_num : (-1 : ℝ) ≤ 0))]
      simpa using neg_le_neg_iff.mpr hh'.2
  have hbuf : ∀ h ∈ J, (x.1.1, h) ∈ neckBuffer (G.delta b.1.1) := by
    intro h hh
    have hh' : h ∈ Icc (min s₀ c₀) (max s₀ c₀) := hh
    have h1 : |h| ≤ |s₀| := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hlow : -|s₀| ≤ min s₀ c₀ := by
          refine le_min (neg_abs_le s₀) ?_
          linarith [neg_abs_le c₀, hc₀_abs]
        linarith [hh'.1]
      · have hhigh : max s₀ c₀ ≤ |s₀| := by
          refine max_le (le_abs_self s₀) ?_
          linarith [le_abs_self c₀, hc₀_abs]
        linarith [hh'.2]
    have h2 : |s₀| = |1 + u| := by rw [hs₀, abs_mul, hsign1, one_mul]
    have h5 : ((G.static b).delta)⁻¹ ≤ ((G.delta b.1.1))⁻¹ := G.staticNeck_delta_inv_le_delta_inv b
    have h3 : |1 + u| < ((G.delta b.1.1))⁻¹ + 1 := by
      rw [abs_of_neg (by linarith : 1 + u < 0)]
      linarith
    have h6 := abs_lt.mp (lt_of_le_of_lt (le_trans h1 (le_of_eq h2)) h3)
    exact ⟨by linarith [h6.1], h6.2⟩
  let φ : ↑J × Sphere 2 → (H.event i).transition.trace.tubes.core :=
    fun w => ⟨((G.neck b.1.1).chart ⟨(w.2, w.1.1), hbuf w.1.1 w.1.2⟩).1,
      G.mem_core_of_neckChart_one_le_abs b.1.1 _ (hJ w.1.1 w.1.2)⟩
  have hmemc : Continuous (fun w : ↑J × Sphere 2 =>
      (⟨(w.2, w.1.1), hbuf w.1.1 w.1.2⟩ : neckBuffer (G.delta b.1.1))) := by
    apply Continuous.subtype_mk
    exact continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)
  have hφ : Continuous φ :=
    Continuous.subtype_mk (continuous_subtype_val.comp
      ((G.neck b.1.1).chart.continuous.comp hmemc))
      (fun w => G.mem_core_of_neckChart_one_le_abs b.1.1 _ (hJ w.1.1 w.1.2))
  have hJpre : PreconnectedSpace ↑J :=
    isPreconnected_iff_preconnectedSpace.mp
      (isPreconnected_Icc (a := min s₀ c₀) (b := max s₀ c₀))
  have hSpre : PreconnectedSpace (Sphere 2) :=
    isPreconnected_iff_preconnectedSpace.mp
      ((isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
        (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one).isPreconnected)
  have hdom : IsPreconnected (Set.univ : Set (↑J × Sphere 2)) := by
    have h3 : IsPreconnected ((Set.univ : Set ↑J) ×ˢ (Set.univ : Set (Sphere 2))) :=
      hJpre.isPreconnected_univ.prod hSpre.isPreconnected_univ
    simpa using h3
  have hpre : IsPreconnected (Set.range φ) := by
    have h4 : IsPreconnected (φ '' (Set.univ : Set (↑J × Sphere 2))) :=
      IsPreconnected.image (f := φ) hdom hφ.continuousOn
    simpa using h4
  have hq'mem : (φ ⟨⟨c₀, hc₀J⟩, y₀⟩) ∈ Set.range φ := Set.mem_range_self _
  have hp'mem : (φ ⟨⟨s₀, hs₀J⟩, x.1.1⟩) ∈ Set.range φ := Set.mem_range_self _
  have hq'not : (φ ⟨⟨c₀, hc₀J⟩, y₀⟩) ∉ (H.event i).transition.trace.retainedCore := by
    have hEq : (φ ⟨⟨c₀, hc₀J⟩, y₀⟩) =
        (H.event i).transition.trace.tubes.coreBoundarySphere (b.1.1, side') y₀ := by
      apply Subtype.ext
      have hstep : ((H.event i).transition.trace.tubes.coreBoundarySphere
          (b.1.1, side') y₀ : (H.stage i.castSucc).Carrier) =
          ((G.neck b.1.1).chart ⟨(y₀, c₀), hbuf c₀ hc₀J⟩).1 := by
        have h1 : (((H.event i).transition.trace.tubes.coreBoundarySphere
            (b.1.1, side') y₀ : (H.event i).transition.trace.tubes.core) :
              (H.stage i.castSucc).Carrier) =
            (((H.event i).transition.trace.tubes.tube b.1.1)
              (y₀, TubeSystem.boundaryLevel side') : (H.stage i.castSucc).Carrier) := rfl
        have h2 := G.tube_eq b.1.1 (y₀, TubeSystem.boundaryLevel side')
          (G.tube_in_buffer b.1.1 (y₀, TubeSystem.boundaryLevel side'))
        have h3 : (⟨(y₀, (TubeSystem.boundaryLevel side' : ℝ)),
              G.tube_in_buffer b.1.1 (y₀, TubeSystem.boundaryLevel side')⟩ :
                neckBuffer (G.delta b.1.1)) = ⟨(y₀, c₀), hbuf c₀ hc₀J⟩ :=
          Subtype.ext (Prod.ext rfl hbL)
        rw [h1, h2, h3]
      exact hstep.symm
    rw [hEq]
    exact hy₀
  have hp'not : (φ ⟨⟨s₀, hs₀J⟩, x.1.1⟩) ∉ (H.event i).transition.trace.retainedCore :=
    (CutCapTopology.connectedComponent_subset_compl_retainedCore _ _ hq'not)
      (hpre.subset_connectedComponent hq'mem hp'mem)
  have hqeq : q = φ ⟨⟨s₀, hs₀J⟩, x.1.1⟩ := by
    apply Subtype.ext
    rw [hq, G.staticNeckChart_eq_neckChart b x]
  rw [hqeq]
  exact hp'not

theorem staticNeckChart_notMem_retainedCore_of_coordinate_negative
    (b : (H.event i).RetainedBoundaryIndex)
    (hret : (H.event i).RetainedBoundary (b.1.1, b.1.2))
    (x : neckBuffer (G.static b).delta) (hx : x.1.2 < 0)
    (q : (H.event i).transition.trace.tubes.core)
    (hq : (q : (H.stage i.castSucc).Carrier) = ((G.static b).neck.chart x).1) :
    q ∉ (H.event i).transition.trace.retainedCore := by
  by_cases h2 : x.1.2 ≤ -2
  · exact G.staticNeckChart_notMem_retainedCore_of_coordinate_le_neg_two b hret x h2 q hq
  · exfalso
    have h1 : |(if b.1.2 then (1 : ℝ) else -1)| = 1 := by cases b.1.2 <;> norm_num
    have hband : |(if b.1.2 then (1 : ℝ) else -1) * (1 + x.1.2)| < 1 := by
      rw [abs_mul, h1, one_mul, abs_lt]
      exact ⟨by linarith [not_le.mp h2], by linarith⟩
    have hmem : ((G.static b).neck.chart x).1 ∈
        (H.event i).transition.trace.tubes.removedBand b.1.1 := by
      rw [G.staticNeckChart_eq_neckChart b x]
      exact G.mem_removedBand_of_neckChart_abs_lt_one b.1.1
        ⟨(x.1.1, (if b.1.2 then (1 : ℝ) else -1) * (1 + x.1.2)),
          G.recenter_in_buffer b x⟩ hband
    have hcore : ((G.static b).neck.chart x).1 ∈
        (H.event i).transition.trace.tubes.core := by
      rw [← hq]
      exact q.2
    rw [TubeSystem.core, mem_compl_iff, mem_iUnion] at hcore
    exact hcore ⟨b.1.1, hmem⟩

theorem staticNeckChart_ne_childCore_of_coordinate_negative
    (b : (H.event i).RetainedBoundaryIndex)
    (c : ConnectedComponents (H.stage i.succ).Carrier)
    (hc : ∀ y : Sphere 2, ConnectedComponents.mk
      ((H.event i).transition.trace.tubes.coreBoundarySphere b y) =
      (H.event i).transition.childCoreComponent c)
    (x : neckBuffer (G.static b).delta) (hx : x.1.2 < 0) :
    ∀ z : (H.event i).transition.ChildCore c,
      ((G.static b).neck.chart x).1 ≠ (z.1.1 : (H.stage i.castSucc).Carrier) := by
  intro z hz
  have hcoreCompact : CompactSpace (H.event i).transition.trace.tubes.core :=
    (H.event i).transition.core_compact
  have hcoreConnected : LocallyConnectedSpace (H.event i).transition.trace.tubes.core :=
    (H.event i).transition.core_locallyConnected
  have hmem : z.1 ∈ (H.event i).transition.trace.retainedCore :=
    CutCapTopology.childCore_subset_retainedCore (E := (H.event i).transition.trace) c z.2
  have hret : (H.event i).RetainedBoundary (b.1.1, b.1.2) := fun y =>
    CutCapTopology.childCore_subset_retainedCore (E := (H.event i).transition.trace) c (hc y)
  exact G.staticNeckChart_notMem_retainedCore_of_coordinate_negative b hret x hx z.1 hz.symm hmem

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end StaticNeckChildCoreSource
