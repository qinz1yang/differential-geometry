module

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
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapChildGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SupportRegion
public import DifferentialGeometry.Topology.Manifold.ChartPartialDiffeomorph
public import DifferentialGeometry.Topology.Manifold.ConnectedInterior
public import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype
public import DifferentialGeometry.Topology.Manifold.FiniteCollarBoundaryAtlas
public import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingComposition
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.PUnit
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Algebra.Ring.PUnit
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Finite.Prod
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Abs
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Connected.LocallyConnected
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.IntermediateValue
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

section SupportRegionNeckMerge

attribute [local instance]
  DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.coreCharts
  DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.coreSmooth

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)
  (c : ConnectedComponents (H.stage i.succ).Carrier)

theorem neckBuffer_preconnectedSpace (b : G.ChildBoundary c) :
    PreconnectedSpace (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) := by
  have hsphere : PreconnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :=
    isPreconnected_iff_preconnectedSpace.mp
      ((isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
        (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one).isPreconnected)
  have hInt : PreconnectedSpace (Ioo (-((G.static b.1).delta)⁻¹ - 1)
      (((G.static b.1).delta)⁻¹ + 1)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hset : (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta : Set (DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder)) =
      Set.univ ×ˢ Ioo (-((G.static b.1).delta)⁻¹ - 1) (((G.static b.1).delta)⁻¹ + 1) := by
    ext x
    exact ⟨fun h => ⟨trivial, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
  have hpre : IsPreconnected (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta : Set (DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder)) := by
    rw [hset]
    exact hsphere.isPreconnected_univ.prod isPreconnected_Ioo
  exact isPreconnected_iff_preconnectedSpace.mp hpre

theorem staticNeckChart_mem_parent (b : G.ChildBoundary c)
    (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) :
    ConnectedComponents.mk (((G.static b.1).neck.chart z).1 :
      (H.stage i.castSucc).Carrier) = G.transition.childParent c := by
  let : PreconnectedSpace (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) :=
    G.neckBuffer_preconnectedSpace c b
  have hpre : IsPreconnected (Set.range fun w : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta =>
      (((G.static b.1).neck.chart w).1 : (H.stage i.castSucc).Carrier)) :=
    isPreconnected_range (continuous_subtype_val.comp (G.static b.1).neck.chart.continuous)
  let y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 := DifferentialGeometry.Topology.sphereTwoNorth
  set z0 : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta :=
    (G.collarParameter c b (y, ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩)).1 with hz0
  have hpar : ConnectedComponents.mk (((G.static b.1).neck.chart z0).1 :
      (H.stage i.castSucc).Carrier) = G.transition.childParent c := by
    have hchart0 : (((G.static b.1).neck.chart z0).1 : (H.stage i.castSucc).Carrier) =
        G.collarChartFun c b (y, ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩) := by
      rw [hz0]
      rfl
    rw [hchart0]
    exact G.collarChartFun_mem_parent c b _
  have hmem := hpre.subset_connectedComponent (Set.mem_range_self z0) (Set.mem_range_self z)
  exact (ConnectedComponents.coe_eq_coe'.mpr hmem).trans hpar

noncomputable def staticNeckPoint (b : G.ChildBoundary c)
    (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) : (G.Parent c).Carrier :=
  ⟨((G.static b.1).neck.chart z).1, G.staticNeckChart_mem_parent c b z⟩

@[simp]
theorem staticNeckPoint_apply (b : G.ChildBoundary c) (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) :
    (G.staticNeckPoint c b z).1 = ((G.static b.1).neck.chart z).1 := rfl

theorem staticNeckPoint_mem_core (b : G.ChildBoundary c)
    (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) (hz : 0 ≤ z.1.2) :
    ((G.static b.1).neck.chart z).1 ∈ G.transition.trace.tubes.core := by
  rw [G.staticNeckChart_eq_neckChart b.1 z]
  refine G.mem_core_of_neckChart_one_le_abs b.1.1.1 _ ?_
  have hsign : |(if b.1.1.2 then (1 : ℝ) else -1)| = 1 := by cases b.1.1.2 <;> norm_num
  rw [abs_mul, hsign, one_mul, abs_of_nonneg (by linarith)]
  linarith

theorem staticNeckPoint_mem_childCore_range (b : G.ChildBoundary c)
    (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) (hz : 0 ≤ z.1.2) :
    G.staticNeckPoint c b z ∈ Set.range (G.transition.childCoreIntoParent c) := by
  have hδpos : 0 < ((G.static b.1).delta)⁻¹ := inv_pos.mpr (G.static b.1).neck.delta_pos
  have hbuf : ∀ τ ∈ Icc (0 : ℝ) z.1.2, (z.1.1, τ) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta := by
    intro τ hτ
    exact ⟨by linarith [z.2.1, hτ.1, hδpos], by linarith [hτ.2, z.2.2]⟩
  let : PreconnectedSpace ↑(Icc (0 : ℝ) z.1.2) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let ray : ↑(Icc (0 : ℝ) z.1.2) → G.transition.trace.tubes.core := fun τ =>
    ⟨((G.static b.1).neck.chart ⟨(z.1.1, τ.1), hbuf τ.1 τ.2⟩).1,
      G.staticNeckPoint_mem_core c b ⟨(z.1.1, τ.1), hbuf τ.1 τ.2⟩ τ.2.1⟩
  have hdom : Continuous (fun τ : ↑(Icc (0 : ℝ) z.1.2) =>
      (⟨(z.1.1, τ.1), hbuf τ.1 τ.2⟩ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta)) := by
    apply Continuous.subtype_mk
    exact continuous_const.prodMk continuous_subtype_val
  have hchartcont : Continuous (fun τ : ↑(Icc (0 : ℝ) z.1.2) =>
      ((G.static b.1).neck.chart ⟨(z.1.1, τ.1), hbuf τ.1 τ.2⟩).1) :=
    continuous_subtype_val.comp ((G.static b.1).neck.chart.continuous.comp hdom)
  have hcont : Continuous ray := by
    apply Continuous.subtype_mk
    exact hchartcont
  have hrange : IsPreconnected (Set.range ray) := isPreconnected_range hcont
  have h0mem : ray ⟨0, ⟨le_rfl, hz⟩⟩ =
      G.transition.trace.tubes.coreBoundarySphere b.1.1 z.1.1 := by
    apply Subtype.ext
    change ((G.static b.1).neck.chart ⟨(z.1.1, (0 : ℝ)), hbuf 0 ⟨le_rfl, hz⟩⟩).1 =
      G.transition.trace.tubes.boundarySphere b.1.1 z.1.1
    have harg : (G.collarParameter c b
          (z.1.1, ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩)).1 =
        (⟨(z.1.1, (0 : ℝ)), hbuf 0 ⟨le_rfl, hz⟩⟩ :
          DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) := by
      apply Subtype.ext
      rw [G.collarParameter_apply c b]
    rw [show ((G.static b.1).neck.chart
          ⟨(z.1.1, (0 : ℝ)), hbuf 0 ⟨le_rfl, hz⟩⟩).1 =
        G.collarChartFun c b
          (z.1.1, ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩) from
      congrArg (fun w : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta =>
        ((G.static b.1).neck.chart w).1) harg.symm]
    exact G.collarChartFun_zero_eq_boundarySphere c b z.1.1
  have hpoint : ray ⟨z.1.2, ⟨hz, le_rfl⟩⟩ = ⟨((G.static b.1).neck.chart z).1,
      G.staticNeckPoint_mem_core c b z hz⟩ := by
    apply Subtype.ext
    change ((G.static b.1).neck.chart ⟨(z.1.1, z.1.2), _⟩).1 =
      ((G.static b.1).neck.chart z).1
    congr 2
  have hsame : ConnectedComponents.mk ⟨((G.static b.1).neck.chart z).1,
      G.staticNeckPoint_mem_core c b z hz⟩ = G.transition.childCoreComponent c := by
    have h1 : ConnectedComponents.mk (ray ⟨z.1.2, ⟨hz, le_rfl⟩⟩) =
        ConnectedComponents.mk ⟨((G.static b.1).neck.chart z).1,
          G.staticNeckPoint_mem_core c b z hz⟩ := congrArg ConnectedComponents.mk hpoint
    have h2 : ConnectedComponents.mk (ray ⟨z.1.2, ⟨hz, le_rfl⟩⟩) =
        ConnectedComponents.mk (ray ⟨0, ⟨le_rfl, hz⟩⟩) :=
      ConnectedComponents.coe_eq_coe'.mpr
        ((hrange.subset_connectedComponent (Set.mem_range_self _)) (Set.mem_range_self _))
    rw [← h1, h2, h0mem]
    exact b.2 z.1.1
  exact ⟨⟨_, hsame⟩, rfl⟩

theorem staticNeckPoint_mem_collarMap_range (b : G.ChildBoundary c)
    (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) (hlev : G.comparisonLevel c b ≤ z.1.2)
    (h0 : z.1.2 ≤ 0) :
    G.staticNeckPoint c b z ∈ Set.range (G.collarMap c b) := by
  let τ : ↑(Icc (G.comparisonLevel c b) 0) := ⟨z.1.2, hlev, h0⟩
  have harg : (G.collarParameter c b (z.1.1, τ)).1 = z := by
    apply Subtype.ext
    rw [G.collarParameter_apply c b]
  refine ⟨(z.1.1, τ), ?_⟩
  apply Subtype.ext
  rw [G.collarMap_apply]
  exact congrArg (fun w : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta =>
    ((G.static b.1).neck.chart w).1) harg

theorem staticNeckPoint_notMem_supportRegion (b : G.ChildBoundary c)
    (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) (hlt : z.1.2 < G.comparisonLevel c b) :
    G.staticNeckPoint c b z ∉ supportRegion G c := by
  intro hmem
  rw [supportRegion, mem_union, mem_iUnion] at hmem
  have hbret : (H.event i).RetainedBoundary b.1.1 :=
    G.transition.retainedBoundary_of_mem_childCapBoundary c ⟨b.1.1, b.2⟩
  rcases hmem with hcore | ⟨d, hd⟩
  · obtain ⟨x, hx⟩ := hcore
    have hxval : ((G.static b.1).neck.chart z).1 =
        (x.1.1 : (H.stage i.castSucc).Carrier) := congrArg Subtype.val hx.symm
    exact (G.staticNeckChart_ne_childCore_of_coordinate_negative b.1 c b.2 z
      (lt_of_lt_of_le hlt (G.comparisonLevel_negative c b).le) x) hxval
  · obtain ⟨w, hw⟩ := hd
    have hdret : (H.event i).RetainedBoundary d.1.1 :=
      G.transition.retainedBoundary_of_mem_childCapBoundary c ⟨d.1.1, d.2⟩
    have harg_eq : ((G.static b.1).neck.chart z).1 =
        ((G.static d.1).neck.chart (G.collarParameter c d w).1).1 := by
      calc ((G.static b.1).neck.chart z).1 = (G.staticNeckPoint c b z).1 := rfl
        _ = (G.collarMap c d w).1 := congrArg Subtype.val hw.symm
        _ = ((G.static d.1).neck.chart (G.collarParameter c d w).1).1 :=
            G.collarMap_apply c d w
    by_cases hidx : b.1.1.1 = d.1.1.1
    · have hside : b.1.1.2 = d.1.1.2 :=
        G.retainedBoundary_side_eq (α := d.1.1.1) (hidx ▸ hbret) hdret
      have hbd : b = d := Subtype.ext (Subtype.ext (Prod.ext hidx hside))
      subst hbd
      have h2 : (G.collarParameter c b w).1 = z :=
        (G.static b.1).neck.chart_smooth.isEmbedding.injective (Subtype.ext harg_eq.symm)
      have hw2 : (w.2 : ℝ) = z.1.2 := by
        have hval := congrArg (fun u : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta => u.1.2) h2
        rw [G.collarParameter_apply c b w] at hval
        exact hval
      exact absurd (hw2 ▸ w.2.2.1) (not_le.mpr hlt)
    · have htube : ((G.neck b.1.1.1).chart
          ⟨(z.1.1, (if b.1.1.2 then (1 : ℝ) else -1) * (1 + z.1.2)),
            G.recenter_in_buffer b.1 z⟩).1 =
          ((G.neck d.1.1.1).chart
          ⟨((G.collarParameter c d w).1.1.1,
            (if d.1.1.2 then (1 : ℝ) else -1) * (1 + (G.collarParameter c d w).1.1.2)),
            G.recenter_in_buffer d.1 (G.collarParameter c d w).1⟩).1 := by
        calc ((G.neck b.1.1.1).chart
              ⟨(z.1.1, (if b.1.1.2 then (1 : ℝ) else -1) * (1 + z.1.2)),
                G.recenter_in_buffer b.1 z⟩).1
            = ((G.static b.1).neck.chart z).1 :=
              (G.staticNeckChart_eq_neckChart b.1 z).symm
          _ = ((G.static d.1).neck.chart (G.collarParameter c d w).1).1 := harg_eq
          _ = ((G.neck d.1.1.1).chart
              ⟨((G.collarParameter c d w).1.1.1,
                (if d.1.1.2 then (1 : ℝ) else -1) *
                  (1 + (G.collarParameter c d w).1.1.2)),
                G.recenter_in_buffer d.1 (G.collarParameter c d w).1⟩).1 :=
              G.staticNeckChart_eq_neckChart d.1 (G.collarParameter c d w).1
      exact Set.disjoint_left.mp (G.buffer_disjoint hidx)
        (Set.mem_range_self _) ⟨_, Subtype.ext htube.symm⟩

theorem staticNeckPoint_mem_supportRegion_iff (b : G.ChildBoundary c)
    (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) :
    G.staticNeckPoint c b z ∈ supportRegion G c ↔ G.comparisonLevel c b ≤ z.1.2 := by
  constructor
  · intro hmem
    by_contra hlt
    exact G.staticNeckPoint_notMem_supportRegion c b z (not_le.mp hlt) hmem
  · intro hlev
    rcases le_or_gt z.1.2 (0 : ℝ) with h0 | h0
    · exact Or.inr (Set.mem_iUnion.mpr
        ⟨b, G.staticNeckPoint_mem_collarMap_range c b z hlev h0⟩)
    · exact Or.inl (G.staticNeckPoint_mem_childCore_range c b z h0.le)

theorem staticNeckPoint_isSmoothEmbedding (b : G.ChildBoundary c) :
    IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (G.staticNeckPoint c b) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hF : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun z : ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) =>
        ((G.static b.1).neck.chart z).1) :=
    IsSmoothEmbedding.comp
      (g := (Subtype.val : ↥((H.event i).incoming.terminalRegularOpen) →
        (H.stage i.castSucc).Carrier))
      (f := (G.static b.1).neck.chart)
      (IsSmoothEmbedding.of_opens ((H.event i).incoming.terminalRegularOpen))
      (G.static b.1).neck.chart_smooth hn
  have hg : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      ((Subtype.val : (G.Parent c).Carrier → (H.stage i.castSucc).Carrier) ∘
        G.staticNeckPoint c b) := by
    have hEq : ((Subtype.val : (G.Parent c).Carrier → (H.stage i.castSucc).Carrier) ∘
        G.staticNeckPoint c b) =
        (fun z : ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) =>
          ((G.static b.1).neck.chart z).1) := rfl
    rw [hEq]
    exact hF
  exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
    (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (M := ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta))
    (N := (H.stage i.castSucc).Carrier)
    ((H.stage i.castSucc).componentOpen (G.transition.childParent c))
    (G.staticNeckPoint c b) hg

theorem exists_diffeomorph_range_staticNeck (b : G.ChildBoundary c) :
    ∃ (V : TopologicalSpace.Opens (G.Parent c).Carrier)
      (Φ : ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) ≃ₘ⟮DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ V),
      (V : Set (G.Parent c).Carrier) = Set.range (G.staticNeckPoint c b) ∧
      (∀ z, (Φ z : (G.Parent c).Carrier) = G.staticNeckPoint c b z) ∧
      ∀ y : V, G.staticNeckPoint c b (Φ.symm y) = (y : (G.Parent c).Carrier) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
      Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := by
    simp [Module.finrank_prod, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  obtain ⟨V, Φ, hV, hval, hsymm⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_onto_range_of_injective_immersion
      (G.staticNeckPoint c b) (G.staticNeckPoint_isSmoothEmbedding c b).contMDiff
      (G.staticNeckPoint_isSmoothEmbedding c b).isEmbedding.injective
      (fun z => DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
        DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (G.staticNeckPoint c b) z
        ((G.staticNeckPoint_isSmoothEmbedding c b).isImmersion.isImmersionAt z))
      hdim
  exact ⟨V, Φ, hV, hval, hsymm⟩

theorem extChartAt_neckBuffer_snd_apply
    (b : G.ChildBoundary c) (z₀ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) :
    (extChartAt DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel z₀ z).2 = z.1.2 := by
  rw [extChartAt, OpenPartialHomeomorph.extend_coe]
  rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
  simp only [Set.domRestrict_apply, Function.comp_apply]
  rw [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_apply, chartAt_self_eq]
  rfl

theorem exists_staticNeck_inverse (b : G.ChildBoundary c) :
    ∃ σ : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (G.Parent c).Carrier
        ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) ∞,
      σ.source = Set.range (G.staticNeckPoint c b) ∧
      (∀ y, y ∈ Set.range (G.staticNeckPoint c b) → G.staticNeckPoint c b (σ y) = y) ∧
      (∀ z, σ (G.staticNeckPoint c b z) = z) := by
  obtain ⟨V, Φ, hV, hval, hsymm⟩ := G.exists_diffeomorph_range_staticNeck c b
  let y₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 := DifferentialGeometry.Topology.sphereTwoNorth
  have hδpos : 0 < ((G.static b.1).delta)⁻¹ := inv_pos.mpr (G.static b.1).neck.delta_pos
  have hz₀ : (y₀, (0 : ℝ)) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta := ⟨by linarith, by linarith⟩
  have hVne : Nonempty V :=
    ⟨⟨G.staticNeckPoint c b ⟨(y₀, 0), hz₀⟩, by
      change G.staticNeckPoint c b ⟨(y₀, 0), hz₀⟩ ∈ (V : Set (G.Parent c).Carrier)
      rw [hV]
      exact Set.mem_range_self _⟩⟩
  let σ : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (G.Parent c).Carrier
      ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) ∞ :=
    (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel V hVne).symm.trans
      Φ.symm.toPartialDiffeomorph
  have hσapply : ∀ (y : (G.Parent c).Carrier) (hy : y ∈ V),
      σ y = Φ.symm (⟨y, hy⟩ : V) := by
    intro y hy
    rw [show σ y = (Φ.symm.toPartialEquiv)
        ((DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel V
          hVne).symm.toPartialEquiv y) from rfl]
    rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply DifferentialGeometry.Topology.Manifold.Background.ThreeModel V hVne hy]
    rfl
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [show σ.source = ((DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel V
        hVne).symm.toPartialEquiv.trans Φ.symm.toPartialEquiv).source from rfl]
    rw [PartialEquiv.trans_source]
    rw [PartialDiffeomorph.symm_source]
    rw [show (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel V
        hVne).target = (V : Set (G.Parent c).Carrier) from
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target DifferentialGeometry.Topology.Manifold.Background.ThreeModel V hVne]
    rw [show Φ.symm.toPartialEquiv.source = Set.univ from rfl]
    simp only [Set.preimage_univ, Set.inter_univ]
    exact hV
  · intro y hy
    have hyV : y ∈ V := by
      change y ∈ (V : Set (G.Parent c).Carrier)
      rw [hV]
      exact hy
    rw [hσapply y hyV]
    exact hsymm ⟨y, hyV⟩
  · intro z
    have hzV : G.staticNeckPoint c b z ∈ V := by
      change G.staticNeckPoint c b z ∈ (V : Set (G.Parent c).Carrier)
      rw [hV]
      exact Set.mem_range_self z
    rw [hσapply _ hzV]
    have hz : (⟨G.staticNeckPoint c b z, hzV⟩ : V) = Φ z := Subtype.ext (hval z).symm
    rw [hz, Diffeomorph.symm_apply_apply]

theorem exists_ambientChart_staticNeckImage (b : G.ChildBoundary c)
    (z₀ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) :
    ∃ φ : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (G.Parent c).Carrier
        (EuclideanSpace ℝ (Fin 3)) ∞,
      G.staticNeckPoint c b z₀ ∈ φ.source ∧
      φ (G.staticNeckPoint c b z₀) 0 = z₀.1.2 - G.comparisonLevel c b ∧
      ∀ y ∈ φ.source, (y ∈ supportRegion G c ↔ 0 ≤ φ y 0) := by
  obtain ⟨σ, hσsource, hσinv, hσleft⟩ := G.exists_staticNeck_inverse c b
  let χ := extChartAtPartialDiffeomorph (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) ∞ z₀
  let ψ : PartialDiffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 2) × ℝ) (EuclideanSpace ℝ (Fin 3)) ∞ :=
    ((DifferentialGeometry.Topology.translateDiffeomorph
        ((0 : EuclideanSpace ℝ (Fin 2)), -(G.comparisonLevel c b))).trans
      (DifferentialGeometry.Topology.normalFirstEquiv 2).toDiffeomorph).toPartialDiffeomorph
  let φ := (σ.trans χ).trans ψ
  have hφsource : φ.source = σ.source ∩ σ ⁻¹' (extChartAt DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel z₀).source := by
    rw [show φ.source = (σ.trans χ).source ∩ (σ.trans χ) ⁻¹' ψ.source from
      PartialDiffeomorph.trans_source _ _]
    rw [show (σ.trans χ).source = σ.source ∩ σ ⁻¹' χ.source from
      PartialDiffeomorph.trans_source _ _]
    rw [show ψ.source = Set.univ from rfl, Set.preimage_univ, Set.inter_univ]
    rfl
  have hbase : G.staticNeckPoint c b z₀ ∈ φ.source := by
    rw [hφsource]
    exact ⟨by rw [hσsource]; exact Set.mem_range_self z₀,
      by rw [Set.mem_preimage, hσleft z₀]; exact mem_extChartAt_source z₀⟩
  have hcoord : ∀ y ∈ φ.source, φ y 0 = (σ y).1.2 - G.comparisonLevel c b := by
    intro y hy
    rw [hφsource] at hy
    rw [PartialDiffeomorph.trans_apply, PartialDiffeomorph.trans_apply]
    change (DifferentialGeometry.Topology.normalFirstEquiv 2
      ((extChartAt DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel z₀) (σ y) +
        ((0 : EuclideanSpace ℝ (Fin 2)), -(G.comparisonLevel c b)))) 0 =
      (σ y).1.2 - G.comparisonLevel c b
    rw [DifferentialGeometry.Topology.normalFirstEquiv_zero, Prod.snd_add,
      extChartAt_neckBuffer_snd_apply]
    simp [sub_eq_add_neg]
  refine ⟨φ, hbase, ?_, ?_⟩
  · rw [hcoord (G.staticNeckPoint c b z₀) hbase, hσleft z₀]
  · intro y hy
    have hyφ := hy
    rw [hφsource] at hy
    have hyσ := hy.1
    have hyrange : y ∈ Set.range (G.staticNeckPoint c b) := by
      rw [← hσsource]; exact hyσ
    have hσy : G.staticNeckPoint c b (σ y) = y := hσinv y hyrange
    rw [hcoord y hyφ]
    constructor
    · intro hyK
      have hlev : G.comparisonLevel c b ≤ (σ y).1.2 :=
        (G.staticNeckPoint_mem_supportRegion_iff c b (σ y)).mp (by rwa [hσy])
      linarith
    · intro h0
      rw [← hσy]
      exact (G.staticNeckPoint_mem_supportRegion_iff c b (σ y)).mpr (by linarith)

theorem collarMap_mem_range_staticNeckPoint (b : G.ChildBoundary c)
    (w : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ↑(Icc (G.comparisonLevel c b) 0)) :
    G.collarMap c b w ∈ Set.range (G.staticNeckPoint c b) := by
  refine ⟨(G.collarParameter c b w).1, ?_⟩
  apply Subtype.ext
  rw [G.staticNeckPoint_apply, G.collarMap_apply]

theorem mem_childCore_range_of_notMem_staticNeckImage (y : (G.Parent c).Carrier)
    (hy : y ∈ supportRegion G c)
    (hnot : ∀ b : G.ChildBoundary c, y ∉ Set.range (G.staticNeckPoint c b)) :
    y ∈ Set.range (G.transition.childCoreIntoParent c) := by
  rw [supportRegion, mem_union, mem_iUnion] at hy
  rcases hy with h | ⟨b, hb⟩
  · exact h
  · obtain ⟨w, hw⟩ := hb
    exact absurd (hw ▸ G.collarMap_mem_range_staticNeckPoint c b w) (hnot b)

theorem exists_childCore_boundary_sphere_of_not_interior (x : G.transition.ChildCore c)
    (hx : ¬ (𝓡∂ 3).IsInteriorPoint x.1) :
    ∃ b : G.ChildBoundary c, ∃ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
      G.transition.trace.tubes.coreBoundarySphere b.1.1 y = x.1 := by
  let : CompactSpace G.transition.trace.tubes.core := G.transition.core_compact
  let : LocallyConnectedSpace G.transition.trace.tubes.core := G.transition.core_locallyConnected
  have hbd : x.1 ∈ (𝓡∂ 3).boundary G.transition.trace.tubes.core := by
    by_contra h
    exact hx ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 3) x.1).mpr h)
  rw [G.transition.core_boundary] at hbd
  obtain ⟨b', hb'⟩ := Set.mem_iUnion.mp hbd
  obtain ⟨y, hy⟩ := hb'
  have hcomp : ConnectedComponents.mk (G.transition.trace.tubes.coreBoundarySphere b' y) =
      G.transition.childCoreComponent c := hy ▸ x.2
  have hall : ∀ y' : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
      ConnectedComponents.mk (G.transition.trace.tubes.coreBoundarySphere b' y') =
        G.transition.childCoreComponent c := by
    intro y'
    let : ConnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :=
      Subtype.connectedSpace (isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
        (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one)
    have hpre : IsPreconnected
        (Set.range (G.transition.trace.tubes.coreBoundarySphere b')) :=
      isPreconnected_range (G.transition.trace.tubes.coreBoundarySphere b').continuous
    exact (ConnectedComponents.coe_eq_coe'.mpr
      ((hpre.subset_connectedComponent (Set.mem_range_self y))
        (Set.mem_range_self y'))).trans hcomp
  exact ⟨⟨⟨b', fun y' => DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.childCore_subset_retainedCore _ c (hall y')⟩, hall⟩,
    y, hy⟩

theorem childCore_boundary_mem_range_staticNeckPoint (x : G.transition.ChildCore c)
    (hx : ¬ (𝓡∂ 3).IsInteriorPoint x.1) :
    ∃ b : G.ChildBoundary c,
      G.transition.childCoreIntoParent c x ∈ Set.range (G.staticNeckPoint c b) := by
  obtain ⟨b, y, hy⟩ := G.exists_childCore_boundary_sphere_of_not_interior c x hx
  have hδpos : 0 < ((G.static b.1).delta)⁻¹ := inv_pos.mpr (G.static b.1).neck.delta_pos
  have hz : (y, (0 : ℝ)) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta := ⟨by linarith, by linarith⟩
  refine ⟨b, ⟨⟨(y, 0), hz⟩, ?_⟩⟩
  have hxval : (x.1.1 : (H.stage i.castSucc).Carrier) =
      (G.transition.trace.tubes.boundarySphere b.1.1 y : (H.stage i.castSucc).Carrier) :=
    (congrArg (fun z : G.transition.trace.tubes.core =>
      (z.1 : (H.stage i.castSucc).Carrier)) hy).symm
  apply Subtype.ext
  change ((G.static b.1).neck.chart ⟨(y, (0 : ℝ)), hz⟩).1 =
    (x.1.1 : (H.stage i.castSucc).Carrier)
  rw [hxval]
  change ((G.static b.1).neck.chart ⟨(y, (0 : ℝ)), hz⟩).1 =
    (G.transition.trace.tubes.tube b.1.1.1
      (y, DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel b.1.1.2) : (H.stage i.castSucc).Carrier)
  rw [G.tube_eq b.1.1.1 (y, DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel b.1.1.2)
    (G.tube_in_buffer b.1.1.1 _)]
  rw [G.staticNeckChart_eq_neckChart b.1 ⟨(y, (0 : ℝ)), hz⟩]
  have hbl : (if b.1.1.2 then (1 : ℝ) else -1) * (1 + (0 : ℝ)) =
      (DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel b.1.1.2 : ℝ) := by
    cases hb : b.1.1.2 <;> simp [DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel]
  exact congrArg
    (fun w : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.delta b.1.1.1) => ((G.neck b.1.1.1).chart w).1)
    (Subtype.ext (Prod.ext rfl hbl))

theorem exists_isOpen_subset_supportRegion_of_childCore_notMem_staticNeckImage
    (x : G.transition.ChildCore c)
    (hnot : ∀ b : G.ChildBoundary c,
      G.transition.childCoreIntoParent c x ∉ Set.range (G.staticNeckPoint c b)) :
    ∃ V : Set (G.Parent c).Carrier, IsOpen V ∧
      G.transition.childCoreIntoParent c x ∈ V ∧ V ⊆ supportRegion G c := by
  have hint : (𝓡∂ 3).IsInteriorPoint x.1 := by
    by_contra hx
    obtain ⟨b, hb⟩ := G.childCore_boundary_mem_range_staticNeckPoint c x hx
    exact hnot b hb
  let : CompactSpace G.transition.trace.tubes.core := G.transition.core_compact
  let : LocallyConnectedSpace G.transition.trace.tubes.core :=
    G.transition.core_locallyConnected
  obtain ⟨z₀, hz₀⟩ := ConnectedComponents.surjective_coe (G.transition.childCoreComponent c)
  have hUeq : ({z : G.transition.trace.tubes.core |
      ConnectedComponents.mk z = G.transition.childCoreComponent c} : Set _) =
      connectedComponent z₀ := by
    ext z
    rw [← hz₀]
    exact ConnectedComponents.coe_eq_coe'
  have hUopen : IsOpen ({z : G.transition.trace.tubes.core |
      ConnectedComponents.mk z = G.transition.childCoreComponent c} : Set _) := by
    rw [hUeq]
    exact isOpen_connectedComponent
  have hxU : x.1 ∈ ({z : G.transition.trace.tubes.core |
      ConnectedComponents.mk z = G.transition.childCoreComponent c} : Set _) := x.2
  have hnhds : ({z : G.transition.trace.tubes.core |
      ConnectedComponents.mk z = G.transition.childCoreComponent c} : Set _) ∈ 𝓝 x.1 :=
    hUopen.mem_nhds hxU
  have hW : Subtype.val ''
      ({z : G.transition.trace.tubes.core |
        ConnectedComponents.mk z = G.transition.childCoreComponent c} : Set _) ∈
      𝓝 (x.1.1 : (H.stage i.castSucc).Carrier) :=
    DifferentialGeometry.Topology.immersion_image_mem_nhds
      (G.transition.core_induced.isImmersion.isImmersionAt x.1)
      (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) hint hnhds
  obtain ⟨O, hOW, hOopen, hxO⟩ := mem_nhds_iff.mp hW
  refine ⟨Subtype.val ⁻¹' O, hOopen.preimage continuous_subtype_val, hxO, ?_⟩
  rintro y hy
  obtain ⟨w, hwU, hweq⟩ := hOW hy
  exact Or.inl ⟨⟨w, hwU⟩, Subtype.ext hweq⟩
theorem mem_neckBuffer_comparisonLevel (b : G.ChildBoundary c) (q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    (q, G.comparisonLevel c b) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta :=
  ⟨by linarith [G.comparisonLevel_lower c b, inv_pos.mpr (G.static b.1).neck.delta_pos],
   by linarith [G.comparisonLevel_negative c b, inv_pos.mpr (G.static b.1).neck.delta_pos]⟩

theorem levelSphere_eq_staticNeckPoint (b : G.ChildBoundary c) (q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    levelSphere G c b q = G.staticNeckPoint c b
      ⟨(q, G.comparisonLevel c b), G.mem_neckBuffer_comparisonLevel c b q⟩ := by
  have harg : (G.collarParameter c b
      (q, ⟨G.comparisonLevel c b, le_rfl, (G.comparisonLevel_negative c b).le⟩)).1 =
      (⟨(q, G.comparisonLevel c b), G.mem_neckBuffer_comparisonLevel c b q⟩ :
        DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) := by
    apply Subtype.ext
    rw [G.collarParameter_apply c b]
  apply Subtype.ext
  rw [levelSphere_apply, G.collarMap_apply]
  exact congrArg (fun w : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta =>
    ((G.static b.1).neck.chart w).1) harg

private theorem mem_closure_interior_of_boundaryChart
    {K : Set (G.Parent c).Carrier}
    {φ : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (G.Parent c).Carrier
        (EuclideanSpace ℝ (Fin 3)) ∞}
    (hK : ∀ y ∈ φ.source, y ∈ K ↔ 0 ≤ φ y 0)
    {x : (G.Parent c).Carrier} (hx : x ∈ φ.source) (hx0 : φ x 0 = 0) :
    x ∈ closure (interior K) := by
  rw [mem_closure_iff]
  intro U hU hxU
  have hUne : U ∩ φ.source ∈ 𝓝 x :=
    Filter.inter_mem (hU.mem_nhds hxU) (φ.open_source.mem_nhds hx)
  have hW : φ.toOpenPartialHomeomorph '' (U ∩ φ.source) ∈ 𝓝 (φ x) :=
    φ.toOpenPartialHomeomorph.image_mem_nhds hx hUne
  obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp hW
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he0 : e0 0 = 1 := by simp [e0]
  have he0norm : ‖e0‖ = 1 := by simp [e0]
  let v : EuclideanSpace ℝ (Fin 3) := (φ x) + (r / 2) • e0
  have hvW : v ∈ φ.toOpenPartialHomeomorph '' (U ∩ φ.source) := by
    apply hrsub
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : v - φ x = (r / 2) • e0 := by
      change ((φ x) + (r / 2) • e0) - φ x = (r / 2) • e0
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), he0norm, mul_one]
    linarith
  have hvP : 0 < v 0 := by
    change 0 < (φ x) 0 + (r / 2) * e0 0
    rw [hx0, he0]
    linarith
  obtain ⟨y, ⟨hyU, hysrc⟩, hyv⟩ := hvW
  refine ⟨y, hyU, ?_⟩
  have hOopen : IsOpen (φ.source ∩ φ ⁻¹' {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0}) :=
    φ.toOpenPartialHomeomorph.isOpen_inter_preimage
      (isOpen_lt continuous_const (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 0))
  have hOsub : φ.source ∩ φ ⁻¹' {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} ⊆ K := by
    rintro y ⟨hy, hypos⟩
    exact (hK y hy).mpr (le_of_lt hypos)
  exact interior_maximal hOsub hOopen ⟨hysrc, by
    change 0 < (φ.toPartialEquiv y : EuclideanSpace ℝ (Fin 3)).ofLp 0
    have hyv' : (φ.toPartialEquiv y : EuclideanSpace ℝ (Fin 3)) = v := hyv
    rw [hyv']
    exact hvP⟩

private theorem closure_interior_supportRegion :
    closure (interior (supportRegion G c)) = supportRegion G c := by
  apply Subset.antisymm
  · exact (isCompact_supportRegion G c).isClosed.closure_subset_iff.mpr interior_subset
  · intro x hx
    by_cases hxi : x ∈ interior (supportRegion G c)
    · exact subset_closure hxi
    · by_cases hxneck : ∃ (b : G.ChildBoundary c) (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta),
          G.staticNeckPoint c b z = x
      · obtain ⟨b, z, rfl⟩ := hxneck
        obtain ⟨φ, hφ, hcoord, hmem⟩ := G.exists_ambientChart_staticNeckImage c b z
        have hzle : G.comparisonLevel c b ≤ z.1.2 :=
          (G.staticNeckPoint_mem_supportRegion_iff c b z).mp hx
        have hznotgt : ¬ G.comparisonLevel c b < z.1.2 := by
          intro hlt
          have hOopen : IsOpen (φ.source ∩ φ ⁻¹' {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0}) :=
            φ.toOpenPartialHomeomorph.isOpen_inter_preimage
              (isOpen_lt continuous_const (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 0))
          have hOsub : φ.source ∩ φ ⁻¹' {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} ⊆
              supportRegion G c := by
            rintro y ⟨hy, hypos⟩
            exact (hmem y hy).mpr (le_of_lt hypos)
          have hmemO : G.staticNeckPoint c b z ∈
              φ.source ∩ φ ⁻¹' {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} := by
            refine ⟨hφ, ?_⟩
            change 0 < (φ (G.staticNeckPoint c b z)).ofLp 0
            rw [hcoord]
            linarith
          exact hxi (interior_maximal hOsub hOopen hmemO)
        have hz : z.1.2 = G.comparisonLevel c b := le_antisymm (le_of_not_gt hznotgt) hzle
        exact mem_closure_interior_of_boundaryChart (G := G) (c := c) hmem hφ (by rw [hcoord, hz, sub_self])
      · have hcore : x ∈ Set.range (G.transition.childCoreIntoParent c) :=
          G.mem_childCore_range_of_notMem_staticNeckImage c x hx (by
            intro b hb
            exact hxneck ⟨b, hb⟩)
        obtain ⟨x', hx'⟩ := hcore
        obtain ⟨V, hVopen, hx'V, hVsub⟩ :=
          G.exists_isOpen_subset_supportRegion_of_childCore_notMem_staticNeckImage c x' (by
            intro b hb
            rw [hx'] at hb
            exact hxneck ⟨b, hb⟩)
        exact subset_closure (interior_maximal hVsub hVopen (hx' ▸ hx'V))

private theorem frontier_supportRegion_subset_levelSphere :
    frontier (supportRegion G c) ⊆ ⋃ b, Set.range (levelSphere G c b) := by
  intro x hx
  have hxK : x ∈ supportRegion G c := by
    rw [← (isCompact_supportRegion G c).isClosed.closure_eq]
    exact hx.1
  have hxnotint : x ∉ interior (supportRegion G c) := hx.2
  by_cases hxneck : ∃ (b : G.ChildBoundary c) (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta),
      G.staticNeckPoint c b z = x
  · obtain ⟨b, z, rfl⟩ := hxneck
    obtain ⟨φ, hφ, hcoord, hmem⟩ := G.exists_ambientChart_staticNeckImage c b z
    have hzle : G.comparisonLevel c b ≤ z.1.2 :=
      (G.staticNeckPoint_mem_supportRegion_iff c b z).mp hxK
    have hznotgt : ¬ G.comparisonLevel c b < z.1.2 := by
      intro hlt
      have hOopen : IsOpen (φ.source ∩ φ ⁻¹' {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0}) :=
        φ.toOpenPartialHomeomorph.isOpen_inter_preimage
          (isOpen_lt continuous_const (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 0))
      have hOsub : φ.source ∩ φ ⁻¹' {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} ⊆
          supportRegion G c := by
        rintro y ⟨hy, hypos⟩
        exact (hmem y hy).mpr (le_of_lt hypos)
      have hmemO : G.staticNeckPoint c b z ∈
          φ.source ∩ φ ⁻¹' {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} := by
        refine ⟨hφ, ?_⟩
        change 0 < (φ (G.staticNeckPoint c b z)).ofLp 0
        rw [hcoord]
        linarith
      exact hxnotint (interior_maximal hOsub hOopen hmemO)
    have hz : z.1.2 = G.comparisonLevel c b := le_antisymm (le_of_not_gt hznotgt) hzle
    refine Set.mem_iUnion.mpr ⟨b, ?_⟩
    refine ⟨z.1.1, ?_⟩
    rw [G.levelSphere_eq_staticNeckPoint c b z.1.1]
    have hz' : z = (⟨(z.1.1, G.comparisonLevel c b),
        G.mem_neckBuffer_comparisonLevel c b z.1.1⟩ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) := by
      apply Subtype.ext
      exact Prod.ext rfl hz
    exact (congrArg (G.staticNeckPoint c b) hz').symm
  · have hcore : x ∈ Set.range (G.transition.childCoreIntoParent c) :=
      G.mem_childCore_range_of_notMem_staticNeckImage c x hxK (by
        intro b hb
        exact hxneck ⟨b, hb⟩)
    obtain ⟨x', hx'⟩ := hcore
    obtain ⟨V, hVopen, hx'V, hVsub⟩ :=
      G.exists_isOpen_subset_supportRegion_of_childCore_notMem_staticNeckImage c x' (by
        intro b hb
        rw [hx'] at hb
        exact hxneck ⟨b, hb⟩)
    exact absurd (interior_maximal hVsub hVopen (hx' ▸ hx'V)) hxnotint

private theorem exists_collarDiffeomorph (b : G.ChildBoundary c) :
    ∃ e : PartialDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ)
        (G.Parent c).Carrier ∞,
      (∀ q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, (q, (0 : ℝ)) ∈ e.source) ∧
      (∀ q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, e (q, 0) = levelSphere G c b q) := by
  classical
  obtain ⟨σ, hσsource, hσinv, hσleft⟩ := G.exists_staticNeck_inverse c b
  let cl := G.comparisonLevel c b
  let T : Set (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ) := univ ×ˢ Ioo (-1 : ℝ) 1
  have hT : IsOpen T := isOpen_univ.prod isOpen_Ioo
  have hmem : ∀ (p : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ), p ∈ T →
      (p.1, p.2 + cl) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta := by
    rintro ⟨q, t⟩ hp
    refine ⟨?_, ?_⟩
    · linarith [hp.2.1, G.comparisonLevel_lower c b,
        inv_pos.mpr (G.static b.1).neck.delta_pos]
    · linarith [hp.2.2, G.comparisonLevel_negative c b,
        inv_pos.mpr (G.static b.1).neck.delta_pos]
  let z0 : ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) :=
    ⟨(DifferentialGeometry.Topology.sphereTwoNorth, cl), by
      simpa using hmem (DifferentialGeometry.Topology.sphereTwoNorth, 0)
        ⟨mem_univ _, by norm_num⟩⟩
  let U : Set ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) :=
    {z | (z : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder).2 - cl ∈ Ioo (-1 : ℝ) 1}
  have hU : IsOpen U := by
    have hcont : Continuous fun z : ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) =>
        (z : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder).2 - cl := by fun_prop
    exact isOpen_Ioo.preimage hcont
  let target : Set (G.Parent c).Carrier := σ.source ∩ σ ⁻¹' U
  have htarget : IsOpen target := σ.toOpenPartialHomeomorph.isOpen_inter_preimage hU
  let toFun : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ → (G.Parent c).Carrier := fun p =>
    if hp : p ∈ T then G.staticNeckPoint c b ⟨(p.1, p.2 + cl), hmem p hp⟩
    else G.staticNeckPoint c b z0
  let invFun : (G.Parent c).Carrier → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ := fun y =>
    if hy : y ∈ target then ((σ y).1.1, (σ y).1.2 - cl)
    else (DifferentialGeometry.Topology.sphereTwoNorth, 0)
  have hmap_source : Set.MapsTo toFun T target := by
    intro p hp
    have hto : toFun p = G.staticNeckPoint c b ⟨(p.1, p.2 + cl), hmem p hp⟩ := by
      simp only [toFun, dite_eq_left hp]
    rw [hto]
    refine ⟨?_, ?_⟩
    · rw [hσsource]
      exact Set.mem_range_self _
    · change (σ (G.staticNeckPoint c b ⟨(p.1, p.2 + cl), hmem p hp⟩)) ∈ U
      rw [hσleft]
      simpa only [U, Set.mem_ofPred_eq, add_sub_cancel_right] using hp.2
  have hmap_target : Set.MapsTo invFun target T := by
    intro y hy
    have hinv : invFun y = ((σ y).1.1, (σ y).1.2 - cl) := by
      simp only [invFun, dite_eq_left hy]
    rw [hinv]
    exact ⟨mem_univ _, by simpa only [U, Set.mem_ofPred_eq] using (show (σ y) ∈ U from hy.2)⟩
  have hleft : Set.LeftInvOn invFun toFun T := by
    intro p hp
    have hto : toFun p = G.staticNeckPoint c b ⟨(p.1, p.2 + cl), hmem p hp⟩ := by
      simp only [toFun, dite_eq_left hp]
    have hmems : toFun p ∈ target := hmap_source hp
    have hinv : invFun (toFun p) = ((σ (toFun p)).1.1, (σ (toFun p)).1.2 - cl) := by
      simp only [invFun, dite_eq_left hmems]
    rw [hinv, hto, hσleft]
    ext <;> simp
  have hright : Set.RightInvOn invFun toFun target := by
    intro y hy
    have hinv : invFun y = ((σ y).1.1, (σ y).1.2 - cl) := by
      simp only [invFun, dite_eq_left hy]
    have hmems : invFun y ∈ T := hmap_target hy
    have hmems' : ((σ y).1.1, (σ y).1.2 - cl + cl) ∈
        DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta := by
      have h := hmem (invFun y) hmems
      simpa only [hinv] using h
    have hto : toFun (invFun y) = G.staticNeckPoint c b
        ⟨((σ y).1.1, (σ y).1.2 - cl + cl), hmems'⟩ := by
      simp only [toFun, dite_eq_left hmems]
      congr 1
      apply Subtype.ext
      simp only [hinv]
    rw [hto]
    have hz : (⟨((σ y).1.1, (σ y).1.2 - cl + cl), hmems'⟩ :
        ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta)) = σ y := by
      apply Subtype.ext
      exact Prod.ext rfl (by simp)
    rw [hz]
    have hyrange : y ∈ Set.range (G.staticNeckPoint c b) := by
      rw [← hσsource]
      exact hy.1
    obtain ⟨z, rfl⟩ := hyrange
    exact hσinv (G.staticNeckPoint c b z) (Set.mem_range_self z)
  have hto_smooth : ContMDiffOn DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ toFun T := by
    let f : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ → ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) := fun p =>
      if hp : p ∈ T then ⟨(p.1, p.2 + cl), hmem p hp⟩ else z0
    have hf : ContMDiffOn DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ f T := by
      apply (DifferentialGeometry.Manifold.contMDiffOn_subtypeVal_comp_iff
        (U := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) f T).mp
      have hraw : ContMDiffOn DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞
          (fun p : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ => (p.1, p.2 + cl)) T := by
        exact contMDiffOn_fst.prodMk (contMDiffOn_snd.add (contMDiffOn_const (c := cl)))
      exact hraw.congr (fun p hp => by
        simp only [Function.comp_apply, f, dite_eq_left hp])
    have hstatic : ContMDiff DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (fun z : ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) => G.staticNeckPoint c b z) :=
      (G.staticNeckPoint_isSmoothEmbedding c b).contMDiff
    exact (hstatic.comp_contMDiffOn hf).congr (fun p hp => by
      simp only [Function.comp_apply, toFun, f, dite_eq_left hp])
  have hinv_smooth : ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ invFun target := by
    let g : ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) → DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder := fun z =>
      ((z : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder).1, (z : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder).2 - cl)
    have hg : ContMDiff DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ g := by
      exact contMDiff_subtype_val.fst.prodMk (contMDiff_subtype_val.snd.sub contMDiff_const)
    have hσ' : ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ (fun y => σ y) target :=
      σ.contMDiffOn_toFun.mono (fun y hy => hy.1)
    have hcomp : ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ (fun y => g (σ y)) target :=
      hg.comp_contMDiffOn hσ'
    exact hcomp.congr (fun y hy => by
      simp only [invFun, dite_eq_left hy, g])
  let e : PartialDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ)
      (G.Parent c).Carrier ∞ :=
    { toPartialEquiv :=
        { toFun := toFun
          invFun := invFun
          source := T
          target := target
          map_source' := hmap_source
          map_target' := hmap_target
          left_inv' := hleft
          right_inv' := hright }
      open_source := hT
      open_target := htarget
      contMDiffOn_toFun := hto_smooth
      contMDiffOn_invFun := hinv_smooth }
  refine ⟨e, ?_, ?_⟩
  · intro q
    exact ⟨mem_univ _, by norm_num⟩
  · intro q
    change toFun (q, 0) = levelSphere G c b q
    have hto : toFun (q, 0) = G.staticNeckPoint c b
        ⟨(q, 0 + cl), hmem (q, 0) ⟨mem_univ _, by norm_num⟩⟩ := by
      simp only [toFun, dite_eq_left (show (q, (0 : ℝ)) ∈ T from ⟨mem_univ _, by norm_num⟩)]
    rw [hto]
    have hq : (⟨(q, 0 + cl), hmem (q, 0) ⟨mem_univ _, by norm_num⟩⟩ :
        ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta)) =
        ⟨(q, cl), G.mem_neckBuffer_comparisonLevel c b q⟩ := by
      apply Subtype.ext
      simp
    rw [hq]
    exact (G.levelSphere_eq_staticNeckPoint c b q).symm

theorem exists_smoothBoundaryAtlas :
    Nonempty (DifferentialGeometry.Topology.SmoothBoundaryAtlas DifferentialGeometry.Topology.Manifold.Background.ThreeModel 3
      (supportRegion G c)) := by
  classical
  let : ConnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :=
    Subtype.connectedSpace (isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one)
  choose e he hlevel using fun b : G.ChildBoundary c => G.exists_collarDiffeomorph c b
  have hzero : ∀ (b : G.ChildBoundary c) (q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2), (q, (0 : ℝ)) ∈ (e b).source :=
    fun b q => he b q
  have hdisjoint : Pairwise fun b d : G.ChildBoundary c =>
      Disjoint (Set.range fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => e b (q, 0))
        (Set.range fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => e d (q, 0)) := by
    intro b d hbd
    have hb : (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => e b (q, 0)) = levelSphere G c b := funext (hlevel b)
    have hd : (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => e d (q, 0)) = levelSphere G c d := funext (hlevel d)
    rw [hb, hd]
    exact pairwise_disjoint_levelSphere G c hbd
  have hfrontier : frontier (supportRegion G c) ⊆
      ⋃ b : G.ChildBoundary c, Set.range fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => e b (q, 0) := by
    refine (G.frontier_supportRegion_subset_levelSphere c).trans ?_
    apply Set.iUnion_mono
    intro b
    rw [show (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => e b (q, 0)) = levelSphere G c b from funext (hlevel b)]
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (G.Parent c).Carrier := (G.Parent c).charts
  let _ : IsManifold (𝓡 3) ∞ (G.Parent c).Carrier := (G.Parent c).smooth
  obtain ⟨C, -⟩ :=
    DifferentialGeometry.Topology.exists_smoothBoundaryAtlas_of_finite_disjoint_collars
      (n := 2) (N := DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (M := (G.Parent c).Carrier)
      (ι := G.ChildBoundary c) e hzero hdisjoint
      (G.closure_interior_supportRegion c) hfrontier
  exact ⟨C⟩

theorem isBoundaryPoint_iff_exists_levelSphere
    (C : DifferentialGeometry.Topology.SmoothBoundaryAtlas DifferentialGeometry.Topology.Manifold.Background.ThreeModel 3 (supportRegion G c))
    (hbdry : ∀ x : (supportRegion G c),
      C.ambientChart x x.val 0 = 0 ↔
        ∃ b : G.ChildBoundary c, x.val ∈ Set.range (levelSphere G c b))
    (x : (supportRegion G c)) :
    letI := C.toChartedSpace
    (𝓡∂ 3).IsBoundaryPoint x ↔
      ∃ b : G.ChildBoundary c, x.val ∈ Set.range (levelSphere G c b) := by
  let := C.toChartedSpace
  rw [C.isBoundaryPoint_iff x]
  exact hbdry x

theorem isConnected_interiorImage_supportRegion
    (C : DifferentialGeometry.Topology.SmoothBoundaryAtlas DifferentialGeometry.Topology.Manifold.Background.ThreeModel 3 (supportRegion G c)) :
    letI := C.toChartedSpace
    letI := C.isManifold
    IsConnected ((Subtype.val : (supportRegion G c) → (G.Parent c).Carrier) ''
      (𝓡∂ 3).interior (supportRegion G c)) := by
  let := C.toChartedSpace
  let := C.isManifold
  have hconn : IsConnected (supportRegion G c) := isConnected_supportRegion G c
  let : ConnectedSpace (supportRegion G c) := isConnected_iff_connectedSpace.mp hconn
  have hpre : IsPreconnected ((𝓡∂ 3).interior (supportRegion G c)) :=
    DifferentialGeometry.Topology.Manifold.isPreconnected_manifold_interior
  have hne : ((𝓡∂ 3).interior (supportRegion G c)).Nonempty :=
    DifferentialGeometry.Topology.Manifold.dense_manifold_interior.nonempty
  exact ⟨hne.image _, hpre.image _ continuous_subtype_val.continuousOn⟩

noncomputable def sphereFun (b : G.ChildBoundary c) : C(DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, (supportRegion G c)) :=
  ⟨fun y => ⟨levelSphere G c b y, levelSphere_mem_supportRegion G c b y⟩,
    Continuous.subtype_mk (levelSphere G c b).continuous _⟩

theorem sphereFun_apply (b : G.ChildBoundary c) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    (sphereFun G c b y).1 = levelSphere G c b y := rfl

theorem sphereFun_pairwise_disjoint :
    Pairwise fun b d : G.ChildBoundary c =>
      Disjoint (Set.range (sphereFun G c b)) (Set.range (sphereFun G c d)) := by
  intro b d hbd
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨y, rfl⟩ := hz
  obtain ⟨y', hy'⟩ := hz'
  exact Set.disjoint_left.mp (pairwise_disjoint_levelSphere G c hbd)
    (Set.mem_range_self y) ⟨y', congrArg Subtype.val hy'⟩

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end SupportRegionNeckMerge

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)
  (c : ConnectedComponents (H.stage i.succ).Carrier)

theorem staticNeckPoint_range_disjoint (b d : G.ChildBoundary c) (h : b ≠ d) :
    Disjoint (Set.range (G.staticNeckPoint c b)) (Set.range (G.staticNeckPoint c d)) := by
  have hidx : b.1.1.1 ≠ d.1.1.1 := by
    intro hidx
    have hbret : (H.event i).RetainedBoundary b.1.1 :=
      G.transition.retainedBoundary_of_mem_childCapBoundary c ⟨b.1.1, b.2⟩
    have hdret : (H.event i).RetainedBoundary d.1.1 :=
      G.transition.retainedBoundary_of_mem_childCapBoundary c ⟨d.1.1, d.2⟩
    have hside : b.1.1.2 = d.1.1.2 :=
      G.retainedBoundary_side_eq (α := d.1.1.1) (hidx ▸ hbret) hdret
    exact h (Subtype.ext (Subtype.ext (Prod.ext hidx hside)))
  refine Set.disjoint_left.mpr fun y hy hz => ?_
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨w, hw⟩ := hz
  have hstage : ((G.static b.1).neck.chart z).1 = ((G.static d.1).neck.chart w).1 :=
    congrArg (fun p : (G.Parent c).Carrier => (p.1 : (H.stage i.castSucc).Carrier)) hw.symm
  have heq : ((G.neck b.1.1.1).chart
      ⟨(z.1.1, (if b.1.1.2 then (1 : ℝ) else -1) * (1 + z.1.2)),
        G.recenter_in_buffer b.1 z⟩).1 =
      ((G.neck d.1.1.1).chart
      ⟨(w.1.1, (if d.1.1.2 then (1 : ℝ) else -1) * (1 + w.1.2)),
        G.recenter_in_buffer d.1 w⟩).1 := by
    rw [← G.staticNeckChart_eq_neckChart b.1 z, hstage,
      G.staticNeckChart_eq_neckChart d.1 w]
  exact Set.disjoint_left.mp (G.buffer_disjoint hidx)
    (Set.mem_range_self _) ⟨_, Subtype.ext heq.symm⟩

theorem exists_smoothBoundaryAtlas_levelSphere_iff :
    ∃ C : DifferentialGeometry.Topology.SmoothBoundaryAtlas DifferentialGeometry.Topology.Manifold.Background.ThreeModel 3
        (supportRegion G c),
      ∀ x : (supportRegion G c),
        C.ambientChart x x.val 0 = 0 ↔
          ∃ b : G.ChildBoundary c, x.val ∈ Set.range (levelSphere G c b) := by
  classical
  have hchart : ∀ x : (supportRegion G c),
      ∃ φ : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (G.Parent c).Carrier
          (EuclideanSpace ℝ (Fin 3)) ∞,
        x.val ∈ φ.source ∧
        (φ x.val 0 = 0 ↔ ∃ b : G.ChildBoundary c, x.val ∈ Set.range (levelSphere G c b)) ∧
        ∀ y ∈ φ.source, (y ∈ supportRegion G c ↔ 0 ≤ φ y 0) := by
    intro x
    by_cases hx : ∃ b : G.ChildBoundary c, x.val ∈ Set.range (G.staticNeckPoint c b)
    · obtain ⟨b, z₀, hz₀⟩ := hx
      obtain ⟨φ, hφ, hcoord, hmem⟩ := G.exists_ambientChart_staticNeckImage c b z₀
      have hsrc : x.val ∈ φ.source := hz₀ ▸ hφ
      refine ⟨φ, hsrc, ?_, hmem⟩
      rw [← hz₀, hcoord]
      constructor
      · intro h0
        have hz2 : z₀.1.2 = G.comparisonLevel c b := by linarith
        have hz02 : z₀ = (⟨(z₀.1.1, G.comparisonLevel c b), by
            refine ⟨?_, ?_⟩ <;>
              linarith [G.comparisonLevel_lower c b, G.comparisonLevel_negative c b,
                inv_pos.mpr (G.static b.1).neck.delta_pos]⟩ :
            DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) := by
          apply Subtype.ext
          exact Prod.ext rfl hz2
        refine ⟨b, z₀.1.1, ?_⟩
        rw [G.levelSphere_eq_staticNeckPoint c b z₀.1.1]
        exact congrArg (G.staticNeckPoint c b) hz02.symm
      · rintro ⟨b', y, hy⟩
        rcases eq_or_ne b b' with hbb | hne
        · rw [← hbb] at hy
          rw [G.levelSphere_eq_staticNeckPoint c b y] at hy
          have hzy := (G.staticNeckPoint_isSmoothEmbedding c b).isEmbedding.injective hy
          have h2 : (⟨(y, G.comparisonLevel c b), G.mem_neckBuffer_comparisonLevel c b y⟩ :
              DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta).1.2 = z₀.1.2 :=
            congrArg (fun q : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta => q.1.2) hzy
          linarith
        · rw [G.levelSphere_eq_staticNeckPoint c b' y] at hy
          let q : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b'.1).delta :=
            ⟨(y, G.comparisonLevel c b'), G.mem_neckBuffer_comparisonLevel c b' y⟩
          have hy' : G.staticNeckPoint c b' q = G.staticNeckPoint c b z₀ :=
            (congrArg (G.staticNeckPoint c b') (Subtype.ext rfl)).symm.trans hy
          exact absurd ⟨z₀, hy'.symm⟩ (Set.disjoint_left.mp
            (G.staticNeckPoint_range_disjoint c b' b (Ne.symm hne))
            (Set.mem_range_self q))
    · have hcore : x.val ∈ Set.range (G.transition.childCoreIntoParent c) :=
        G.mem_childCore_range_of_notMem_staticNeckImage c x.val x.2 (by
          intro b hb
          exact hx ⟨b, hb⟩)
      obtain ⟨x', hx'⟩ := hcore
      obtain ⟨V, hVopen, hx'V, hVsub⟩ :=
        G.exists_isOpen_subset_supportRegion_of_childCore_notMem_staticNeckImage c x' (by
          intro b hb
          exact hx ⟨b, hx' ▸ hb⟩)
      obtain ⟨φ, hxin, hsub, hpos⟩ :=
        DifferentialGeometry.Topology.exists_positiveChart_of_mem_open (n := 3) hVopen
          (hx' ▸ hx'V)
      refine ⟨φ, hxin, ?_, ?_⟩
      · constructor
        · intro h0
          exact absurd h0 (ne_of_gt (hpos x.val hxin))
        · rintro ⟨b', hb'⟩
          obtain ⟨y, hy⟩ := hb'
          let q : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b'.1).delta :=
            ⟨(y, G.comparisonLevel c b'), G.mem_neckBuffer_comparisonLevel c b' y⟩
          exact absurd ⟨b', ⟨q, (congrArg (G.staticNeckPoint c b') (Subtype.ext rfl)).trans
            ((G.levelSphere_eq_staticNeckPoint c b' y).symm.trans hy)⟩⟩ hx
      · intro y hy
        exact iff_of_true (hVsub (hsub hy)) (hpos y hy).le
  choose φ hφsrc hφbdry hφiff using hchart
  exact ⟨{ ambientChart := φ, mem_source := hφsrc, mem_iff := hφiff }, hφbdry⟩

noncomputable def translateChart (t : ℝ) : OpenPartialHomeomorph ℝ ℝ :=
  PartialDiffeomorph.toOpenPartialHomeomorph
    (DifferentialGeometry.Topology.translateDiffeomorph t).toPartialDiffeomorph

@[simp]
theorem translateChart_apply (t r : ℝ) : translateChart t r = r + t := by
  rw [translateChart]
  rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
  change (DifferentialGeometry.Topology.translateDiffeomorph t).toEquiv r = r + t
  rfl

theorem translateChart_mem_maximalAtlas (t : ℝ) :
    translateChart t ∈ IsManifold.maximalAtlas (𝓘(ℝ, ℝ)) ∞ ℝ := by
  apply DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  · exact (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn

theorem levelSlice_isSmoothEmbedding (b : G.ChildBoundary c) :
    IsSmoothEmbedding (𝓡 2) DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞
      (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => ((y, G.comparisonLevel c b) : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder)) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 2)) (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) ℝ ℝ
  refine ⟨?_, isEmbedding_prodMkLeft (G.comparisonLevel c b)⟩
  refine ⟨ℝ, inferInstance, inferInstance, fun y => ?_⟩
  apply IsImmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))
    (chartAt (EuclideanSpace ℝ (Fin 2)) y)
    ((chartAt (EuclideanSpace ℝ (Fin 2)) y).prod
      (translateChart (-(G.comparisonLevel c b))))
    (mem_chart_source _ y)
    ⟨mem_chart_source _ y, mem_univ _⟩
    (IsManifold.chart_mem_maximalAtlas y)
    (IsManifold.mem_maximalAtlas_prod (IsManifold.chart_mem_maximalAtlas y)
      (translateChart_mem_maximalAtlas (-(G.comparisonLevel c b))))
    (fun z hz => by refine ⟨by simpa using hz, mem_univ _⟩)
  intro z hz
  rw [Function.comp_apply, Function.comp_apply, OpenPartialHomeomorph.extend_prod]
  rw [PartialEquiv.prod_coe]
  simp only [Function.comp_apply, ContinuousLinearEquiv.refl_apply]
  rw [((chartAt (EuclideanSpace ℝ (Fin 2)) y).extend (𝓡 2)).right_inv hz]
  refine Prod.ext rfl ?_
  rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
    modelWithCornersSelf_coe, id_eq]
  change translateChart (-(G.comparisonLevel c b)) (G.comparisonLevel c b) = 0
  rw [translateChart_apply]
  ring

theorem levelSlice_neckBuffer_isSmoothEmbedding (b : G.ChildBoundary c) :
    IsSmoothEmbedding (𝓡 2) DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞
      (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (⟨(y, G.comparisonLevel c b), G.mem_neckBuffer_comparisonLevel c b y⟩ :
        ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta))) :=
  DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
    (𝓡 2) (DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta) _
    (G.levelSlice_isSmoothEmbedding c b)

theorem sphereFun_isSmoothEmbedding (b : G.ChildBoundary c) :
    IsSmoothEmbedding (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (sphereFun G c b y).1) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hcomp : IsSmoothEmbedding (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (G.staticNeckPoint c b ∘
        fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (⟨(y, G.comparisonLevel c b), G.mem_neckBuffer_comparisonLevel c b y⟩ :
          ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta))) :=
    IsSmoothEmbedding.comp (G.staticNeckPoint_isSmoothEmbedding c b)
      (G.levelSlice_neckBuffer_isSmoothEmbedding c b) hn
  have heq : (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (sphereFun G c b y).1) =
      (G.staticNeckPoint c b ∘
        fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (⟨(y, G.comparisonLevel c b), G.mem_neckBuffer_comparisonLevel c b y⟩ :
          ↥(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b.1).delta))) := by
    funext y
    rw [Function.comp_apply, sphereFun_apply, G.levelSphere_eq_staticNeckPoint c b y]
  simpa only [heq] using hcomp

theorem mem_range_sphereFun_iff (b : G.ChildBoundary c) (x : supportRegion G c) :
    x ∈ Set.range (sphereFun G c b) ↔ x.val ∈ Set.range (levelSphere G c b) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

theorem exists_smoothSphericalRegion_supportRegion :
    ∃ (S : DifferentialGeometry.Topology.ThreeManifold.SmoothSphericalRegion (G.Parent c)) (hlabel : G.ChildBoundary c ≃ S.Boundary),
      S.region = supportRegion G c ∧
      (∀ b : G.ChildBoundary c,
        (Subtype.val : S.region → (G.Parent c).Carrier) '' Set.range (S.sphere (hlabel b)) =
          Set.range fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => G.collarMap c b (y,
            ⟨G.comparisonLevel c b, le_rfl, (G.comparisonLevel_negative c b).le⟩)) := by
  obtain ⟨C, hC⟩ := G.exists_smoothBoundaryAtlas_levelSphere_iff c
  let : ChartedSpace (EuclideanHalfSpace 3) (supportRegion G c) := C.toChartedSpace
  let : IsManifold (𝓡∂ 3) ∞ (supportRegion G c) := C.isManifold
  refine ⟨{ region := supportRegion G c
            compact := isCompact_supportRegion G c
            connected := isConnected_supportRegion G c
            charts := C.toChartedSpace
            smooth := C.isManifold
            induced :=
              DifferentialGeometry.Topology.SmoothBoundaryAtlas.isSmoothEmbedding_subtypeVal C
            interior_connected := isConnected_interiorImage_supportRegion G c C
            Boundary := G.ChildBoundary c
            finiteBoundary := Fintype.ofFinite (G.ChildBoundary c)
            sphere := sphereFun G c
            sphere_smooth := fun b => G.sphereFun_isSmoothEmbedding c b
            sphere_disjoint := G.sphereFun_pairwise_disjoint c
            boundary_eq := ?_ }, Equiv.refl (G.ChildBoundary c), rfl, ?_⟩
  · ext x
    rw [Set.mem_iUnion, ModelWithCorners.boundary, Set.mem_ofPred_eq]
    exact (G.isBoundaryPoint_iff_exists_levelSphere c C hC x).trans
      (exists_congr fun b => (G.mem_range_sphereFun_iff c b x).symm)
  · intro b
    rw [← Set.range_comp]
    rfl

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology
