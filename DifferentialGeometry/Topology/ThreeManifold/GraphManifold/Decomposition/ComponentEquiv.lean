module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Edges
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import DifferentialGeometry.Topology.FixedPoint.Brouwer
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.Manifold.IsotopyOrientationModel
public import DifferentialGeometry.Topology.Attachment.Defs
public import DifferentialGeometry.Analysis.LinearAlgebra.BoundaryBlockDeterminant
public import DifferentialGeometry.Topology.ThreeManifold.SolidTorus.MonodromyQuotient
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeBundle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance diskCharts : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

variable {W : CompactCarrier.{u}}

namespace EdgeBundle

variable (P : EdgeBundle W)

theorem mem_wholeComponent_of_mem_cbase_and_height_le {y : P.source} (hy : P.proj y ∈ P.cbase)
    (hl : P.height y ≤ P.level) :
    (y : W.Carrier) ∈ P.wholeComponent (Component.of hy) :=
  ⟨y, ⟨mem_connectedComponentIn hy, hl⟩, rfl⟩

theorem connectedComponentIn_edgePiece_subset {C : P.EdgeBaseComponent} {x : W.Carrier}
    (hx : x ∈ P.wholeComponent C) :
    connectedComponentIn P.edgePiece x ⊆ P.wholeComponent C := by
  obtain ⟨y, ⟨hyC, hyl⟩, rfl⟩ := hx
  have hyE : (y : W.Carrier) ∈ P.edgePiece := ⟨y, ⟨C.subset hyC, hyl⟩, rfl⟩
  have himage : Subtype.val '' (Subtype.val ⁻¹' connectedComponentIn P.edgePiece (y : W.Carrier) :
      Set P.source) = connectedComponentIn P.edgePiece (y : W.Carrier) := by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro z hz
    obtain ⟨w, -, rfl⟩ := connectedComponentIn_subset _ _ hz
    exact ⟨w, hz, rfl⟩
  have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn P.edgePiece (y : W.Carrier) :
      Set P.source) := by
    have hind : Topology.IsInducing (Subtype.val : P.source → W.Carrier) :=
      Topology.IsEmbedding.subtypeVal.isInducing
    rw [← hind.isPreconnected_image, himage]
    exact isPreconnected_connectedComponentIn
  have hbelow : ∀ w : P.source, (w : W.Carrier) ∈ connectedComponentIn P.edgePiece
      (y : W.Carrier) → P.proj w ∈ P.cbase ∧ P.height w ≤ P.level := by
    intro w hw
    obtain ⟨w', hw', hww'⟩ := connectedComponentIn_subset _ _ hw
    obtain rfl : w' = w := Subtype.ext hww'
    exact hw'
  have hproj : P.proj '' (Subtype.val ⁻¹' connectedComponentIn P.edgePiece (y : W.Carrier) :
      Set P.source) ⊆ connectedComponentIn P.cbase (P.proj y) := by
    refine (hpre.image _ P.proj.continuous.continuousOn).subset_connectedComponentIn
      ⟨y, mem_connectedComponentIn hyE, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (hbelow w hw).1
  have hC : connectedComponentIn P.cbase (P.proj y) = C.1 := by
    obtain ⟨c, -, hc⟩ := C.2
    rw [hc] at hyC ⊢
    exact (connectedComponentIn_eq hyC).symm
  intro z hz
  obtain ⟨w, hw, rfl⟩ := connectedComponentIn_subset _ _ hz
  refine ⟨w, ⟨?_, (hbelow w hz).2⟩, rfl⟩
  rw [← hC]
  exact hproj ⟨w, hz, rfl⟩

theorem connectedComponentIn_edgePiece_eq {C : P.EdgeBaseComponent} {x : W.Carrier}
    (hx : x ∈ P.wholeComponent C) (hC : IsPreconnected (P.wholeComponent C)) :
    connectedComponentIn P.edgePiece x = P.wholeComponent C :=
  Subset.antisymm (P.connectedComponentIn_edgePiece_subset hx)
    (hC.subset_connectedComponentIn hx (P.wholeComponent_subset_edgePiece C))

end EdgeBundle

namespace EdgeComponentModels

variable {P : EdgeBundle W} (M : EdgeComponentModels P)

theorem wholeComponent_isPreconnected (s : Fin M.intervalCount ⊕ Fin M.circleCount) :
    IsPreconnected (P.wholeComponent (M.componentEquiv s)) := by
  rcases s with i | j
  · rw [← M.intervalTriv_range i]
    have : PreconnectedSpace (ClosedCell 2) := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.closedCell_two_preconnectedSpace
    have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    exact isPreconnected_range (M.intervalTriv i).smooth.continuous
  · rw [← M.circleTriv_range j]
    have : PreconnectedSpace (ClosedCell 2) := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.closedCell_two_preconnectedSpace
    exact isPreconnected_range (M.circleTriv_smooth j).continuous

theorem wholeComponent_nonempty (s : Fin M.intervalCount ⊕ Fin M.circleCount) :
    (P.wholeComponent (M.componentEquiv s)).Nonempty := by
  rcases s with i | j
  · rw [← M.intervalTriv_range i]
    exact ⟨_, (closedCellCenter 2, ⟨0, left_mem_Icc.2 zero_le_one⟩), rfl⟩
  · rw [← M.circleTriv_range j]
    exact ⟨_, (closedCellCenter 2, 1), rfl⟩

def actualComponent (s : Fin M.intervalCount ⊕ Fin M.circleCount) : P.EdgeComponent :=
  ⟨P.wholeComponent (M.componentEquiv s), (M.wholeComponent_nonempty s).some,
    P.wholeComponent_subset_edgePiece _ (M.wholeComponent_nonempty s).some_mem,
    (P.connectedComponentIn_edgePiece_eq (M.wholeComponent_nonempty s).some_mem
      (M.wholeComponent_isPreconnected s)).symm⟩

theorem actualComponent_val (s : Fin M.intervalCount ⊕ Fin M.circleCount) :
    (M.actualComponent s).1 = P.wholeComponent (M.componentEquiv s) :=
  rfl

theorem actualComponent_injective : Injective M.actualComponent := by
  intro s s' hss'
  have hval : P.wholeComponent (M.componentEquiv s) = P.wholeComponent (M.componentEquiv s') :=
    congrArg Subtype.val hss'
  by_contra hne
  have hdisj := P.wholeComponent_disjoint fun h => hne (M.componentEquiv.injective h)
  rw [hval] at hdisj
  obtain ⟨x, hx⟩ := M.wholeComponent_nonempty s'
  exact Set.disjoint_left.1 hdisj hx hx

theorem actualComponent_surjective : Surjective M.actualComponent := by
  rintro ⟨K, x, hx, rfl⟩
  obtain ⟨y, ⟨hy, hl⟩, rfl⟩ := hx
  refine ⟨M.componentEquiv.symm (Component.of hy), Subtype.ext ?_⟩
  have hmem : (y : W.Carrier) ∈ P.wholeComponent
      (M.componentEquiv (M.componentEquiv.symm (Component.of hy))) := by
    rw [Equiv.apply_symm_apply]
    exact P.mem_wholeComponent_of_mem_cbase_and_height_le hy hl
  exact (P.connectedComponentIn_edgePiece_eq hmem (M.wholeComponent_isPreconnected _)).symm

def totalComponentEquivOf :
    (Fin M.intervalCount ⊕ Fin M.circleCount) ≃ P.EdgeComponent :=
  Equiv.ofBijective M.actualComponent
    ⟨M.actualComponent_injective, M.actualComponent_surjective⟩

end EdgeComponentModels

theorem totalComponentEquiv (P : EdgeBundle W) (M : EdgeComponentModels P) :
    ∃ e : (Fin M.intervalCount ⊕ Fin M.circleCount) ≃ P.EdgeComponent,
      ∀ s, (e s).1 = P.wholeComponent (M.componentEquiv s) :=
  ⟨M.totalComponentEquivOf, fun _ => rfl⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
