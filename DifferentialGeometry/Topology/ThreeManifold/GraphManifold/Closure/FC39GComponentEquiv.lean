import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0Edges

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

local instance diskCharts_G1 : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

variable {W : CompactCarrier.{u}}

namespace EdgeBundle

variable (P : EdgeBundle W)

theorem wholeComponent_subset_edgePiece_G1 (C : P.EdgeBaseComponent) :
    P.wholeComponent C ⊆ P.edgePiece := by
  rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
  exact ⟨y, ⟨C.subset hy, hy'⟩, rfl⟩

theorem mem_wholeComponent_of_G1 {y : P.source} (hy : P.proj y ∈ P.cbase)
    (hl : P.height y ≤ P.level) :
    (y : W.Carrier) ∈ P.wholeComponent (ActualComponent.of hy) :=
  ⟨y, ⟨mem_connectedComponentIn hy, hl⟩, rfl⟩

theorem connectedComponentIn_edgePiece_subset_G1 {C : P.EdgeBaseComponent} {x : W.Carrier}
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
      Topology.IsInducing.subtypeVal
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

theorem connectedComponentIn_edgePiece_eq_G1 {C : P.EdgeBaseComponent} {x : W.Carrier}
    (hx : x ∈ P.wholeComponent C) (hC : IsPreconnected (P.wholeComponent C)) :
    connectedComponentIn P.edgePiece x = P.wholeComponent C :=
  Subset.antisymm (P.connectedComponentIn_edgePiece_subset_G1 hx)
    (hC.subset_connectedComponentIn hx (P.wholeComponent_subset_edgePiece_G1 C))

end EdgeBundle

namespace EdgeComponentModels

variable {P : EdgeBundle W} (M : EdgeComponentModels P)

theorem closedCell_two_preconnectedSpace_G1 : PreconnectedSpace (ClosedCell 2) := by
  have hconv : Convex ℝ ({x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} : Set _) := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))
  exact Subtype.preconnectedSpace hconv.isPreconnected

theorem wholeComponent_isPreconnected_G1 (s : Fin M.intervalCount ⊕ Fin M.circleCount) :
    IsPreconnected (P.wholeComponent (M.componentEquiv s)) := by
  rcases s with i | j
  · rw [← M.intervalTriv_range i]
    have : PreconnectedSpace (ClosedCell 2) := closedCell_two_preconnectedSpace_G1
    have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    exact isPreconnected_range (M.intervalTriv i).smooth.continuous
  · rw [← M.circleTriv_range j]
    have : PreconnectedSpace (ClosedCell 2) := closedCell_two_preconnectedSpace_G1
    exact isPreconnected_range (M.circleTriv_smooth j).continuous

theorem wholeComponent_nonempty_G1 (s : Fin M.intervalCount ⊕ Fin M.circleCount) :
    (P.wholeComponent (M.componentEquiv s)).Nonempty := by
  rcases s with i | j
  · rw [← M.intervalTriv_range i]
    exact ⟨_, (closedCellCenter 2, ⟨0, left_mem_Icc.2 zero_le_one⟩), rfl⟩
  · rw [← M.circleTriv_range j]
    exact ⟨_, (closedCellCenter 2, 1), rfl⟩

def actualComponent_G1 (s : Fin M.intervalCount ⊕ Fin M.circleCount) : P.EdgeActualComponent :=
  ⟨P.wholeComponent (M.componentEquiv s), (M.wholeComponent_nonempty_G1 s).some,
    P.wholeComponent_subset_edgePiece_G1 _ (M.wholeComponent_nonempty_G1 s).some_mem,
    (P.connectedComponentIn_edgePiece_eq_G1 (M.wholeComponent_nonempty_G1 s).some_mem
      (M.wholeComponent_isPreconnected_G1 s)).symm⟩

theorem actualComponent_G1_val (s : Fin M.intervalCount ⊕ Fin M.circleCount) :
    (M.actualComponent_G1 s).1 = P.wholeComponent (M.componentEquiv s) :=
  rfl

theorem actualComponent_G1_injective : Injective M.actualComponent_G1 := by
  intro s s' hss'
  have hval : P.wholeComponent (M.componentEquiv s) = P.wholeComponent (M.componentEquiv s') :=
    congrArg Subtype.val hss'
  by_contra hne
  have hdisj := P.wholeComponent_disjoint fun h => hne (M.componentEquiv.injective h)
  rw [hval] at hdisj
  obtain ⟨x, hx⟩ := M.wholeComponent_nonempty_G1 s'
  exact Set.disjoint_left.1 hdisj hx hx

theorem actualComponent_G1_surjective : Surjective M.actualComponent_G1 := by
  rintro ⟨K, x, hx, rfl⟩
  obtain ⟨y, ⟨hy, hl⟩, rfl⟩ := hx
  refine ⟨M.componentEquiv.symm (ActualComponent.of hy), Subtype.ext ?_⟩
  have hmem : (y : W.Carrier) ∈ P.wholeComponent
      (M.componentEquiv (M.componentEquiv.symm (ActualComponent.of hy))) := by
    rw [Equiv.apply_symm_apply]
    exact P.mem_wholeComponent_of_G1 hy hl
  exact (P.connectedComponentIn_edgePiece_eq_G1 hmem (M.wholeComponent_isPreconnected_G1 _)).symm

def totalComponentEquivOf_G1 :
    (Fin M.intervalCount ⊕ Fin M.circleCount) ≃ P.EdgeActualComponent :=
  Equiv.ofBijective M.actualComponent_G1
    ⟨M.actualComponent_G1_injective, M.actualComponent_G1_surjective⟩

end EdgeComponentModels

theorem totalComponentEquiv_G1 (P : EdgeBundle W) (M : EdgeComponentModels P) :
    ∃ e : (Fin M.intervalCount ⊕ Fin M.circleCount) ≃ P.EdgeActualComponent,
      ∀ s, (e s).1 = P.wholeComponent (M.componentEquiv s) :=
  ⟨M.totalComponentEquivOf_G1, fun _ => rfl⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
