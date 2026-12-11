module

public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapTransitionSkeleton

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

universe u

private def sphereTwoPoint : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, PiLp.norm_single]
    norm_num⟩

private def sphereThreePoint : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, PiLp.norm_single]
    norm_num⟩

def sphereThreeStage : EventData.OrientedThreeStage where
  Carrier := DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3
  orientation := DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection.ofManifoldOrientation
    (DifferentialGeometry.sphereOrientation 3 (by decide))

theorem sphereThreeStage_nonempty : Nonempty sphereThreeStage.Carrier := ⟨sphereThreePoint⟩

def standardNeckTubeIsSmoothEmbedding : Prop :=
  letI : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
  IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ standardNeckTube

theorem standardNeckTubeSystem_tube_smooth (h : standardNeckTubeIsSmoothEmbedding) :
    letI : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
    ∀ a : standardNeckTubeSystem.Index,
      IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (standardNeckTubeSystem.tube a) := by
  intro a
  exact h

theorem standardNeckTubeSystem_nontrivial :
    Nonempty standardNeckTubeSystem.Index ∨ Nonempty (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) :=
  Or.inl standardNeckTubeSystem_index_nonempty

theorem standardNeckTubeSystem_boundarySpheres_disjoint :
    Disjoint (Set.range (standardNeckTubeSystem.boundarySphere (PUnit.unit, false)))
      (Set.range (standardNeckTubeSystem.boundarySphere (PUnit.unit, true))) := by
  rw [Set.disjoint_left]
  rintro p ⟨x, rfl⟩ ⟨y, hy⟩
  have h' : standardNeckTubeFun (x, TubeSystem.boundaryLevel false) =
      standardNeckTubeFun (y, TubeSystem.boundaryLevel true) := hy.symm
  have h2 : (TubeSystem.boundaryLevel false : ℝ) = (TubeSystem.boundaryLevel true : ℝ) :=
    congrArg (fun z : TubeDomain => (z.2 : ℝ)) (standardNeckTubeFun_injective h')
  exact absurd h2 (by norm_num [TubeSystem.boundaryLevel])

theorem standardNeckTubeSystem_boundarySphere_ne :
    standardNeckTubeSystem.boundarySphere (PUnit.unit, false) ≠
      standardNeckTubeSystem.boundarySphere (PUnit.unit, true) := by
  intro h
  have hmem : standardNeckTubeSystem.boundarySphere (PUnit.unit, false) sphereTwoPoint ∈
      Set.range (standardNeckTubeSystem.boundarySphere (PUnit.unit, true)) := by
    rw [← h]
    exact Set.mem_range_self _
  exact Set.disjoint_left.mp standardNeckTubeSystem_boundarySpheres_disjoint
    (Set.mem_range_self _) hmem

theorem standardNeckTubeSystem_core_nonempty : (standardNeckTubeSystem.core).Nonempty :=
  ⟨standardNeckTubeSystem.boundarySphere (PUnit.unit, false) sphereTwoPoint,
    TubeSystem.boundarySphere_mem_core (T := standardNeckTubeSystem) _ _⟩

theorem standardNeckTubeSystem_removedBand_ne_univ :
    standardNeckTubeSystem.removedBand PUnit.unit ≠ Set.univ := by
  intro h
  obtain ⟨x, hx⟩ := standardNeckTubeSystem_core_nonempty
  rw [TubeSystem.core, Set.mem_compl_iff] at hx
  exact hx (Set.mem_iUnion.mpr ⟨PUnit.unit, by rw [h]; exact Set.mem_univ x⟩)

local instance : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace PEmpty where
  atlas := ∅
  chartAt := fun x => PEmpty.elim x
  mem_chart_source := fun x => PEmpty.elim x
  chart_mem_atlas := fun x => PEmpty.elim x

def emptyTangentOrientationSection : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection PEmpty where
  orientation := fun x => PEmpty.elim x
  locally_constant := fun p => PEmpty.elim p

def emptyOrientedThreeStage : EventData.OrientedThreeStage where
  Carrier := PEmpty
  orientation := emptyTangentOrientationSection

theorem not_nonempty_smoothCutCapTransition_empty_output (P N : EventData.OrientedThreeStage.{0}) :
    ¬ Nonempty (SmoothCutCapTransition P emptyOrientedThreeStage emptyOrientedThreeStage N) :=
  not_nonempty_smoothCutCapTransition_of_isEmpty_pieces PEmpty.instIsEmpty PEmpty.instIsEmpty

end DifferentialGeometry.Topology.ThreeManifold.Surgery
