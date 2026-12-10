module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCoreRetraction
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemCoreRetraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CoreTopology
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PuncturedCoreCutSystems
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemDeformationRetract
public import DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSimplyConnected

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

def middleBandIntervalInclusion : Ioo (-1 : ℝ) 1 → Icc (-2 : ℝ) 2 :=
  fun t => ⟨t.1, by constructor <;> linarith [t.2.1, t.2.2]⟩

private theorem middleBandIntervalInclusion_isEmbedding :
    _root_.Topology.IsEmbedding middleBandIntervalInclusion := by
  apply _root_.Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
  exact _root_.Topology.IsEmbedding.subtypeVal

def middleBandInclusion : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Ioo (-1 : ℝ) 1 → DifferentialGeometry.Topology.ThreeManifold.TubeDomain :=
  Prod.map id middleBandIntervalInclusion

private theorem middleBandInclusion_isEmbedding :
    _root_.Topology.IsEmbedding middleBandInclusion :=
  _root_.Topology.IsEmbedding.id.prodMap middleBandIntervalInclusion_isEmbedding

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : DifferentialGeometry.Topology.ThreeManifold.TubeSystem M)

private theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.range_tube_middleBandInclusion (a : T.Index) :
    Set.range (T.tube a ∘ middleBandInclusion) = T.removedBand a := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨middleBandInclusion z, z.2.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z.1, ⟨z.2.1, hz⟩), ?_⟩
    congr 1

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.tube_middleBandInclusion_isOpenEmbedding (a : T.Index)
    (hopen : IsOpen (T.removedBand a)) :
    _root_.Topology.IsOpenEmbedding (T.tube a ∘ middleBandInclusion) :=
  ⟨(T.embedding a).comp middleBandInclusion_isEmbedding,
    (T.range_tube_middleBandInclusion a).symm ▸ hopen⟩

def _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.middleSphereCollar (a : T.Index) (hopen : IsOpen (T.removedBand a)) :
    DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar
      (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => T.tube a (y, (⟨0, by norm_num⟩ : Icc (-2 : ℝ) 2))) :=
  DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar.ofOpenInterval one_pos
    (T.tube a ∘ middleBandInclusion)
    (T.tube_middleBandInclusion_isOpenEmbedding a hopen)
    (by intro y; rfl)

@[simp] theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.middleSphereCollar_zero (a : T.Index) (hopen : IsOpen (T.removedBand a))
    (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    (T.middleSphereCollar a hopen).toFun (y, 0) = T.tube a (y, (⟨0, by norm_num⟩ : Icc (-2 : ℝ) 2)) :=
  (T.middleSphereCollar a hopen).zero_eq y

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.middleSphereCollar_range (a : T.Index) (hopen : IsOpen (T.removedBand a)) :
    (T.middleSphereCollar a hopen).range = T.removedBand a := by
  let h : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ ≃ₜ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Ioo (-1 : ℝ) 1 :=
    (Homeomorph.refl (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)).prodCongr
      (DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar.realHomeomorphIoo 1 one_pos)
  change Set.range ((T.tube a ∘ middleBandInclusion) ∘ h) = _
  rw [h.surjective.range_comp]
  exact T.range_tube_middleBandInclusion a

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.middleSphereCollar_toFun (a : T.Index) (hopen : IsOpen (T.removedBand a))
    (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (t : ℝ) :
    (T.middleSphereCollar a hopen).toFun (y, t) =
      T.tube a (y, ⟨
        (DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar.realHomeomorphIoo
          1 one_pos t : Set.Ioo (-1 : ℝ) 1).1,
        by
          have ht := (DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar.realHomeomorphIoo
            1 one_pos t : Set.Ioo (-1 : ℝ) 1).2
          constructor <;> linarith [ht.1, ht.2]⟩) := rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.middleSphereCollar_mem_positiveTube (a : T.Index) (hopen : IsOpen (T.removedBand a))
    (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
    {t : ℝ} (ht : 0 < t) :
    (T.middleSphereCollar a hopen).toFun (y, t) ∈ T.positiveTube a := by
  let r := DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar.realHomeomorphIoo
    1 one_pos t
  refine ⟨(y, middleBandIntervalInclusion r), ?_, rfl⟩
  exact (DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar.realHomeomorphIoo_pos_iff
    1 one_pos t).mpr ht

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.middleSphereCollar_mem_negativeTube (a : T.Index) (hopen : IsOpen (T.removedBand a))
    (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
    {t : ℝ} (ht : t < 0) :
    (T.middleSphereCollar a hopen).toFun (y, t) ∈ T.negativeTube a := by
  let r := DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar.realHomeomorphIoo
    1 one_pos t
  refine ⟨(y, middleBandIntervalInclusion r), ?_, rfl⟩
  exact (DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar.realHomeomorphIoo_neg_iff
    1 one_pos t).mpr ht

end TubeSystem

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

noncomputable section

open Set

namespace DifferentialGeometry.Topology.ThreeManifold.TubeSystem
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)
    (hopen : ∀ a, IsOpen (T.removedBand a))

theorem pairwise_disjoint_middleSphereCollar_range :
    Pairwise fun a b => Disjoint (T.middleSphereCollar a (hopen a)).range
      (T.middleSphereCollar b (hopen b)).range := by
  intro a b hab
  rw [T.middleSphereCollar_range, T.middleSphereCollar_range]
  exact (T.disjoint hab).mono (Set.image_subset_range (T.tube a) _)
    (Set.image_subset_range (T.tube b) _)

theorem middleSphereCollar_zero_range (a : T.Index) :
    Set.range (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (T.middleSphereCollar a (hopen a)).toFun (y, 0)) =
      T.middleSphere a := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    dsimp only
    rw [T.middleSphereCollar_zero]
    exact ⟨_, rfl, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.1, ?_⟩
    dsimp only
    rw [T.middleSphereCollar_zero]
    apply congrArg (T.tube a)
    exact Prod.ext rfl (Subtype.ext hz.symm)

theorem puncturedCore_eq_compl_iUnion_middleSphereCollar_zero_range :
    T.puncturedCore =
      (⋃ a, Set.range (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (T.middleSphereCollar a (hopen a)).toFun (y, 0)))ᶜ := by
  simp_rw [T.middleSphereCollar_zero_range]
  rfl

end DifferentialGeometry.Topology.ThreeManifold.TubeSystem

end

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : DifferentialGeometry.Topology.ThreeManifold.TubeSystem M)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.middleSphereCollar_complement (a : T.Index) :
    ((Set.range (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => T.tube a (y, middleLevel)))ᶜ : Set M) = (T.middleSphere a)ᶜ := by
  rw [show (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => T.tube a (y, middleLevel)) =
    (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => T.tube a (middleSphereSlice y)) from rfl,
    T.range_tube_middleSphereSlice]

def _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.middleSphereSides [T2Space M] [LocallyPathConnectedSpace M] [SimplyConnectedSpace M]
    (a : T.Index) (hopen : IsOpen (T.removedBand a)) :
    T.MiddleSphereSides a := by
  let h := T.middleSphereCollar a hopen
  let : ConnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :=
    inferInstanceAs (ConnectedSpace DifferentialGeometry.Topology.SphereTwo)
  let y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 := DifferentialGeometry.Topology.sphereTwoNorth
  refine
    { A := h.positiveSide
      B := h.negativeSide
      isOpen_A := h.isOpen_positiveSide
      isOpen_B := h.isOpen_negativeSide
      disjoint := h.disjoint_negativeSide_positiveSide.symm
      union_eq := ?_
      positiveTube_subset := ?_
      negativeTube_subset := ?_ }
  · rw [Set.union_comm, ← h.complement_eq_negativeSide_union_positiveSide]
    exact T.middleSphereCollar_complement a
  · have hsub : T.positiveTube a ⊆ h.positiveSide ∪ h.negativeSide := by
      rw [Set.union_comm, ← h.complement_eq_negativeSide_union_positiveSide]
      change T.positiveTube a ⊆ ((Set.range (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => T.tube a (y, middleLevel)))ᶜ : Set M)
      rw [T.middleSphereCollar_complement a]
      intro x hx hm
      exact (T.mem_puncturedCore_iff x).mp
        (T.positiveTube_subset_puncturedCore a hx) a hm
    exact (T.isConnected_positiveTube a).isPreconnected.subset_left_of_subset_union
      h.isOpen_positiveSide h.isOpen_negativeSide h.disjoint_negativeSide_positiveSide.symm
      hsub ⟨h.toFun (y, 1), T.middleSphereCollar_mem_positiveTube a hopen y (by norm_num),
        h.toFun_mem_positiveSide_of_pos y (by norm_num)⟩
  · have hsub : T.negativeTube a ⊆ h.positiveSide ∪ h.negativeSide := by
      rw [Set.union_comm, ← h.complement_eq_negativeSide_union_positiveSide]
      change T.negativeTube a ⊆ ((Set.range (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => T.tube a (y, middleLevel)))ᶜ : Set M)
      rw [T.middleSphereCollar_complement a]
      intro x hx hm
      exact (T.mem_puncturedCore_iff x).mp
        (T.negativeTube_subset_puncturedCore a hx) a hm
    exact (T.isConnected_negativeTube a).isPreconnected.subset_right_of_subset_union
      h.isOpen_positiveSide h.isOpen_negativeSide h.disjoint_negativeSide_positiveSide.symm
      hsub ⟨h.toFun (y, -1), T.middleSphereCollar_mem_negativeTube a hopen y (by norm_num),
        h.toFun_mem_negativeSide_of_neg y (by norm_num)⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.middleSphereSeparation_of_isOpen_removedBand
    [T2Space M] [LocallyPathConnectedSpace M] [SimplyConnectedSpace M]
    (hopen : ∀ a, IsOpen (T.removedBand a)) : T.middleSphereSeparation :=
  fun a => ⟨T.middleSphereSides a (hopen a)⟩

end TubeSystem

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

noncomputable section

open Set

namespace DifferentialGeometry.Topology.ThreeManifold.TubeSystem
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
    [LocallyPathConnectedSpace M] [SimplyConnectedSpace M] (T : TubeSystem M)

theorem componentwiseSimplyConnected_of_isOpen_removedBand
    (hopen : ∀ a, IsOpen (T.removedBand a)) :
    T.componentwiseSimplyConnected := by
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have hset : {y : ↥T.puncturedCore | ConnectedComponents.mk y = ConnectedComponents.mk x} =
      connectedComponent x := connectedComponents_preimage_singleton
  change SimplyConnectedSpace {y : ↥T.puncturedCore |
    ConnectedComponents.mk y = ConnectedComponents.mk x}
  rw [hset]
  let y : M := x.1
  have hsc : SimplyConnectedSpace ↥(connectedComponentIn T.puncturedCore y) := by
    let _ : SimplyConnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :=
      DifferentialGeometry.Topology.sphereTwoSimplyConnectedSpace
    have hx : y ∈ T.puncturedCore := x.2
    have heq := T.puncturedCore_eq_compl_iUnion_middleSphereCollar_zero_range hopen
    simp only [T.middleSphereCollar_zero] at heq
    rw [heq] at hx ⊢
    exact DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar.simplyConnectedSpace_connectedComponentIn_compl_iUnion
      (fun a => T.middleSphereCollar a (hopen a))
      (T.pairwise_disjoint_middleSphereCollar_range hopen) hx
  exact (DifferentialGeometry.Topology.simplyConnectedSpace_connectedComponentIn_iff x.2).mp (by simpa [y] using hsc)

end DifferentialGeometry.Topology.ThreeManifold.TubeSystem

end
