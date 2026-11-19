module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildParentReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PuncturedCoreTwoCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RfsTopologyFrontier

@[expose] public section

noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace TubeSystem

variable {M : Type u} [TopologicalSpace M] (T : TubeSystem M)

namespace PuncturedCoreCutChain

def ofSimplyConnectedComponent (c : ConnectedComponents ↥T.core)
    (h : SimplyConnectedSpace ↥(T.puncturedCoreComponent c)) : T.PuncturedCoreCutChain c where
  n := 0
  W := fun _ => T.puncturedCoreComponent c
  L := fun _ => univ
  R := fun _ => univ
  isOpen_L := fun _ => isOpen_univ
  isOpen_R := fun _ => isOpen_univ
  cover := fun _ => by simp
  next := fun _ => Or.inl (by simp)
  simplyConnected_overlap := fun _ => by
    rw [Set.inter_univ, Set.inter_univ]
    exact h
  pathConnected_left := fun _ => by
    rw [Set.inter_univ]
    let _ : SimplyConnectedSpace ↥(T.puncturedCoreComponent c) := h
    infer_instance
  pathConnected_right := fun _ => by
    rw [Set.inter_univ]
    let _ : SimplyConnectedSpace ↥(T.puncturedCoreComponent c) := h
    infer_instance
  terminal := rfl

end PuncturedCoreCutChain

end TubeSystem

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem puncturedCoreCutChainExists_iff_componentwisePuncturedCoreOfParent :
    E.HasPuncturedCoreCutChain ↔ E.ComponentwisePuncturedCoreOfParent :=
  ⟨E.componentwisePuncturedCoreOfParent_of_hasPuncturedCoreCutChain, fun h c hpar =>
    ⟨TubeSystem.PuncturedCoreCutChain.ofSimplyConnectedComponent E.trace.tubes
      (E.childCoreComponent c) (h c hpar), h c hpar⟩⟩

theorem childSimplicityFrontier_iff_childCollaredStarCoverExists_and_puncturedCoreCutChainExists :
    E.ChildSimplicityFrontier ↔ E.childCollaredStarCoverExists ∧ E.HasPuncturedCoreCutChain := by
  constructor
  · rintro ⟨hcover, hsep⟩
    exact ⟨hcover, E.puncturedCoreCutChainExists_iff_componentwisePuncturedCoreOfParent.mpr hsep⟩
  · rintro ⟨hcover, hchain⟩
    exact ⟨hcover, E.puncturedCoreCutChainExists_iff_componentwisePuncturedCoreOfParent.mp hchain⟩

theorem not_nonempty_childCarrierCollaredStarCover_of_not_simplyConnectedSpace
    (c : ConnectedComponents Q.Carrier) (hcore : SimplyConnectedSpace (E.ChildCore c))
    (hcar : ¬ SimplyConnectedSpace (SmoothCutCapTransition.ChildCarrier c)) :
    ¬ Nonempty (E.ChildCarrierCollaredStarCover c) :=
  fun hd => hcar (E.simplyConnectedSpace_childCarrier_of_collaredStarCover c hcore hd.some)

theorem not_nonempty_childCarrierCollaredStarCover_of_capRange_eq_univ
    (c : ConnectedComponents Q.Carrier) {b₁ b₂ : E.ChildCapBoundary c} (hne : b₁ ≠ b₂)
    (huniv : (⋃ b : E.ChildCapBoundary c, Set.range (E.childCap c b)) = Set.univ)
    (hcore : SimplyConnectedSpace (E.ChildCore c)) :
    ¬ Nonempty (E.ChildCarrierCollaredStarCover c) :=
  E.not_nonempty_childCarrierCollaredStarCover_of_not_simplyConnectedSpace c hcore
    (not_simplyConnectedSpace_childCarrier_of_capRange_eq_univ E c hne huniv)

theorem not_nonempty_childCarrierCollaredStarCover_of_componentwisePuncturedCoreOfParent
    (hpc : E.ComponentwisePuncturedCoreOfParent) (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier]
    {b₁ b₂ : E.ChildCapBoundary c} (hne : b₁ ≠ b₂)
    (huniv : (⋃ b : E.ChildCapBoundary c, Set.range (E.childCap c b)) = Set.univ) :
    ¬ Nonempty (E.ChildCarrierCollaredStarCover c) :=
  E.not_nonempty_childCarrierCollaredStarCover_of_capRange_eq_univ c hne huniv
    ((E.simplyConnectedSpace_puncturedCoreComponent_iff_childCore c).mp (hpc c inferInstance))

end SmoothCutCapTransition

end DifferentialGeometry.RicciFlow.Surgery.Topology
