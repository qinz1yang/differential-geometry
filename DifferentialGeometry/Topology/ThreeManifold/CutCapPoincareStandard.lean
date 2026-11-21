module

public import DifferentialGeometry.Topology.ThreeManifold.CutCapCappedPresentationRealization
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardSumClosure
public import DifferentialGeometry.Topology.Manifold.ComponentDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandard
public import DifferentialGeometry.Topology.Manifold.DisjointUnionComponent
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardOriented
public import DifferentialGeometry.Topology.ThreeManifold.CutCapConnectedSumSmooth

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u
variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem isOrientedPoincareStandard_capComponent
    (hnext : ∀ K : ConnectedComponents Q.Carrier,
      isOrientedPoincareStandard (Q.component K).toClosedOrientedManifold)
    (hdiscard : ∀ K : ConnectedComponents E.discarded.Carrier,
      isOrientedPoincareStandard (E.discarded.component K).toClosedOrientedManifold)
    (K : ConnectedComponents E.capped.Carrier) :
    isOrientedPoincareStandard (E.capped.component K).toClosedOrientedManifold := by
  let e : ClosedOrientedManifold.OrientedDiffeomorph E.capped
      (ClosedOrientedManifold.sum Q E.discarded) :=
    ⟨E.presentation, E.presentation_preservesOrientation⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  let F := e.component (ConnectedComponents.mk x)
  apply isOrientedPoincareStandard_of_orientedDiffeomorph F
  have hcomponent : e.val.continuous.connectedComponentsMap (ConnectedComponents.mk x) =
      ConnectedComponents.mk (E.presentation x) := Continuous.connectedComponentsMap_mk _ _
  rw [hcomponent]
  cases hy : E.presentation x with
  | inl q =>
    exact isOrientedPoincareStandard_of_orientedDiffeomorph
      (ClosedOrientedManifold.sumComponentInlOrientedDiffeomorph (X := Q) (Y := E.discarded) q)
      (hnext (ConnectedComponents.mk q))
  | inr d =>
    exact isOrientedPoincareStandard_of_orientedDiffeomorph
      (ClosedOrientedManifold.sumComponentInrOrientedDiffeomorph (X := Q) (Y := E.discarded) d)
      (hdiscard (ConnectedComponents.mk d))

theorem isOrientedPoincareStandard_capComponent_of_poincareControlled
    (hctrl : E.poincareControlled)
    (hnext : ∀ K : ConnectedComponents Q.Carrier,
      isPoincareStandard (Q.component K).Carrier)
    (K : ConnectedComponents E.capped.Carrier) :
    isOrientedPoincareStandard (E.capped.component K).toClosedOrientedManifold :=
  E.isOrientedPoincareStandard_capComponent
    (fun K => poincareStandardOrientationRefinement_holds (Q.component K) (hnext K))
    (fun K => poincareStandardOrientationRefinement_holds (E.discarded.component K) (hctrl K)) K

theorem isOrientedPoincareStandard_capComponent_finiteConnectedSum
    (hnext : ∀ K : ConnectedComponents Q.Carrier,
      isOrientedPoincareStandard (Q.component K).toClosedOrientedManifold)
    (hdiscard : ∀ K : ConnectedComponents E.discarded.Carrier,
      isOrientedPoincareStandard (E.discarded.component K).toClosedOrientedManifold)
    (L : List (ConnectedComponents E.capped.Carrier)) (k : ℕ) :
    isOrientedPoincareStandard
      (finiteConnectedSum (L.map E.capped.component ++
        List.replicate k (sphereTwoTimesCircleLift.ulift.{0, u}))).toClosedOrientedManifold := by
  apply isOrientedPoincareStandardSumClosed_holds
  intro F hF
  rcases List.mem_append.mp hF with hF | hF
  · obtain ⟨K, _, rfl⟩ := List.mem_map.mp hF
    exact E.isOrientedPoincareStandard_capComponent hnext hdiscard K
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hF
    apply isOrientedPoincareStandard_of_standard_factor
    apply isStandardFactor_of_isSphereTwoTimesCircleFactor
    obtain ⟨f, hf⟩ := isSphereTwoTimesCircleFactor_sphereTwoTimesCircleLift
    let U := (ClosedOrientedManifold.uliftOrientedDiffeomorph.{0, u}
      sphereTwoTimesCircleLift.toClosedOrientedManifold).symm
    exact ⟨U.val.trans f, Diffeomorph.preservesOrientation_trans U.property hf⟩

end DifferentialGeometry.Topology.SphericalCutCapTransition

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ClosedOrientedManifold

universe u
variable {M N : ClosedOrientedManifold.{u} 3}

theorem componentwise_isPoincareStandard_iff_of_diffeomorph
    (e : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier) :
    (∀ C : ConnectedComponents M.Carrier, isPoincareStandard (M.component C).Carrier) ↔
      ∀ C : ConnectedComponents N.Carrier, isPoincareStandard (N.component C).Carrier := by
  constructor
  · intro h C
    exact isPoincareStandard_of_diffeomorph (diffeomorphComponent e.symm C) (h _)
  · intro h C
    exact isPoincareStandard_of_diffeomorph (diffeomorphComponent e C) (h _)

end DifferentialGeometry.Topology.ClosedOrientedManifold

noncomputable section

namespace DifferentialGeometry.Topology
universe u
variable {ι : Type u} [Fintype ι] (M : ι → ClosedOrientedManifold.{u} 3)

theorem componentwise_isOrientedPoincareStandard_closedOrientedUnion
    (hM : ∀ i, ∀ C : ConnectedComponents (M i).Carrier,
      isOrientedPoincareStandard ((M i).component C).toClosedOrientedManifold)
    (C : ConnectedComponents (closedOrientedUnion M).Carrier) :
    isOrientedPoincareStandard ((closedOrientedUnion M).component C).toClosedOrientedManifold := by
  obtain ⟨⟨i, x⟩, rfl⟩ := ConnectedComponents.surjective_coe C
  exact isOrientedPoincareStandard_of_orientedDiffeomorph
    (closedOrientedUnionComponent M i x).symm (hM i (ConnectedComponents.mk x))

end DifferentialGeometry.Topology

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u
variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem componentwise_isPoincareStandard_of_poincareControlled
    (hctrl : E.poincareControlled)
    (hnext : ∀ C : ConnectedComponents Q.Carrier, isPoincareStandard (Q.component C).Carrier) :
    ∀ C : ConnectedComponents M.Carrier, isPoincareStandard (M.component C).Carrier := by
  classical
  obtain ⟨W,hW,assign,L,k,hm,hn,hne,⟨D⟩⟩ := E.exists_diffeomorph_finiteConnectedSum_capComponents
  let := hW
  let := Fintype.ofFinite W
  let N := fun w => (finiteConnectedSum ((L w).map E.capped.component ++
    List.replicate (k w) (sphereTwoTimesCircleLift.ulift.{0, u}))).toClosedOrientedManifold
  have hN (w : W) : isOrientedPoincareStandard (N w) :=
    E.isOrientedPoincareStandard_capComponent_finiteConnectedSum
      (fun K => poincareStandardOrientationRefinement_holds (Q.component K) (hnext K))
      (fun K => poincareStandardOrientationRefinement_holds (E.discarded.component K) (hctrl K))
      (L w) (k w)
  have hcomponents : ∀ C : ConnectedComponents (closedOrientedUnion N).Carrier,
      isPoincareStandard ((closedOrientedUnion N).component C).Carrier := by
    intro C
    apply isPoincareStandard_of_isOrientedPoincareStandard
    apply componentwise_isOrientedPoincareStandard_closedOrientedUnion N _ C
    intro w K
    exact isOrientedPoincareStandard_of_orientedDiffeomorph
      ((N w).componentOrientedDiffeomorph K) (hN w)
  exact (ClosedOrientedManifold.componentwise_isPoincareStandard_iff_of_diffeomorph
    (M := M) (N := closedOrientedUnion N) D).mpr hcomponents

end DifferentialGeometry.Topology.SphericalCutCapTransition

namespace DifferentialGeometry.Topology.FiniteCutCapTrace

universe u

theorem componentwise_isPoincareStandard_of_poincareControlled_extinct
    (T : FiniteCutCapTrace.{u}) (hctrl : T.poincareControlled) (hext : T.extinct) :
    ∀ i : Fin (T.eventCount + 1), ∀ C : ConnectedComponents (T.stage i).Carrier,
      isPoincareStandard ((T.stage i).component C).Carrier := by
  have hbase : ∀ C : ConnectedComponents (T.stage (Fin.last T.eventCount)).Carrier,
      isPoincareStandard ((T.stage (Fin.last T.eventCount)).component C).Carrier := by
    have hEmpty : IsEmpty (ConnectedComponents (T.stage (Fin.last T.eventCount)).Carrier) :=
      ConnectedComponents.isEmpty_iff_isEmpty.mpr hext
    intro C
    exact hEmpty.elim C
  refine Fin.reverseInduction (motive := fun j => ∀ C : ConnectedComponents (T.stage j).Carrier,
    isPoincareStandard ((T.stage j).component C).Carrier) hbase ?_
  intro j ih
  exact (T.transition j).componentwise_isPoincareStandard_of_poincareControlled (hctrl j) ih

theorem isPoincareStandard_of_initialIdentification_of_poincareControlled_extinct
    (T : FiniteCutCapTrace.{u}) (hctrl : T.poincareControlled) (hext : T.extinct)
    (M : ClosedOrientedManifold.{u} 3) [ConnectedSpace M.Carrier]
    (Φ : T.InitialIdentification M) : isPoincareStandard M.Carrier := by
  have hcomp := T.componentwise_isPoincareStandard_of_poincareControlled_extinct hctrl hext 0
  have : ConnectedSpace (T.stage 0).Carrier :=
    Φ.val.toHomeomorph.connectedSpace_iff.mp inferInstance
  let C := ConnectedComponents.mk (Φ.val (Classical.choice (inferInstance : Nonempty M.Carrier)))
  exact isPoincareStandard_of_diffeomorph Φ.val
    ((T.stage 0).isPoincareStandard_of_component C (hcomp C))

end DifferentialGeometry.Topology.FiniteCutCapTrace
