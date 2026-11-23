module

public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandard
import all DifferentialGeometry.Topology.ThreeManifold.StandardFactors
public import Mathlib.Topology.Homeomorph.Lemmas
public import DifferentialGeometry.Topology.Connected.Sum
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscarded
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

def poincareStandardSumClosed : Prop :=
  ∀ L : List (ConnectedClosedOrientedManifold.{u} 3),
    (∀ F ∈ L, isPoincareStandard F.Carrier) → isPoincareStandard (finiteConnectedSum L).Carrier

def isSphereTwoTimesCircleFactor (F : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∃ f : F.Carrier ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle,
    f.preservesOrientation F.orientation sphereTwoTimesCircleOrientation

theorem isStandardFactor_of_isSphereTwoTimesCircleFactor
    {F : ConnectedClosedOrientedManifold.{u} 3} (h : isSphereTwoTimesCircleFactor F) :
    isStandardFactor F :=
  Or.inr h

theorem isSphereTwoTimesCircleFactor_of_orientedDiffeomorph
    {F F' : ConnectedClosedOrientedManifold.{u} 3}
    (h : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      F'.toClosedOrientedManifold F.toClosedOrientedManifold))
    (hF : isSphereTwoTimesCircleFactor F) : isSphereTwoTimesCircleFactor F' := by
  obtain ⟨g⟩ := h
  obtain ⟨f, hf⟩ := hF
  exact ⟨g.1.trans f, Diffeomorph.preservesOrientation_trans g.2 hf⟩

theorem isSphereTwoTimesCircleFactor_iff_of_orientedDiffeomorph
    {F F' : ConnectedClosedOrientedManifold.{u} 3}
    (h : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      F'.toClosedOrientedManifold F.toClosedOrientedManifold)) :
    isSphereTwoTimesCircleFactor F ↔ isSphereTwoTimesCircleFactor F' :=
  ⟨isSphereTwoTimesCircleFactor_of_orientedDiffeomorph h,
    isSphereTwoTimesCircleFactor_of_orientedDiffeomorph
      (h.map ClosedOrientedManifold.OrientedDiffeomorph.symm)⟩

namespace ClosedOrientedManifold

variable (M : ClosedOrientedManifold.{u} 3) [ConnectedSpace M.Carrier]

theorem isPoincareStandard_of_component (C : ConnectedComponents M.Carrier)
    (h : isPoincareStandard (M.component C).Carrier) : isPoincareStandard M.Carrier :=
  isPoincareStandard_of_diffeomorph (componentDiffeomorph M C) h

end ClosedOrientedManifold

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

def cutIndices (C : ConnectedComponents M.Carrier) : Finset E.tubes.Index := by
  classical
  exact Finset.univ.filter fun a =>
    ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Icc (-2 : ℝ) 2,
      (E.tubes.tube a) z ∈ ClosedOrientedManifold.componentSet M C

local instance instLocallyConnectedQ : LocallyConnectedSpace Q.Carrier :=
  ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _

local instance instLocallyConnectedDiscarded : LocallyConnectedSpace E.discarded.Carrier :=
  ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _

local instance instLocallyConnectedCapped : LocallyConnectedSpace E.capped.Carrier :=
  ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _

def outgoingFactor : (Q.Carrier ⊕ E.discarded.Carrier) →
    ConnectedClosedOrientedManifold.{u} 3
  | Sum.inl q => Q.component (ConnectedComponents.mk q)
  | Sum.inr d => E.discarded.component (ConnectedComponents.mk d)

def associatedFactor (x : E.tubes.core) : ConnectedClosedOrientedManifold.{u} 3 :=
  E.outgoingFactor (E.presentation (E.capping.coreInclusion x))

theorem associatedFactor_eq_of_presentation_eq_inl (x : E.tubes.core) (q : Q.Carrier)
    (h : E.presentation (E.capping.coreInclusion x) = Sum.inl q) :
    E.associatedFactor x = Q.component (ConnectedComponents.mk q) := by
  rw [associatedFactor, h]
  rfl

theorem associatedFactor_eq_of_presentation_eq_inr (x : E.tubes.core) (d : E.discarded.Carrier)
    (h : E.presentation (E.capping.coreInclusion x) = Sum.inr d) :
    E.associatedFactor x = E.discarded.component (ConnectedComponents.mk d) := by
  rw [associatedFactor, h]
  rfl

theorem associatedFactor_eq_of_mk_coreInclusion_eq (x x' : E.tubes.core)
    (h : ConnectedComponents.mk (E.capping.coreInclusion x) =
      ConnectedComponents.mk (E.capping.coreInclusion x')) :
    E.associatedFactor x = E.associatedFactor x' := by
  have hpres : ConnectedComponents.mk (E.presentation (E.capping.coreInclusion x)) =
      ConnectedComponents.mk (E.presentation (E.capping.coreInclusion x')) := by
    simpa only [Continuous.connectedComponentsMap_mk] using
      congrArg E.presentation.continuous.connectedComponentsMap h
  rcases hx : E.presentation (E.capping.coreInclusion x) with q | d
  · rcases hx' : E.presentation (E.capping.coreInclusion x') with q' | d'
    · rw [E.associatedFactor_eq_of_presentation_eq_inl x q hx,
        E.associatedFactor_eq_of_presentation_eq_inl x' q' hx']
      refine congrArg Q.component ?_
      have hsum : ConnectedComponents.mk (Sum.inl q : Q.Carrier ⊕ E.discarded.Carrier) =
          ConnectedComponents.mk (Sum.inl q') := by rw [← hx, ← hx']; exact hpres
      let retr : Q.Carrier ⊕ E.discarded.Carrier → Q.Carrier := Sum.elim id fun _ => q
      have hcont : Continuous retr := continuous_sum_dom.2 ⟨continuous_id, continuous_const⟩
      simpa [retr] using congrArg hcont.connectedComponentsMap hsum
    · exfalso
      have hsum : ConnectedComponents.mk (Sum.inl q : Q.Carrier ⊕ E.discarded.Carrier) =
          ConnectedComponents.mk (Sum.inr d') := by rw [← hx, ← hx']; exact hpres
      have hmem : (Sum.inr d' : Q.Carrier ⊕ E.discarded.Carrier) ∈
          connectedComponent (Sum.inl q) := ConnectedComponents.coe_eq_coe'.mp hsum.symm
      have hsub := isPreconnected_connectedComponent.subset_isClopen
        (isClopen_range_inl (X := Q.Carrier) (Y := E.discarded.Carrier))
        ⟨Sum.inl q, mem_connectedComponent, ⟨q, rfl⟩⟩
      obtain ⟨y, hy⟩ := hsub hmem
      exact Sum.inl_ne_inr hy
  · rcases hx' : E.presentation (E.capping.coreInclusion x') with q' | d'
    · exfalso
      have hsum : ConnectedComponents.mk (Sum.inr d : Q.Carrier ⊕ E.discarded.Carrier) =
          ConnectedComponents.mk (Sum.inl q') := by rw [← hx, ← hx']; exact hpres
      have hmem : (Sum.inl q' : Q.Carrier ⊕ E.discarded.Carrier) ∈
          connectedComponent (Sum.inr d) := ConnectedComponents.coe_eq_coe'.mp hsum.symm
      have hsub := isPreconnected_connectedComponent.subset_isClopen
        (isClopen_range_inr (X := Q.Carrier) (Y := E.discarded.Carrier))
        ⟨Sum.inr d, mem_connectedComponent, ⟨d, rfl⟩⟩
      obtain ⟨y, hy⟩ := hsub hmem
      exact Sum.inr_ne_inl hy
    · rw [E.associatedFactor_eq_of_presentation_eq_inr x d hx,
        E.associatedFactor_eq_of_presentation_eq_inr x' d' hx']
      refine congrArg E.discarded.component ?_
      have hsum : ConnectedComponents.mk (Sum.inr d : Q.Carrier ⊕ E.discarded.Carrier) =
          ConnectedComponents.mk (Sum.inr d') := by rw [← hx, ← hx']; exact hpres
      let retr : Q.Carrier ⊕ E.discarded.Carrier → E.discarded.Carrier :=
        Sum.elim (fun _ => d) id
      have hcont : Continuous retr := continuous_sum_dom.2 ⟨continuous_const, continuous_id⟩
      simpa [retr] using congrArg hcont.connectedComponentsMap hsum

def associatedFactors (C : ConnectedComponents M.Carrier) :
    Set (ConnectedClosedOrientedManifold.{u} 3) :=
  {N | ∃ x : E.tubes.core, ConnectedComponents.mk x.1 = C ∧ E.associatedFactor x = N}

def cappedCutComponents (C : ConnectedComponents M.Carrier) :
    Set (ConnectedComponents E.capped.Carrier) :=
  {D | ∃ x : E.tubes.core, ConnectedComponents.mk x.1 = C ∧
    ConnectedComponents.mk (E.capping.coreInclusion x) = D}

noncomputable def cappedFactor (C : ConnectedComponents M.Carrier)
    (D : E.cappedCutComponents C) : ConnectedClosedOrientedManifold.{u} 3 :=
  E.associatedFactor (Classical.choose D.2)

theorem cappedFactor_eq_of_mem (C : ConnectedComponents M.Carrier)
    (D : E.cappedCutComponents C) (x : E.tubes.core)
    (h : ConnectedComponents.mk (E.capping.coreInclusion x) = D.1) :
    E.cappedFactor C D = E.associatedFactor x :=
  E.associatedFactor_eq_of_mk_coreInclusion_eq (Classical.choose D.2) x
    ((Classical.choose_spec D.2).2.trans h.symm)

theorem associatedFactors_eq_range_cappedFactor (C : ConnectedComponents M.Carrier) :
    E.associatedFactors C = Set.range (E.cappedFactor C) := by
  ext N
  constructor
  · rintro ⟨x, hxC, rfl⟩
    exact ⟨⟨ConnectedComponents.mk (E.capping.coreInclusion x), x, hxC, rfl⟩,
      (E.cappedFactor_eq_of_mem C _ x rfl).trans rfl⟩
  · rintro ⟨D, rfl⟩
    exact ⟨Classical.choose D.2, (Classical.choose_spec D.2).1, rfl⟩

def CompleteEnumeration (C : ConnectedComponents M.Carrier)
    (L : List (ConnectedClosedOrientedManifold.{u} 3)) : Prop :=
  L.Nodup ∧ (∀ F ∈ L, F ∈ E.associatedFactors C) ∧
    (∀ F ∈ E.associatedFactors C, F ∈ L)

def localReconstruction : Prop :=
  ∀ (C : ConnectedComponents M.Carrier)
    (L : List (ConnectedClosedOrientedManifold.{u} 3)),
    E.CompleteEnumeration C L →
      ∃ (b : ℕ) (K : List (ConnectedClosedOrientedManifold.{u} 3)),
        K.length = b ∧
        (∀ F ∈ K, isSphereTwoTimesCircleFactor F) ∧
        b + L.length = (E.cutIndices C).card + 1 ∧
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (M.component C).toClosedOrientedManifold
          (finiteConnectedSum (L ++ K)).toClosedOrientedManifold)

theorem associatedFactors_finite (C : ConnectedComponents M.Carrier) :
    (E.associatedFactors C).Finite := by
  classical
  refine (Set.finite_range fun s : ConnectedComponents Q.Carrier ⊕
      ConnectedComponents E.discarded.Carrier =>
      match s with
      | Sum.inl c => Q.component c
      | Sum.inr c => E.discarded.component c).subset ?_
  rintro N ⟨x, -, rfl⟩
  cases h : E.presentation (E.capping.coreInclusion x) with
  | inl q => exact ⟨Sum.inl (ConnectedComponents.mk q), by
      rw [associatedFactor, h]; rfl⟩
  | inr d => exact ⟨Sum.inr (ConnectedComponents.mk d), by
      rw [associatedFactor, h]; rfl⟩

theorem exists_completeEnumeration (C : ConnectedComponents M.Carrier) :
    ∃ L : List (ConnectedClosedOrientedManifold.{u} 3), E.CompleteEnumeration C L := by
  classical
  obtain ⟨s, hs⟩ := (E.associatedFactors_finite C).exists_finset
  exact ⟨s.toList, s.nodup_toList, fun F hF => (hs F).mp (Finset.mem_toList.mp hF),
    fun F hF => Finset.mem_toList.mpr ((hs F).mpr hF)⟩

theorem componentwise_isPoincareStandard (h : E.localReconstruction)
    (hctrl : E.poincareControlled)
    (hnext : ∀ C : ConnectedComponents Q.Carrier, isPoincareStandard (Q.component C).Carrier)
    (hsum : poincareStandardSumClosed.{u}) :
    ∀ C : ConnectedComponents M.Carrier, isPoincareStandard (M.component C).Carrier := by
  intro C
  obtain ⟨L, hL⟩ := E.exists_completeEnumeration C
  obtain ⟨b, K, hKlen, hKfac, -, ⟨ρ⟩⟩ := h C L hL
  refine isPoincareStandard_of_diffeomorph ρ.1 (hsum (L ++ K) ?_)
  intro F hF
  rcases List.mem_append.mp hF with hF | hF
  · obtain ⟨x, -, rfl⟩ := hL.2.1 F hF
    rcases hx : E.presentation (E.capping.coreInclusion x) with q | d
    · rw [E.associatedFactor_eq_of_presentation_eq_inl x q hx]
      exact hnext (ConnectedComponents.mk q)
    · rw [E.associatedFactor_eq_of_presentation_eq_inr x d hx]
      exact hctrl (ConnectedComponents.mk d)
  · exact isPoincareStandard_of_standard_factor F
      (isStandardFactor_of_isSphereTwoTimesCircleFactor (hKfac F hF))

end SphericalCutCapTransition

namespace FiniteCutCapTrace

variable (T : FiniteCutCapTrace.{u})

theorem componentwise_isPoincareStandard
    (h : ∀ i : Fin T.eventCount, (T.transition i).localReconstruction)
    (hctrl : T.poincareControlled) (hext : T.extinct) (hsum : poincareStandardSumClosed.{u}) :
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
  exact (T.transition j).componentwise_isPoincareStandard (h j) (hctrl j) ih hsum

theorem isPoincareStandard_of_initialIdentification
    (h : ∀ i : Fin T.eventCount, (T.transition i).localReconstruction)
    (hctrl : T.poincareControlled) (hext : T.extinct) (hsum : poincareStandardSumClosed.{u})
    (M : ClosedOrientedManifold.{u} 3) [ConnectedSpace M.Carrier]
    (Φ : T.InitialIdentification M) : isPoincareStandard M.Carrier := by
  have hcomp := T.componentwise_isPoincareStandard h hctrl hext hsum 0
  have : ConnectedSpace (T.stage 0).Carrier :=
    Φ.1.toHomeomorph.connectedSpace_iff.mp inferInstance
  let C : ConnectedComponents (T.stage 0).Carrier :=
    ConnectedComponents.mk (Φ.1 (Classical.choice inferInstance))
  exact isPoincareStandard_of_diffeomorph Φ.1
    ((T.stage 0).isPoincareStandard_of_component C (hcomp C))

end FiniteCutCapTrace

end DifferentialGeometry.Topology

section

noncomputable section

open Set Function

namespace DifferentialGeometry.Topology

universe u

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

private local instance (M : ClosedOrientedManifold.{u} 3) : LocallyConnectedSpace M.Carrier :=
  ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.Carrier

local instance instChartedSpaceCutCapWithoutCuts : ChartedSpace (EuclideanHalfSpace 3) E.tubes.core := E.capping.coreCharts

noncomputable def sourceHomeomorphOfIsEmptyIndex [IsEmpty E.tubes.Index] :
    M.Carrier ≃ₜ Q.Carrier ⊕ E.discarded.Carrier :=
  ((Homeomorph.setCongr E.tubes.core_eq_univ_of_isEmpty_index).trans
    (Homeomorph.Set.univ M.Carrier)).symm.trans
    ((E.capping.core_embedding.isEmbedding.toHomeomorphOfSurjective
      (range_eq_univ.mp E.range_coreInclusion_eq_univ_of_isEmpty_index)).trans
        E.presentation.toHomeomorph)

@[simp]
theorem sourceHomeomorphOfIsEmptyIndex_apply [IsEmpty E.tubes.Index]
    (x : E.tubes.core) :
    E.sourceHomeomorphOfIsEmptyIndex x.val = E.presentation (E.capping.coreInclusion x) := rfl

@[simp]
theorem sourceHomeomorphOfIsEmptyIndex_symm_apply_presentation_coreInclusion
    [IsEmpty E.tubes.Index] (x : E.tubes.core) :
    E.sourceHomeomorphOfIsEmptyIndex.symm (E.presentation (E.capping.coreInclusion x)) = x.val :=
  E.sourceHomeomorphOfIsEmptyIndex.symm_apply_apply x.val

theorem mem_retainedCore_iff_sourceHomeomorphOfIsEmptyIndex_mem_range_inl
    [IsEmpty E.tubes.Index] (x : E.tubes.core) :
    x ∈ E.retainedCore ↔ E.sourceHomeomorphOfIsEmptyIndex x.val ∈
      range (Sum.inl : Q.Carrier → Q.Carrier ⊕ E.discarded.Carrier) := by
  simp only [sourceHomeomorphOfIsEmptyIndex_apply, retainedCore, mem_ofPred_eq, mem_range]
  exact exists_congr fun _ => eq_comm

private def componentEquivOfIsEmptyIndex [IsEmpty E.tubes.Index] :
    ConnectedComponents M.Carrier ≃
      ConnectedComponents Q.Carrier ⊕ ConnectedComponents E.discarded.Carrier :=
  (E.sourceHomeomorphOfIsEmptyIndex.isQuotientMap.isCoinducing.connectedComponentsHomeomorph
    (fun y => by
      have h : E.sourceHomeomorphOfIsEmptyIndex ⁻¹' {y} =
          {E.sourceHomeomorphOfIsEmptyIndex.symm y} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hx
          rw [← hx, Homeomorph.symm_apply_apply]
        · intro hx
          rw [hx, Homeomorph.apply_symm_apply]
      rw [h]
      exact isConnected_singleton)).toEquiv.trans
    ConnectedComponents.sumEquiv

theorem card_connectedComponents_output_add_discarded_eq_of_isEmpty_index
    [IsEmpty E.tubes.Index] :
    Nat.card (ConnectedComponents Q.Carrier) + Nat.card (ConnectedComponents E.discarded.Carrier) =
      Nat.card (ConnectedComponents M.Carrier) := by
  let e := E.componentEquivOfIsEmptyIndex
  rw [← Nat.card_sum, Nat.card_congr e]

theorem card_connectedComponents_output_lt_of_isEmpty_index
    [IsEmpty E.tubes.Index] :
    Nat.card (ConnectedComponents Q.Carrier) < Nat.card (ConnectedComponents M.Carrier) := by
  have hD : Nonempty E.discarded.Carrier :=
    E.nontrivial.resolve_left (not_nonempty_iff.mpr inferInstance)
  let _ := hD
  have hpos := Nat.card_pos (α := ConnectedComponents E.discarded.Carrier)
  have heq := E.card_connectedComponents_output_add_discarded_eq_of_isEmpty_index
  omega

theorem isEmpty_output_of_preconnected_of_isEmpty_index
    [IsEmpty E.tubes.Index] [PreconnectedSpace M.Carrier] : IsEmpty Q.Carrier := by
  let e := E.componentEquivOfIsEmptyIndex
  let _ := Equiv.subsingleton e.symm
  have hD : Nonempty E.discarded.Carrier :=
    E.nontrivial.resolve_left (not_nonempty_iff.mpr inferInstance)
  obtain ⟨d⟩ := hD
  refine ⟨fun q => ?_⟩
  have h : (Sum.inl (ConnectedComponents.mk q) :
      ConnectedComponents Q.Carrier ⊕ ConnectedComponents E.discarded.Carrier) =
      Sum.inr (ConnectedComponents.mk d) :=
    Subsingleton.elim _ _
  exact Sum.inl_ne_inr h

end SphericalCutCapTransition

end DifferentialGeometry.Topology

end

end
