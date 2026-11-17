module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitSphere
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Expansion
public import DifferentialGeometry.Topology.Combinatorics.IncidenceGraph

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Combinatorics

universe u v w

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization

local macro "OIso " A:term:max ppSpace B:term:max : term =>
  `(Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
    (ConnectedClosedOrientedManifold.toClosedOrientedManifold $A)
    (ConnectedClosedOrientedManifold.toClosedOrientedManifold $B)))

section Transition

variable {M : ConnectedClosedOrientedManifold.{u} 3} {Q : ClosedOrientedManifold.{u} 3}
  (X : SphericalCutCapTransition M.toClosedOrientedManifold Q)

def cutCapEnds (a : X.tubes.Index) : Sym2 (ConnectedComponents X.capped.Carrier) :=
  s(X.cutCapVertex a false, X.cutCapVertex a true)

def cutCapCycleRank : ℕ := cycleRank (ConnectedComponents X.capped.Carrier) X.tubes.Index

theorem cutCapGraph_connected_of_subsingleton [Subsingleton X.tubes.Index] (a : X.tubes.Index) :
    (incidenceGraph (cutCapEnds X)).Connected := by
  have hr : ∀ K, (incidenceGraph (cutCapEnds X)).Reachable (X.cutCapVertex a false) K := by
    intro K
    rcases DifferentialGeometry.Topology.ThreeManifold.eq_cutCapVertex_of_subsingleton X a K with rfl | rfl
    · exact _root_.SimpleGraph.Reachable.refl _
    · by_cases h : X.cutCapVertex a false = X.cutCapVertex a true
      · rw [h]
      · refine _root_.SimpleGraph.Adj.reachable ?_
        rw [incidenceGraph, _root_.SimpleGraph.fromRel_adj]
        exact ⟨h, Or.inl ⟨a, rfl⟩⟩
  have : Nonempty (ConnectedComponents X.capped.Carrier) := ⟨X.cutCapVertex a false⟩
  exact ⟨fun K L => (hr K).symm.trans (hr L)⟩

private theorem card_index_eq_one [Subsingleton X.tubes.Index] (a : X.tubes.Index) :
    Nat.card X.tubes.Index = 1 := by
  have : Unique X.tubes.Index := uniqueOfSubsingleton a
  exact Nat.card_unique

theorem cutCapCycleRank_of_ne [Subsingleton X.tubes.Index] (a : X.tubes.Index)
    (h : X.cutCapVertex a false ≠ X.cutCapVertex a true) : cutCapCycleRank X = 0 := by
  have hV : Nat.card (ConnectedComponents X.capped.Carrier) = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨X.cutCapVertex a false, X.cutCapVertex a true, h, ?_⟩
    ext K
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact DifferentialGeometry.Topology.ThreeManifold.eq_cutCapVertex_of_subsingleton X a K
  rw [cutCapCycleRank, cycleRank, hV, card_index_eq_one X a]

theorem cutCapCycleRank_of_eq [Subsingleton X.tubes.Index] (a : X.tubes.Index)
    (h : X.cutCapVertex a false = X.cutCapVertex a true) : cutCapCycleRank X = 1 := by
  have hV : Nat.card (ConnectedComponents X.capped.Carrier) = 1 := by
    have : Unique (ConnectedComponents X.capped.Carrier) :=
      ⟨⟨X.cutCapVertex a false⟩, fun K => by
        rcases DifferentialGeometry.Topology.ThreeManifold.eq_cutCapVertex_of_subsingleton X a K with rfl | rfl
        · rfl
        · exact h.symm⟩
    exact Nat.card_unique
  rw [cutCapCycleRank, cycleRank, hV, card_index_eq_one X a]

theorem exists_singleTubeExpansion {S : Type v}
    (carrier : S → ConnectedClosedOrientedManifold.{u} 3)
    (Y : ConnectedClosedOrientedManifold.{u} 3) (prot : S → Type u) (pred : ∀ s, prot s → Prop)
    (G : S → Prop) (s : S) [Subsingleton X.tubes.Index] (a : X.tubes.Index)
    (stageOf : ConnectedComponents X.capped.Carrier → S)
    (hcarrier : ∀ c, OIso (X.capped.component c) (carrier (stageOf c)))
    (hG : ∀ c, G (stageOf c))
    (hsep : X.cutCapVertex a false ≠ X.cutCapVertex a true →
      OIso (connectedSum (X.capped.component (X.cutCapVertex a false))
        (X.capped.component (X.cutCapVertex a true))) M)
    (hloop : X.cutCapVertex a false = X.cutCapVertex a true →
      OIso (connectedSum (X.capped.component (X.cutCapVertex a false)) Y) M)
    (hs : OIso M (carrier s))
    (seam : prot s ≃ Σ c, prot (stageOf c))
    (hseam : ∀ p, pred s p ↔ pred (stageOf (seam p).1) (seam p).2) :
    ∃ E : Expansion carrier Y prot pred G s, E.count = cutCapCycleRank X := by
  have tr : ∀ {A B C : ConnectedClosedOrientedManifold.{u} 3}, OIso A B → OIso B C → OIso A C :=
    fun h₁ h₂ => h₁.elim fun f => h₂.elim fun g => ⟨f.trans g⟩
  have cs : ∀ {A A' B B' : ConnectedClosedOrientedManifold.{u} 3}, OIso A A' → OIso B B' →
      OIso (connectedSum A B) (connectedSum A' B') :=
    fun h₁ h₂ => h₁.elim fun f => h₂.elim fun g =>
      nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph f g
  have hc : ∀ c, OIso (carrier (stageOf c)) (X.capped.component c) :=
    fun c => (hcarrier c).elim fun f => ⟨f.symm⟩
  by_cases h : X.cutCapVertex a false = X.cutCapVertex a true
  · refine ⟨
      { Index := ConnectedComponents X.capped.Carrier
        stage := stageOf
        enum := [X.cutCapVertex a false]
        nodup := List.nodup_singleton _
        complete := fun K => ?_
        count := 1
        good := hG
        reconstruction := ?_
        seam := seam
        seam_pred := hseam }, (cutCapCycleRank_of_eq X a h).symm⟩
    · rcases DifferentialGeometry.Topology.ThreeManifold.eq_cutCapVertex_of_subsingleton X a K with rfl | rfl
      · exact List.mem_singleton_self _
      · rw [← h]
        exact List.mem_singleton_self _
    · exact tr (tr (cs (hc _) ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩) (hloop h)) hs
  · refine ⟨
      { Index := ConnectedComponents X.capped.Carrier
        stage := stageOf
        enum := [X.cutCapVertex a false, X.cutCapVertex a true]
        nodup := List.nodup_cons.mpr ⟨by simpa using h, List.nodup_singleton _⟩
        complete := fun K => ?_
        count := 0
        good := hG
        reconstruction := ?_
        seam := seam
        seam_pred := hseam }, (cutCapCycleRank_of_ne X a h).symm⟩
    · rcases DifferentialGeometry.Topology.ThreeManifold.eq_cutCapVertex_of_subsingleton X a K with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · exact tr (tr (cs (hc _) (hc _)) (hsep h)) hs

end Transition

end DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization
