module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveAbsorbProof
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveMergeProof
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LensCarrier
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusMappingClassProof
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalPresentation

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

open ElementaryPresentation

private theorem exists_orientedDiffeomorph_sphere_of_twoSolidTori
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (T : TorusPresentation (NoCuts.carrier Q)) (hc : T.components.count = 2)
    (P : ∀ i, SolidTorusPiece T i) (j : Fin T.pairing.count)
    (hp : PrimitiveSlope.delta (torusUnit (T.pairing.matching j) • meridianSlope)
      meridianSlope = 1) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph Q.toClosedOrientedManifold
      standardThreeSphereLift.{u}.toClosedOrientedManifold) := by
  let hT := torusMappingClassLinear_holds
  let D := linearPresentation hT T
  let P' : ∀ i, SolidTorusPiece D i := fun i => linearPiece hT (P i)
  have hD : D.pairing.matching j =
      linearTorusDiffeomorph (torusUnit (T.pairing.matching j)) := rfl
  have hpD : PrimitiveSlope.delta (torusUnit (D.pairing.matching j) • meridianSlope)
      meridianSlope = 1 := by
    rw [hD, torusUnit_linearTorusDiffeomorph]
    exact hp
  exact exists_orientedDiffeomorph_sphere_of_linearTwoSolidTori D hc P' j
    (torusUnit (T.pairing.matching j)) hD hpD

namespace ElementaryPresentation

theorem seifertFactor_of_solidSeam_zero_of_lensCarrier
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (E : ElementaryPresentation (NoCuts.carrier Q)) {j : Fin E.toTorus.pairing.count}
    (hL : E.kind (E.toTorus.leftPiece j) = 1) (hR : E.kind (E.toTorus.rightPiece j) = 1)
    (h0 : E.fillingDistance j true = 0) (h0' : E.fillingDistance j false = 0) :
    SeifertFactor Q := by
  have hc := (E.genusOne_counts_of_solidSides hL hR).1
  have hz : E.fillingDistance j true + E.fillingDistance j false = 0 := by
    rw [h0, h0']
  have hp := E.lensDistance_eq_one_of_zero_fillingDistance j
    (Nat.eq_zero_of_add_eq_zero_right hz)
  obtain ⟨f⟩ := exists_orientedDiffeomorph_sphere_of_twoSolidTori E.toTorus hc
    (E.solidPieces_of_solidSides hL hR) j hp
  exact Or.inl (isStandardFactor_of_orientedDiffeomorph f.symm
    isStandardFactor_standardThreeSphereLift)

end ElementaryPresentation

theorem moveTerminal' : MoveTerminal.{u} := by
  intro Q E hE
  by_cases hNS : ∃ j, E.kind (E.toTorus.leftPiece j) = 1 ∧ E.kind (E.toTorus.rightPiece j) = 1
  · obtain ⟨j, hL, hR⟩ := hNS
    rcases Nat.eq_zero_or_pos (E.fillingDistance j true) with h0 | h1
    · rcases Nat.eq_zero_or_pos (E.fillingDistance j false) with h0' | h1'
      · exact E.seifertFactor_of_solidSeam_zero_of_lensCarrier hL hR h0 h0'
      · exact E.seifertFactor_of_solidSeam_flip hL hR h1'
    · exact E.seifertFactor_of_solidSeam hL hR h1
  · have hNS' : ∀ j, ¬(E.kind (E.toTorus.leftPiece j) = 1 ∧
        E.kind (E.toTorus.rightPiece j) = 1) := fun j h => hNS ⟨j, h⟩
    have hE' := E.isMoveFree_flip E.solidFlip hE
    have hR := E.kind_rightPiece_flip_ne hNS'
    by_cases hS : ∀ c, 0 < (E.flip E.solidFlip).armCount c →
        ∀ k, (E.flip E.solidFlip).toTorus.leftPiece k = c →
          (E.flip E.solidFlip).toTorus.rightPiece k ≠ c
    · exact seifertFactor_of_isMoveFree_of_normal _ hE' hR hS
    · simp only [not_forall, not_not] at hS
      obtain ⟨c, hc, k, hl, hr⟩ := hS
      exact (E.flip E.solidFlip).seifertFactor_of_centre_selfSeam hE' hR hc hl hr

def MoveSplitTerminalRaw : Prop :=
  ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (E : ElementaryPresentation (NoCuts.carrier Q))
    (j : Fin E.toTorus.pairing.count) (b : Bool), E.IsSplitSeam j b →
      ∃ A B : ConnectedClosedOrientedManifold.{u} 3,
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (connectedSum A B).toClosedOrientedManifold Q.toClosedOrientedManifold) ∧
        (Nonempty (TerminalPresentation A) ∨
          ∃ EA : ElementaryPresentation (NoCuts.carrier A), EA.complexity < E.complexity) ∧
        (Nonempty (TerminalPresentation B) ∨
          ∃ EB : ElementaryPresentation (NoCuts.carrier B), EB.complexity < E.complexity)

def TerminalBelow (n : ℕ) (A : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  Nonempty (TerminalPresentation A) ∨
    ∃ E : ElementaryPresentation (NoCuts.carrier A), E.complexity < n

private theorem TerminalBelow.elementaryBelow {n : ℕ} {A : ConnectedClosedOrientedManifold.{u} 3}
    (h : TerminalBelow n A) : ElementaryBelow n A :=
  h.imp (fun ⟨T⟩ => T.factor) id

namespace TerminalPresentation

def ofMoveFree {Q : ConnectedClosedOrientedManifold.{u} 3}
    (E : ElementaryPresentation (NoCuts.carrier Q)) (h : E.IsMoveFree) :
    TerminalPresentation Q where
  raw := E.toRaw
  factor := moveTerminal' Q E h

@[simp]
private theorem ofMoveFree_raw {Q : ConnectedClosedOrientedManifold.{u} 3}
    (E : ElementaryPresentation (NoCuts.carrier Q)) (h : E.IsMoveFree) :
    (ofMoveFree E h).raw = E.toRaw := rfl

end TerminalPresentation

private theorem exists_terminals_of_terminalBelow {n : ℕ}
    (ih : ∀ m < n, ∀ (Q : ConnectedClosedOrientedManifold.{u} 3)
      (E : ElementaryPresentation (NoCuts.carrier Q)), E.complexity = m →
        ∃ L : List (ConnectedClosedOrientedManifold.{u} 3),
          (∀ R ∈ L, Nonempty (TerminalPresentation R)) ∧
          Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
            (finiteConnectedSum L).toClosedOrientedManifold Q.toClosedOrientedManifold))
    {A : ConnectedClosedOrientedManifold.{u} 3} (hA : TerminalBelow n A) :
    ∃ L : List (ConnectedClosedOrientedManifold.{u} 3),
      (∀ R ∈ L, Nonempty (TerminalPresentation R)) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum L).toClosedOrientedManifold A.toClosedOrientedManifold) := by
  rcases hA with hA | ⟨E, hE⟩
  · refine ⟨[A], fun R hR => ?_, ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩
    rw [List.mem_singleton.mp hR]
    exact hA
  · exact ih _ hE A E rfl

private theorem exists_terminals_of_elementary (hM2 : MoveSplitTerminalRaw.{u})
    (Q : ConnectedClosedOrientedManifold.{u} 3) (E : ElementaryPresentation (NoCuts.carrier Q)) :
    ∃ L : List (ConnectedClosedOrientedManifold.{u} 3),
      (∀ R ∈ L, Nonempty (TerminalPresentation R)) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum L).toClosedOrientedManifold Q.toClosedOrientedManifold) := by
  suffices h : ∀ n, ∀ (Q : ConnectedClosedOrientedManifold.{u} 3)
      (E : ElementaryPresentation (NoCuts.carrier Q)), E.complexity = n →
        ∃ L : List (ConnectedClosedOrientedManifold.{u} 3),
          (∀ R ∈ L, Nonempty (TerminalPresentation R)) ∧
          Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
            (finiteConnectedSum L).toClosedOrientedManifold Q.toClosedOrientedManifold) from
    h _ Q E rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q E hn
    subst hn
    by_cases hF : E.IsMoveFree
    · refine ⟨[Q], fun R hR => ?_, ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩
      rw [List.mem_singleton.mp hR]
      exact ⟨TerminalPresentation.ofMoveFree E hF⟩
    have hR : ¬ ∀ j b, ¬ E.IsMergeSeam j b ∧ ¬ E.IsSplitSeam j b ∧ ¬ E.IsAbsorbSeam j b :=
      fun h => hF (E.isMoveFree_iff.2 h)
    simp only [not_forall] at hR
    obtain ⟨j, b, h⟩ := hR
    by_cases h1 : E.IsMergeSeam j b
    · obtain ⟨E', hE'⟩ := moveMerge' torusMappingClassLinear_holds Q E j b h1
      exact ih _ (by omega) Q E' rfl
    by_cases h2 : E.IsSplitSeam j b
    · obtain ⟨A, B, ⟨e⟩, hA, hB⟩ := hM2 Q E j b h2
      obtain ⟨LA, hLA, ⟨eA⟩⟩ := exists_terminals_of_terminalBelow ih hA
      obtain ⟨LB, hLB, ⟨eB⟩⟩ := exists_terminals_of_terminalBelow ih hB
      obtain ⟨f⟩ := DifferentialGeometry.Topology.finiteConnectedSum_append_orientedDiffeomorph LA LB
      obtain ⟨g⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph eA eB
      exact ⟨LA ++ LB, fun R hR => (List.mem_append.mp hR).elim (hLA R) (hLB R),
        ⟨(f.trans g).trans e⟩⟩
    · obtain ⟨E', hE'⟩ := moveAbsorb Q E j b (not_not.1 fun h3 => h ⟨h1, h2, h3⟩)
      exact ih _ (by omega) Q E' rfl

theorem normalize_of_moves_of_elementarizeClosed (hM2 : MoveSplitTerminalRaw.{u})
    (hE : ElementarizeClosed.{u}) (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : RawGraphPresentation (NoCuts.carrier M)) :
    ∃ L : List (ConnectedClosedOrientedManifold.{u} 3),
      (∀ Q ∈ L, Nonempty (TerminalPresentation Q)) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum L).toClosedOrientedManifold M.toClosedOrientedManifold) := by
  obtain ⟨E⟩ := hE M G
  exact exists_terminals_of_elementary hM2 M E

end DifferentialGeometry.Topology.ThreeManifold.Seifert
