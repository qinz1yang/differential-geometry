module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Elementary
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Interfaces

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace ElementaryPresentation

variable {W : CompactCarrier.{u}}

def complexity (E : ElementaryPresentation W) : ℕ := E.toTorus.pairing.count

def seamPiece (E : ElementaryPresentation W) (j : Fin E.toTorus.pairing.count) :
    Bool → Fin E.toTorus.components.count
  | true => E.toTorus.leftPiece j
  | false => E.toTorus.rightPiece j

def hostPiece (E : ElementaryPresentation W) (j : Fin E.toTorus.pairing.count) (b : Bool) :
    Fin E.toTorus.components.count :=
  E.seamPiece j !b

def fillingDistance (E : ElementaryPresentation W) (j : Fin E.toTorus.pairing.count) : Bool → ℕ
  | true =>
    DehnFilling.PrimitiveSlope.delta (torusUnit (E.toTorus.pairing.matching j) • meridianSlope) fiberSlope
  | false =>
    DehnFilling.PrimitiveSlope.delta (torusUnit (E.toTorus.pairing.matching j) • fiberSlope) meridianSlope

theorem fillingDistance_false (E : ElementaryPresentation W) (j : Fin E.toTorus.pairing.count) :
    E.fillingDistance j false = DehnFilling.PrimitiveSlope.delta
      ((torusUnit (E.toTorus.pairing.matching j))⁻¹ • meridianSlope) fiberSlope := by
  rw [DehnFilling.PrimitiveSlope.delta_comm,
    ← DehnFilling.PrimitiveSlope.delta_smul (torusUnit (E.toTorus.pairing.matching j)), smul_inv_smul]
  rfl

def IsMergeSeam (E : ElementaryPresentation W) (j : Fin E.toTorus.pairing.count) (b : Bool) :
    Prop :=
  E.kind (E.seamPiece j b) = 1 ∧ 2 ≤ E.kind (E.hostPiece j b) ∧ E.fillingDistance j b = 1

def IsSplitSeam (E : ElementaryPresentation W) (j : Fin E.toTorus.pairing.count) (b : Bool) :
    Prop :=
  E.kind (E.seamPiece j b) = 1 ∧ E.kind (E.hostPiece j b) = 3 ∧ E.fillingDistance j b = 0

def IsAbsorbSeam (E : ElementaryPresentation W) (j : Fin E.toTorus.pairing.count) (b : Bool) :
    Prop :=
  E.kind (E.seamPiece j b) = 1 ∧ E.kind (E.hostPiece j b) = 2

def IsMoveFree (E : ElementaryPresentation W) : Prop :=
  ∀ j b, E.kind (E.seamPiece j b) = 1 →
    E.kind (E.hostPiece j b) = 1 ∨ (E.kind (E.hostPiece j b) = 3 ∧ 2 ≤ E.fillingDistance j b)

theorem kind_eq_one_or_two_or_three (E : ElementaryPresentation W)
    (i : Fin E.toTorus.components.count) : E.kind i = 1 ∨ E.kind i = 2 ∨ E.kind i = 3 := by
  simpa using E.kind_mem i

theorem isMoveFree_iff (E : ElementaryPresentation W) :
    E.IsMoveFree ↔ ∀ j b, ¬ E.IsMergeSeam j b ∧ ¬ E.IsSplitSeam j b ∧ ¬ E.IsAbsorbSeam j b := by
  constructor
  · intro h j b
    refine ⟨fun ⟨hs, hk, hd⟩ => ?_, fun ⟨hs, hk, hd⟩ => ?_, fun ⟨hs, hk⟩ => ?_⟩
    · rcases h j b hs with h1 | ⟨-, h2⟩ <;> omega
    · rcases h j b hs with h1 | ⟨-, h2⟩ <;> omega
    · rcases h j b hs with h1 | ⟨h1, -⟩ <;> omega
  · intro h j b hs
    obtain ⟨hM, hS, hA⟩ := h j b
    rcases E.kind_eq_one_or_two_or_three (E.hostPiece j b) with hk | hk | hk
    · exact Or.inl hk
    · exact absurd ⟨hs, hk⟩ hA
    · refine Or.inr ⟨hk, ?_⟩
      by_contra hd
      rcases Nat.lt_or_ge (E.fillingDistance j b) 1 with h0 | h1
      · exact hS ⟨hs, hk, by omega⟩
      · exact hM ⟨hs, by omega, by omega⟩

end ElementaryPresentation

open ElementaryPresentation

def ElementaryBelow (n : ℕ) (A : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  SeifertFactor A ∨ ∃ E : ElementaryPresentation (Geometrization.carrier A), E.complexity < n

namespace ElementaryPresentation

variable {Q : ConnectedClosedOrientedManifold.{u} 3}

def IsTerminalElementary (E : ElementaryPresentation (Geometrization.carrier Q)) : Prop :=
  E.IsMoveFree ∧ SeifertFactor Q

def Shrinks (E : ElementaryPresentation (Geometrization.carrier Q)) : Prop :=
  ∃ E' : ElementaryPresentation (Geometrization.carrier Q), E'.complexity < E.complexity

def SplitsBelow (E : ElementaryPresentation (Geometrization.carrier Q)) : Prop :=
  ∃ A B : ConnectedClosedOrientedManifold.{u} 3,
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum A B).toClosedOrientedManifold Q.toClosedOrientedManifold) ∧
    ElementaryBelow E.complexity A ∧ ElementaryBelow E.complexity B

end ElementaryPresentation

def MoveMerge : Prop :=
  ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (E : ElementaryPresentation (Geometrization.carrier Q))
    (j : Fin E.toTorus.pairing.count) (b : Bool), E.IsMergeSeam j b →
      ∃ E' : ElementaryPresentation (Geometrization.carrier Q), E'.complexity + 1 = E.complexity

def MoveSplit : Prop :=
  ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (E : ElementaryPresentation (Geometrization.carrier Q))
    (j : Fin E.toTorus.pairing.count) (b : Bool), E.IsSplitSeam j b → E.SplitsBelow

def MoveAbsorb : Prop :=
  ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (E : ElementaryPresentation (Geometrization.carrier Q))
    (j : Fin E.toTorus.pairing.count) (b : Bool), E.IsAbsorbSeam j b →
      ∃ E' : ElementaryPresentation (Geometrization.carrier Q), E'.complexity + 1 = E.complexity

def MoveTerminal : Prop :=
  ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (E : ElementaryPresentation (Geometrization.carrier Q)),
    E.IsMoveFree → SeifertFactor Q

def Progress : Prop :=
  ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (E : ElementaryPresentation (Geometrization.carrier Q)),
    ¬ E.IsTerminalElementary → E.Shrinks ∨ E.SplitsBelow

theorem progress_of_moves (hM : MoveMerge.{u}) (hS : MoveSplit.{u}) (hA : MoveAbsorb.{u})
    (hT : MoveTerminal.{u}) : Progress.{u} := by
  intro Q E hE
  have hR : ¬ ∀ j b, ¬ E.IsMergeSeam j b ∧ ¬ E.IsSplitSeam j b ∧ ¬ E.IsAbsorbSeam j b :=
    fun h => hE ⟨E.isMoveFree_iff.2 h, hT Q E (E.isMoveFree_iff.2 h)⟩
  simp only [not_forall] at hR
  obtain ⟨j, b, h⟩ := hR
  by_cases h1 : E.IsMergeSeam j b
  · obtain ⟨E', hE'⟩ := hM Q E j b h1
    exact Or.inl ⟨E', by omega⟩
  by_cases h2 : E.IsSplitSeam j b
  · exact Or.inr (hS Q E j b h2)
  · obtain ⟨E', hE'⟩ := hA Q E j b (not_not.1 fun h3 => h ⟨h1, h2, h3⟩)
    exact Or.inl ⟨E', by omega⟩

private theorem exists_factors_of_elementaryBelow {n : ℕ}
    (ih : ∀ m < n, ∀ (Q : ConnectedClosedOrientedManifold.{u} 3)
      (E : ElementaryPresentation (Geometrization.carrier Q)), E.complexity = m →
        ∃ L : List (ConnectedClosedOrientedManifold.{u} 3), (∀ R ∈ L, SeifertFactor R) ∧
          Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
            (finiteConnectedSum L).toClosedOrientedManifold Q.toClosedOrientedManifold))
    {A : ConnectedClosedOrientedManifold.{u} 3} (hA : ElementaryBelow n A) :
    ∃ L : List (ConnectedClosedOrientedManifold.{u} 3), (∀ R ∈ L, SeifertFactor R) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum L).toClosedOrientedManifold A.toClosedOrientedManifold) := by
  rcases hA with hA | ⟨E, hE⟩
  · refine ⟨[A], fun R hR => ?_, ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩
    rw [List.mem_singleton.mp hR]
    exact hA
  · exact ih _ hE A E rfl

def ElementarizeClosed : Prop :=
  ∀ P : ConnectedClosedOrientedManifold.{u} 3, Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier P) →
    Nonempty (ElementaryPresentation (Geometrization.carrier P))

def ElementarizeOnSubCollar : Prop :=
  ∀ (W : CompactCarrier.{u}) (G : Geometrization.GraphPresentation.RawGraphPresentation W),
    ∃ E : ElementaryPresentation W, ∃ h : E.toTorus.externalCount = G.externalCount,
      ∃ ψ : Fin G.externalCount →
          (DifferentialGeometry.Topology.Torus ≃ₘ⟮torusModel, torusModel⟯ DifferentialGeometry.Topology.Torus),
        ∃ δ > (0 : ℝ), ∀ i p, p ∈ halfCollarSource → p.2.val 0 < δ →
          E.toTorus.external.collar (Fin.cast h.symm i) p = G.external.collar i (ψ i p.1, p.2)

theorem elementarizeOnSubCollar_of_elementarize (h : Elementarize.{u}) :
    ElementarizeOnSubCollar.{u} := by
  intro W G
  obtain ⟨E, hc, ψ, hψ⟩ := h W G
  exact ⟨E, hc, ψ, 1, one_pos, fun i p hp _ => hψ i p hp⟩

theorem elementarizeClosed_of_elementarizeOnSubCollar (h : ElementarizeOnSubCollar.{u}) :
    ElementarizeClosed.{u} := by
  intro P G
  obtain ⟨E, -⟩ := h _ G
  exact ⟨E⟩

theorem seifertRefinement_of_elementarizeClosed_of_progress (hE : ElementarizeClosed.{u})
    (hP : Progress.{u}) : SeifertRefinement.{u} := by
  suffices h : ∀ n, ∀ (Q : ConnectedClosedOrientedManifold.{u} 3)
      (E : ElementaryPresentation (Geometrization.carrier Q)), E.complexity = n →
        ∃ L : List (ConnectedClosedOrientedManifold.{u} 3), (∀ R ∈ L, SeifertFactor R) ∧
          Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
            (finiteConnectedSum L).toClosedOrientedManifold Q.toClosedOrientedManifold) by
    intro P G
    obtain ⟨E⟩ := hE P G
    exact h _ P E rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q E hn
    subst hn
    by_cases hT : E.IsTerminalElementary
    · refine ⟨[Q], fun R hR => ?_, ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩
      rw [List.mem_singleton.mp hR]
      exact hT.2
    rcases hP Q E hT with ⟨E', hE'⟩ | ⟨A, B, ⟨e⟩, hA, hB⟩
    · exact ih _ hE' Q E' rfl
    · obtain ⟨LA, hLA, ⟨eA⟩⟩ := exists_factors_of_elementaryBelow ih hA
      obtain ⟨LB, hLB, ⟨eB⟩⟩ := exists_factors_of_elementaryBelow ih hB
      obtain ⟨f⟩ := DifferentialGeometry.Topology.finiteConnectedSum_append_orientedDiffeomorph LA LB
      obtain ⟨g⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph eA eB
      exact ⟨LA ++ LB, fun R hR => (List.mem_append.mp hR).elim (hLA R) (hLB R),
        ⟨(f.trans g).trans e⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
