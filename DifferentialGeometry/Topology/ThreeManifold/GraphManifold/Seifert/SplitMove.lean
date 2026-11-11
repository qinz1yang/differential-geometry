module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCapped

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

open DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem exists_capped_elementary_of_side_data
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (E : ElementaryPresentation (NoCuts.carrier Q))
    {j : Fin E.toTorus.pairing.count} {b : Bool} (h : E.IsSplitSeam j b)
    {P : ClosedOrientedManifold.{u} 3}
    (X : SphericalCutCapTransition Q.toClosedOrientedManifold P) (a : X.tubes.Index) {δ₂ : ℝ}
    [Subsingleton X.tubes.Index]
    (D : E.SideData h X.capping a δ₂) (hC : E.CappedConditions h a δ₂) :
    (X.cutCapVertex a false ≠ X.cutCapVertex a true →
      ∃ (EA : ElementaryPresentation (NoCuts.carrier (X.capped.component (X.cutCapVertex a false))))
        (EB : ElementaryPresentation (NoCuts.carrier (X.capped.component (X.cutCapVertex a true)))),
        EA.complexity + EB.complexity + 1 = E.complexity) ∧
    (X.cutCapVertex a false = X.cutCapVertex a true →
      ∃ EA : ElementaryPresentation (NoCuts.carrier (X.capped.component (X.cutCapVertex a false))),
        EA.complexity + 1 = E.complexity) := by
  set PS := ElementaryPresentation.cappedSystem D hC
  have hf : ∃ i, PS.pieceComp i = X.cutCapVertex a false :=
    ⟨.inr false, ElementaryPresentation.pieceComp_cappedSystem_inr E h X a D hC false⟩
  have ht : ∃ i, PS.pieceComp i = X.cutCapVertex a true :=
    ⟨.inr true, ElementaryPresentation.pieceComp_cappedSystem_inr E h X a D hC true⟩
  have hall : ∀ c, PS.seamComp c = X.cutCapVertex a false ∨ PS.seamComp c = X.cutCapVertex a true :=
    fun c => eq_cutCapVertex_of_subsingleton X a _
  have hcount := ElementaryPresentation.card_seam_cappedSystem D hC
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · refine ⟨((PS.restrict _ hf).toEmbeddedPieceSystem).toElementaryPresentation,
      ((PS.restrict _ ht).toEmbeddedPieceSystem).toElementaryPresentation, ?_⟩
    rw [ClosedPieceSystem.complexity_toElementaryPresentation,
      ClosedPieceSystem.complexity_toElementaryPresentation,
      PS.card_seam_restrict_add _ _ hne hf ht hall]
    exact hcount
  · refine ⟨((PS.restrict _ hf).toEmbeddedPieceSystem).toElementaryPresentation, ?_⟩
    rw [ClosedPieceSystem.complexity_toElementaryPresentation,
      PS.card_seam_restrict_of_forall _ hf (fun c => (hall c).elim id (fun e => e.trans heq.symm))]
    exact hcount

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
