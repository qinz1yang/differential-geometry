import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Opposite
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSummandConditional

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def NonsphereFactorOccurrence : Prop :=
  ∀ (M : ConnectedClosedOrientedManifold.{u} 3)
    (L K : List (ConnectedClosedOrientedManifold.{u} 3)),
    (∀ Q ∈ L, DifferentialGeometry.Topology.ThreeManifold.IsPrime Q ∧
      ¬ Nonempty (Q.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier)) →
    (∀ Q ∈ K, DifferentialGeometry.Topology.ThreeManifold.IsPrime Q ∧
      ¬ Nonempty (Q.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier)) →
    ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum L).toClosedOrientedManifold M.toClosedOrientedManifold →
    ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum K).toClosedOrientedManifold M.toClosedOrientedManifold →
    ∀ P ∈ K, ∃ Q ∈ L, Nonempty (Q.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ P.Carrier)

theorem nonsphereFactorOccurrence_of_primeDecompositionUnique :
    PrimeDecompositionUnique.{u} → NonsphereFactorOccurrence.{u} := by
  intro hU M L K hL hK eL eK P hP
  obtain ⟨Q, hQ, ⟨g⟩⟩ := hU M L K hL hK eL eK P hP
  exact ⟨Q, hQ, ⟨g.1⟩⟩

theorem rawGraphPresentation_of_sphere_summand_of_structure_of_occurrence
    (hS : GraphPrimeStructure.{u}) (hO : NonsphereFactorOccurrence.{u})
    (G₀ : RawGraphPresentation (NoCuts.carrier standardThreeSphereLift.{u}))
    {M P : ConnectedClosedOrientedManifold.{u} 3}
    (G : RawGraphPresentation (NoCuts.carrier M)) (S : DifferentialGeometry.Topology.SphereSummand M P)
    (hP : DifferentialGeometry.Topology.ThreeManifold.IsPrime P) :
    Nonempty (RawGraphPresentation (NoCuts.carrier P)) := by
  by_cases hsph :
      Nonempty (P.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier)
  · obtain ⟨f⟩ := hsph
    exact rawGraphPresentation_of_diffeomorph G₀ f.symm
  obtain ⟨L, hL, ⟨eL⟩⟩ := hS M G
  obtain ⟨L', hL', ⟨fL⟩⟩ := exists_nonsphere_finiteConnectedSum L
  obtain ⟨F⟩ := finiteConnectedSum_perm (List.getElem_cons_eraseIdx_perm S.index.isLt)
  have e₀ := F.trans S.reconstruction
  generalize S.factors.eraseIdx S.index = R at e₀
  change ClosedOrientedManifold.OrientedDiffeomorph
    (finiteConnectedSum (S.factors.get S.index :: R)).toClosedOrientedManifold
    M.toClosedOrientedManifold at e₀
  rw [S.factor_eq] at e₀
  obtain ⟨D⟩ := exists_primeDecomposition (finiteConnectedSum R)
  obtain ⟨K, hK, ⟨fK⟩⟩ := exists_nonsphere_finiteConnectedSum D.factors
  obtain ⟨a⟩ : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum (P :: K)).toClosedOrientedManifold
      (connectedSum P (finiteConnectedSum K)).toClosedOrientedManifold) :=
    DifferentialGeometry.Topology.finiteConnectedSum_append_orientedDiffeomorph [P] K
  obtain ⟨b⟩ : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum (P :: R)).toClosedOrientedManifold
      (connectedSum P (finiteConnectedSum R)).toClosedOrientedManifold) :=
    DifferentialGeometry.Topology.finiteConnectedSum_append_orientedDiffeomorph [P] R
  obtain ⟨c⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
    (ClosedOrientedManifold.OrientedDiffeomorph.refl P.toClosedOrientedManifold)
    (fK.trans D.reconstruction)
  have hK' : ∀ Q ∈ P :: K, IsPrime Q ∧
      ¬ Nonempty (Q.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) := by
    intro Q hQ
    rcases List.mem_cons.mp hQ with rfl | hQ
    · exact ⟨hP, hsph⟩
    · exact ⟨D.prime Q (hK Q hQ).1, (hK Q hQ).2⟩
  obtain ⟨Q, hQ, ⟨g⟩⟩ := hO M L' (P :: K)
    (fun Q hQ => ⟨(hL Q (hL' Q hQ).1).1, (hL' Q hQ).2⟩) hK' (fL.trans eL)
    (a.trans (c.trans (b.symm.trans e₀))) P (List.mem_cons_self ..)
  obtain ⟨GQ⟩ := (hL Q (hL' Q hQ).1).2
  exact rawGraphPresentation_of_diffeomorph GQ g

theorem rawGraphPresentation_of_sphere_summand_of_assumptions'
    (hS : GraphPrimeStructure.{u}) (hO : NonsphereFactorOccurrence.{u})
    (G₀ : RawGraphPresentation (NoCuts.carrier standardThreeSphereLift.{u}))
    {M P : ConnectedClosedOrientedManifold.{u} 3}
    (G : RawGraphPresentation (NoCuts.carrier M))
    (S : DifferentialGeometry.Topology.SphereSummand M P) (hP : IsPrime P) :
    Nonempty (RawGraphPresentation (NoCuts.carrier P)) :=
  rawGraphPresentation_of_sphere_summand_of_structure_of_occurrence hS hO G₀ G S hP

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
