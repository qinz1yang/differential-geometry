import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.PrimeSummand
import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Existence
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSummandConditional

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem rawGraphPresentation_of_sphere_summand_of_structure_of_unique
    (hS : GraphPrimeStructure.{u}) (hU : PrimeDecompositionUnique.{u})
    (G₀ : RawGraphPresentation (NoCuts.carrier standardThreeSphereLift.{u}))
    {M P : ConnectedClosedOrientedManifold.{u} 3}
    (G : RawGraphPresentation (NoCuts.carrier M)) (S : DifferentialGeometry.Topology.SphereSummand M P)
    (hP : DifferentialGeometry.Topology.ThreeManifold.IsPrime P) :
    Nonempty (RawGraphPresentation (NoCuts.carrier P)) := by
  by_cases hsph :
      Nonempty (P.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier)
  · obtain ⟨f⟩ := hsph
    obtain ⟨g⟩ := nonempty_orientedDiffeomorph_standardThreeSphereLift_of_diffeomorph P f
    exact ⟨G₀.transport g.symm.1 g.symm.2⟩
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
  obtain ⟨Q, hQ, ⟨g⟩⟩ := hU M L' (P :: K)
    (fun Q hQ => ⟨(hL Q (hL' Q hQ).1).1, (hL' Q hQ).2⟩) hK' (fL.trans eL)
    (a.trans (c.trans (b.symm.trans e₀))) P (List.mem_cons_self ..)
  obtain ⟨GQ⟩ := (hL Q (hL' Q hQ).1).2
  exact ⟨GQ.transport g.1 g.2⟩

theorem rawGraphPresentation_of_sphere_summand_of_assumptions
    (hS : GraphPrimeStructure.{u}) (hU : PrimeDecompositionUnique.{u})
    (G₀ : RawGraphPresentation (NoCuts.carrier standardThreeSphereLift.{u}))
    {M P : ConnectedClosedOrientedManifold.{u} 3}
    (G : RawGraphPresentation (NoCuts.carrier M)) (S : DifferentialGeometry.Topology.SphereSummand M P)
    (hP : IsPrime P) :
    Nonempty (RawGraphPresentation (NoCuts.carrier P)) :=
  rawGraphPresentation_of_sphere_summand_of_structure_of_unique hS hU G₀ G S hP

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
