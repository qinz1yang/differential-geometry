import DifferentialGeometry.Topology.ThreeManifold.Geometrization.HyperbolicPieceGroupFI
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalPrimeNonneg
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationStep
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusMappingClassApplications

set_option autoImplicit false

noncomputable section
open Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

theorem geometrizes_of_exists_prime_geometric_decomposition
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (h : ∃ P : PrimeDecomposition Q,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j))) :
    Geometrizes Q := by
  obtain ⟨P, hP⟩ := h
  exact ⟨{ primeData := P, geometricFactors := fun j => Classical.choice (hP j) }⟩

theorem exists_prime_geometric_decomposition_of_isPrime_of_nonempty
    {Q : ConnectedClosedOrientedManifold.{u} 3} (hQ : IsPrime Q)
    (hG : Nonempty (GeometricDecomposition Q)) :
    ∃ P : PrimeDecomposition Q,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) := by
  refine ⟨PrimeDecomposition.ofIsPrime Q hQ, ?_⟩
  rintro ⟨_ | n, hn⟩
  · exact hG
  · exact absurd hn (by simp [PrimeDecomposition.ofIsPrime_factors])

theorem stagePred_of_collarLedger {Q : ConnectedClosedOrientedManifold.{u} 3}
    (T₀ : TorusPresentation.{u} (NoCuts.carrier Q))
    (hT₀ : ∀ k t₀, Function.Injective (FundamentalGroup.map (T₀.seamTorus k) t₀))
    (σ : MixedStage Q) (e : Fin T₀.pairing.count ≃ σ.ProtSeam)
    (hL : ∀ j, Nonempty (CollarLedger Eq (T₀.seam j) (σ.toTorus.seam (e j).1))) :
    ∀ p, stagePred ⟨Q, σ⟩ p := by
  rintro ⟨k | i⟩
  · obtain ⟨j, rfl⟩ := e.surjective k
    obtain ⟨L⟩ := hL j
    have heq : σ.toTorus.seamTorus (e j).1 =
        (T₀.seamTorus j).comp (L.reparam.toHomeomorph : C(Torus, Torus)) := by
      ext t
      exact (L.tracked_zero t).symm
    change ∀ t₀, Function.Injective (FundamentalGroup.map (σ.toTorus.seamTorus (e j).1) t₀)
    rw [heq, forall_injective_comp_homeomorph_iff]
    exact hT₀ j
  · trivial

end DifferentialGeometry.Topology.ThreeManifold
