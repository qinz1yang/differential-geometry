import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedSmoothCore74Consumer
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ZeroDomainsOfExits74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem sphereOuter_frontier74 :
    {x | sphereZeroRatio 1 x = 0} = frontier (range (cycleBallPiece true).map) := by
  have h := sphereOuterSolid74.boundary_eq
  rw [← h]
  exact (sphereZeroPiece_boundary 1).symm

def sphereOuterZeroDomains74 : ZeroDomains sphereW :=
  zeroDomainsOfExits74 (ι := Unit) (A := fun _ => range (cycleBallPiece true).map) sphereId74
    (closedCarrier_boundary_eq_empty _) (fun _ => sphereOuterCore74)
    (fun _ => Diffeomorph.refl (𝓡 3) sphereW.Carrier ∞) (fun _ => range (cycleBallPiece true).map)
    (fun _ => univ) (fun _ => sphereZeroRatio 1) (fun _ => Set.image_id _)
    (fun _ _ h => absurd (Subsingleton.elim _ _) h) (fun _ => isOpen_univ)
    (fun _ => sphereZeroRatio_smooth 1)
    (fun _ x hx => sphereZeroRatio_mfderiv 1 x (sphereZeroRatio_zero 1 x hx))
    (fun _ => (sphereZeroPiece_range 1).symm) (fun _ => sphereOuter_frontier74)
    (fun _ _ _ => trivial)

theorem sphereOuterZeroDomains74_count : sphereOuterZeroDomains74.count = 1 :=
  rfl

theorem sphereOuterZeroDomains74_range :
    range (sphereOuterZeroDomains74.piece (0 : Fin 1)).map = range (cycleBallPiece true).map := by
  refine (zeroDomainsOfExits74_range (ι := Unit) (A := fun _ => range (cycleBallPiece true).map)
    sphereId74 (closedCarrier_boundary_eq_empty _) (fun _ => sphereOuterCore74)
    (fun _ => Diffeomorph.refl (𝓡 3) sphereW.Carrier ∞) (fun _ => range (cycleBallPiece true).map)
    (fun _ => univ) (fun _ => sphereZeroRatio 1) (fun _ => Set.image_id _)
    (fun _ _ h => absurd (Subsingleton.elim _ _) h) (fun _ => isOpen_univ)
    (fun _ => sphereZeroRatio_smooth 1)
    (fun _ x hx => sphereZeroRatio_mfderiv 1 x (sphereZeroRatio_zero 1 x hx))
    (fun _ => (sphereZeroPiece_range 1).symm) (fun _ => sphereOuter_frontier74)
    (fun _ _ _ => trivial) (0 : Fin 1)).trans ?_
  exact Set.image_id' _

theorem sphereOuterZeroDomains74_model :
    sphereOuterZeroDomains74.model (0 : Fin 1) = .inl sphereOuterModel74 := by
  refine (zeroDomainsOfExits74_model (ι := Unit) (A := fun _ => range (cycleBallPiece true).map)
    sphereId74 (closedCarrier_boundary_eq_empty _) (fun _ => sphereOuterCore74)
    (fun _ => Diffeomorph.refl (𝓡 3) sphereW.Carrier ∞) (fun _ => range (cycleBallPiece true).map)
    (fun _ => univ) (fun _ => sphereZeroRatio 1) (fun _ => Set.image_id _)
    (fun _ _ h => absurd (Subsingleton.elim _ _) h) (fun _ => isOpen_univ)
    (fun _ => sphereZeroRatio_smooth 1)
    (fun _ x hx => sphereZeroRatio_mfderiv 1 x (sphereZeroRatio_zero 1 x hx))
    (fun _ => (sphereZeroPiece_range 1).symm) (fun _ => sphereOuter_frontier74)
    (fun _ _ _ => trivial) (0 : Fin 1)).trans ?_
  exact sphereOuterCore74_model

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
