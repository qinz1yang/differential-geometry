module

public import DifferentialGeometry.Geometry.Collapse.ZeroLinkOneCore
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.PuncturedRP3Core

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def rp3Id : projectiveThreeSpaceLift.{0}.Carrier ≃ₘ⟮𝓡 3,
    (NoCuts.carrier projectiveThreeSpaceLift.{0}).model⟯
    (NoCuts.carrier projectiveThreeSpaceLift.{0}).Carrier :=
  Diffeomorph.refl (NoCuts.carrier projectiveThreeSpaceLift.{0}).model
    projectiveThreeSpaceLift.{0}.Carrier ∞

theorem rp3_zeroLink :
    ZeroLink rp3Id.toEquiv
      (oneCoreZero (W := NoCuts.carrier projectiveThreeSpaceLift.{0}) rp3Core
        rp3Id (closedCarrier_boundary_eq_empty _) rp3Defining
        contMDiff_rp3Defining rp3Defining_regular rfl rp3_frontier)
      (fun _ : Unit => rp3Set) (fun _ => interior rp3Set) (fun _ => rp3Set)
      (fun _ => rp3Defining) :=
  zeroLink_oneCore (W := NoCuts.carrier projectiveThreeSpaceLift.{0}) rp3Core
    rp3Id (closedCarrier_boundary_eq_empty _) rp3Defining contMDiff_rp3Defining
    rp3Defining_regular rfl rp3_frontier

theorem rp3_model (j : Fin (oneCoreZero
        (W := NoCuts.carrier projectiveThreeSpaceLift.{0}) rp3Core rp3Id
        (closedCarrier_boundary_eq_empty _) rp3Defining contMDiff_rp3Defining
        rp3Defining_regular rfl rp3_frontier).count) :
    ¬ rp3Core.IsClosed ∧
      (oneCoreZero (W := NoCuts.carrier projectiveThreeSpaceLift.{0}) rp3Core
        rp3Id (closedCarrier_boundary_eq_empty _) rp3Defining
        contMDiff_rp3Defining rp3Defining_regular rfl rp3_frontier).model j =
        .inl (.puncturedRP3 rp3Chart Subtype.val rp3Solid.embedding
          rp3Core_range) :=
  ⟨fun h => h, rfl⟩

end DifferentialGeometry.Geometry.Collapse
