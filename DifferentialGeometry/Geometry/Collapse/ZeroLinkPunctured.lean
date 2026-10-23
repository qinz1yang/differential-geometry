import DifferentialGeometry.Geometry.Collapse.ZeroLinkBranchesFXR
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.PuncturedRP3CoreFXR

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def rp3Id74_FXR : projectiveThreeSpaceLift.{0}.Carrier ≃ₘ⟮𝓡 3,
    (NoCuts.carrier projectiveThreeSpaceLift.{0}).model⟯
    (NoCuts.carrier projectiveThreeSpaceLift.{0}).Carrier :=
  Diffeomorph.refl (NoCuts.carrier projectiveThreeSpaceLift.{0}).model
    projectiveThreeSpaceLift.{0}.Carrier ∞

theorem rp3_zeroLink_FXR :
    ZeroLink_LND74 rp3Id74_FXR.toEquiv
      (oneCoreZero_FXR (W := NoCuts.carrier projectiveThreeSpaceLift.{0}) rp3Core74_FXR
        rp3Id74_FXR (closedCarrier_boundary_eq_empty _) rp3Defining_FXR
        contMDiff_rp3Defining_FXR rp3Defining_regular_FXR rfl rp3_frontier_FXR)
      (fun _ : Unit => rp3Set_FXR) (fun _ => interior rp3Set_FXR) (fun _ => rp3Set_FXR)
      (fun _ => rp3Defining_FXR) :=
  zeroLink_oneCore_FXR (W := NoCuts.carrier projectiveThreeSpaceLift.{0}) rp3Core74_FXR
    rp3Id74_FXR (closedCarrier_boundary_eq_empty _) rp3Defining_FXR contMDiff_rp3Defining_FXR
    rp3Defining_regular_FXR rfl rp3_frontier_FXR

theorem rp3_model_FXR (j : Fin (oneCoreZero_FXR
        (W := NoCuts.carrier projectiveThreeSpaceLift.{0}) rp3Core74_FXR rp3Id74_FXR
        (closedCarrier_boundary_eq_empty _) rp3Defining_FXR contMDiff_rp3Defining_FXR
        rp3Defining_regular_FXR rfl rp3_frontier_FXR).count) :
    ¬ rp3Core74_FXR.IsClosed ∧
      (oneCoreZero_FXR (W := NoCuts.carrier projectiveThreeSpaceLift.{0}) rp3Core74_FXR
        rp3Id74_FXR (closedCarrier_boundary_eq_empty _) rp3Defining_FXR
        contMDiff_rp3Defining_FXR rp3Defining_regular_FXR rfl rp3_frontier_FXR).model j =
        .inl (.puncturedRP3 rp3Chart_FXR Subtype.val rp3Solid_FXR.embedding
          rp3Core_range_FXR) :=
  ⟨fun h => h, rfl⟩

end DifferentialGeometry.Geometry.Collapse
