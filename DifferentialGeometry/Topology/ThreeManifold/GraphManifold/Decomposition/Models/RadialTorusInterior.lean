module

public import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusCarrier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand

local instance radialTorusInteriorCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier :=
  carrier.charts

local instance radialTorusInterior_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier :=
  carrier.smooth

def radialSphereInterior : TopologicalSpace.Opens SphereCarrier.{0} :=
  ⟨{p | cliffordHeight p < 0}, isOpen_lt contMDiff_cliffordHeight.continuous continuous_const⟩

def sphereInteriorToCarrier (p : radialSphereInterior) : carrier.Carrier :=
  ⟨p.val, (show cliffordHeight p.val < 0 from p.property).le⟩

theorem sphereInteriorToCarrier_smooth :
    ContMDiff (𝓡 3) (𝓡∂ 3) ∞ sphereInteriorToCarrier :=
  (solidTorusAtlas.contMDiff_iff_subtype_val sphereInteriorToCarrier).mpr contMDiff_subtype_val

theorem sphereInteriorToCarrier_mfderiv (p : radialSphereInterior) :
    Bijective (mfderiv (𝓡 3) (𝓡∂ 3) sphereInteriorToCarrier p) := by
  have hw : Bijective (mfderiv (𝓡∂ 3) (𝓡 3)
      (Subtype.val : carrier.Carrier → SphereCarrier.{0}) (sphereInteriorToCarrier p)) :=
    solidTorusAtlas.mfderiv_subtypeVal_bijective (sphereInteriorToCarrier p)
  have hc : Bijective (mfderiv (𝓡 3) (𝓡 3)
      ((Subtype.val : carrier.Carrier → SphereCarrier.{0}) ∘ sphereInteriorToCarrier) p) := by
    change Bijective (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : radialSphereInterior → SphereCarrier.{0}) p)
    rw [DifferentialGeometry.mfderiv_subtype_val]
    exact Function.bijective_id
  have hchain := mfderiv_comp p (contMDiff_solidTorus_val.mdifferentiableAt (by decide))
    (sphereInteriorToCarrier_smooth.mdifferentiableAt (by decide))
  have hcomp := hchain ▸ hc
  exact Function.Bijective.of_comp_left
    (f := mfderiv (𝓡∂ 3) (𝓡 3)
      (Subtype.val : carrier.Carrier → SphereCarrier.{0}) (sphereInteriorToCarrier p))
    (g := mfderiv (𝓡 3) (𝓡∂ 3) sphereInteriorToCarrier p) hcomp hw.1

theorem sphereInteriorToCarrier_interior (p : radialSphereInterior) :
    (𝓡∂ 3).IsInteriorPoint (sphereInteriorToCarrier p) :=
  (solidTorus_isInteriorPoint_iff (sphereInteriorToCarrier p)).mpr
    (show cliffordHeight p.val < 0 from p.property)

theorem sphereInteriorToCarrier_embedding :
    Topology.IsEmbedding sphereInteriorToCarrier :=
  have hv : Topology.IsEmbedding
      ((Subtype.val : carrier.Carrier → SphereCarrier.{0}) ∘ sphereInteriorToCarrier) :=
    show Topology.IsEmbedding (Subtype.val : radialSphereInterior → SphereCarrier.{0}) from
      Topology.IsEmbedding.subtypeVal
  have hw : Topology.IsEmbedding (Subtype.val : carrier.Carrier → SphereCarrier.{0}) :=
    Topology.IsEmbedding.subtypeVal
  hw.of_comp_iff.mp hv

theorem sphereInteriorToCarrier_smoothEmbedding :
    IsSmoothEmbedding (𝓡 3) (𝓡∂ 3) ∞ sphereInteriorToCarrier :=
  DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv_of_interior
    (by decide) sphereInteriorToCarrier_smooth sphereInteriorToCarrier_embedding
    (fun p => (sphereInteriorToCarrier_mfderiv p).injective) sphereInteriorToCarrier_interior

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand
