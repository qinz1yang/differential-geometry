import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedInterior
import DifferentialGeometry.Geometry.Collapse.Inhabitants.SmallBoundaryCollars
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreSpec
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreSupply
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreApplications

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem supply_original_boundaryGeometricOutput :
    BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
      (chainBoundaryU S.boundaryOriginalMap) (chainBoundaryV S.boundaryOriginalMap)
      S.zeroBall := by
  obtain ⟨hU, hV⟩ :=
    S.boundaryCollar.toBoundaryCollar.chainBoundary_original_eq S.interiorMapW
  have eU : chainBoundaryU S.boundaryOriginalMap =
      S.boundaryCollar.toBoundaryCollar.originalBoundaryU := hU
  have eV : chainBoundaryV S.boundaryOriginalMap =
      S.boundaryCollar.toBoundaryCollar.originalBoundaryV := hV
  rw [eU, eV]
  exact S.boundaryGeometricOutput_supply
    (fun i => S.boundaryCollar.toBoundaryCollar.contMDiff_originalBoundaryU i)
    (εd := 1 / 10000000) (c₃ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (fun i => S.boundaryCollar.toBoundaryCollar.originalBoundaryU_V_abs_sub_block_lt (by norm_num) i)
    (fun i => S.boundaryCollar.toBoundaryCollar.originalBoundaryV_eq_one_of_mem_safeBand i)
    (fun i => S.boundaryCollar.toBoundaryCollar.original (by norm_num) i)

end BoundarySupplyCore

end DifferentialGeometry.Geometry.Collapse
