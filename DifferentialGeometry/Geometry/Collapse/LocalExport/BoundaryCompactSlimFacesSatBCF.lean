import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCompactSlimFacesBCF
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceCoresSat

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots_BIF S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : BoundaryGaf02Bases C}

namespace BoundaryCompactSlimChoice

variable {Z : BoundaryInitialCoresSpecSat C Bs}
  (Kc : BoundaryCompactSlimChoice Bs Z.toBoundaryInitialCoresSpec)

theorem piece_subset_M₁_BCF01 : Kc.piece ⊆ Z.M₁ := by
  rintro x ⟨hxX, -, p, ⟨hpM, hpX⟩, hpx⟩
  exact Z.mem_M₁_of_stageMap_eq_BCF (st := 2) (by decide) hpM hpX hxX hpx.symm

theorem frontier_piece_diff_subset_BCF01 :
    frontier Kc.piece \ frontier Z.M₁ ⊆ Kc.piece ∩ Kc.M₂ := by
  rintro x ⟨hxf, hxf₁⟩
  rw [Kc.isClosed_piece_BCF.frontier_eq] at hxf
  have hxM₁ : x ∈ Z.M₁ := Kc.piece_subset_M₁_BCF01 hxf.1
  have hxint₁ : x ∈ interior Z.M₁ := by
    by_contra h
    rw [Z.isClosed_M₁_BCF.frontier_eq] at hxf₁
    exact hxf₁ ⟨hxM₁, h⟩
  refine ⟨hxf.1, hxM₁, fun hxrel => ?_⟩
  obtain ⟨-, O, hO, hxO, hOS⟩ := mem_relInterior_iff_BCF.mp hxrel
  apply hxf.2
  rw [mem_interior]
  exact ⟨O ∩ interior Z.M₁, fun y hy => hOS ⟨hy.1, interior_subset hy.2⟩,
    hO.inter isOpen_interior, hxO, hxint₁⟩

theorem piece_inter_M₂_eq_BCF01 : Kc.piece ∩ Kc.M₂ = frontier Kc.piece \ frontier Z.M₁ :=
  Subset.antisymm Kc.piece_inter_M₂_subset_BCF Kc.frontier_piece_diff_subset_BCF01

theorem disjoint_interior_union_piece_BCF01 :
    Disjoint (interior (Z.union ∪ C.cuspCores_BIF)) (interior Kc.piece) :=
  Set.disjoint_left.mpr fun _ hx hxS => Kc.piece_subset_M₁_BCF01 (interior_subset hxS) hx

end BoundaryCompactSlimChoice

namespace BoundaryCompactSlimChoice

variable {ZC : BoundaryInitialCoresSpec C} (Kc : BoundaryCompactSlimChoice Bs ZC)

theorem disjoint_interior_piece_M₂_BCF01 : Disjoint (interior Kc.piece) (interior Kc.M₂) := by
  refine Set.disjoint_left.mpr fun x hxS hxM₂ => (interior_subset hxM₂).2 ?_
  exact mem_relInterior_iff_BCF.mpr ⟨(interior_subset hxM₂).1, interior Kc.piece,
    isOpen_interior, hxS, fun _ hy => interior_subset hy.1⟩

theorem disjoint_interior_union_M₂_BCF01 :
    Disjoint (interior (ZC.union ∪ C.cuspCores_BIF)) (interior Kc.M₂) :=
  Set.disjoint_left.mpr fun _ hx hxM₂ => (interior_subset hxM₂).1 hx

end BoundaryCompactSlimChoice

end DifferentialGeometry.Geometry.Collapse
