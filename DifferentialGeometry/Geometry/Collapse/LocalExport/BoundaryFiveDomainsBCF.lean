import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCompactSlimFacesSatBCF
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceCorollaries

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

theorem BoundaryInitialCoresSpec.disjoint_interior_core_BCF03 (ZC : BoundaryInitialCoresSpec C)
    {k l : Fin ZC.count} (hkl : k ≠ l) : Disjoint (interior (ZC.core k)) (interior (ZC.core l)) :=
  (ZC.pairwise_disjoint hkl).mono interior_subset interior_subset

namespace BoundaryCompactSlimChoice

section Plain

variable {ZC : BoundaryInitialCoresSpec C} (Kc : BoundaryCompactSlimChoice Bs ZC)

theorem edgePiece_subset_M₂_BCF03 : Kc.edgePiece ⊆ Kc.M₂ :=
  inter_subset_left

theorem remainder_subset_M₂_BCF03 : Kc.remainder ⊆ Kc.M₂ :=
  sdiff_subset

theorem five_domains_cover_BCF03 :
    ZC.union ∪ C.cuspCores_BIF ∪ Kc.piece ∪ Kc.edgePiece ∪ Kc.remainder = univ := by
  rw [union_assoc _ Kc.edgePiece, ← Kc.M₂_eq_edgePiece_union_remainder_BIF]
  exact Kc.cover_BIF

theorem disjoint_interior_edgePiece_remainder_BCF03 :
    Disjoint (interior Kc.edgePiece) (interior Kc.remainder) := by
  refine Set.disjoint_left.mpr fun x hxP hxR => (interior_subset hxR).2 ?_
  exact mem_relInterior_iff_BCF.mpr ⟨(interior_subset hxR).1, interior Kc.edgePiece,
    isOpen_interior, hxP, fun _ hy => interior_subset hy.1⟩

end Plain

variable {Z : BoundaryInitialCoresSpecSat C Bs}
  (Kc : BoundaryCompactSlimChoice Bs Z.toBoundaryInitialCoresSpec)

theorem five_domains_interiors_BCF03 :
    Disjoint (interior (Z.union ∪ C.cuspCores_BIF)) (interior Kc.piece) ∧
      Disjoint (interior (Z.union ∪ C.cuspCores_BIF)) (interior Kc.edgePiece) ∧
      Disjoint (interior (Z.union ∪ C.cuspCores_BIF)) (interior Kc.remainder) ∧
      Disjoint (interior Kc.piece) (interior Kc.edgePiece) ∧
      Disjoint (interior Kc.piece) (interior Kc.remainder) ∧
      Disjoint (interior Kc.edgePiece) (interior Kc.remainder) :=
  ⟨Kc.disjoint_interior_union_piece_BCF01,
    Kc.disjoint_interior_union_M₂_BCF01.mono_right (interior_mono Kc.edgePiece_subset_M₂_BCF03),
    Kc.disjoint_interior_union_M₂_BCF01.mono_right (interior_mono Kc.remainder_subset_M₂_BCF03),
    Kc.disjoint_interior_piece_M₂_BCF01.mono_right (interior_mono Kc.edgePiece_subset_M₂_BCF03),
    Kc.disjoint_interior_piece_M₂_BCF01.mono_right (interior_mono Kc.remainder_subset_M₂_BCF03),
    Kc.disjoint_interior_edgePiece_remainder_BCF03⟩

end BoundaryCompactSlimChoice

end DifferentialGeometry.Geometry.Collapse
