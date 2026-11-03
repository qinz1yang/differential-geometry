module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceStratification
public import DifferentialGeometry.Topology.Maps.SaturatedFaces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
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

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
    Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}

namespace RelativeEdgeRestriction

variable {Kc : CompactSlimChoice Bs} (er : RelativeEdgeRestriction Kc)

theorem mem_M₂_iff_faces_nonneg {p : W.Carrier} (hp : p ∈ Bs.source 1) :
    p ∈ Kc.M₂ ↔ ∀ ℓ, 0 ≤ er.faceFun ℓ (C.stageMap 1 p) := by
  have hb : C.stageMap 1 p ∈ Bs.base 1 := Bs.image_eq 1 ▸ mem_image_of_mem _ hp
  constructor
  · intro hM
    have h2 : C.stageMap 1 p ∈ C.stageMap 1 '' (Kc.M₂ ∩ Bs.source 1) :=
      mem_image_of_mem _ ⟨hM, hp⟩
    rw [er.base_eq] at h2
    exact h2.2
  · intro hnn
    have h2 : C.stageMap 1 p ∈ C.stageMap 1 '' (Kc.M₂ ∩ Bs.source 1) := by
      rw [er.base_eq]
      exact ⟨hb, hnn⟩
    have h3 : p ∈ Bs.source 1 ∩ C.stageMap 1 ⁻¹' (C.stageMap 1 '' (Kc.M₂ ∩ Bs.source 1)) :=
      ⟨hp, h2⟩
    rw [← er.saturated] at h3
    exact h3.1

theorem mem_interior_M₂_of_faces_pos {p : W.Carrier} (hp : p ∈ Bs.source 1)
    (hpos : ∀ ℓ, 0 < er.faceFun ℓ (C.stageMap 1 p)) : p ∈ interior Kc.M₂ := by
  have hsub : Kc.M₂ ∩ Bs.source 1 =
      {x | x ∈ Bs.source 1 ∧ ∀ ℓ, 0 ≤ er.faceFun ℓ (C.stageMap 1 x)} := by
    ext x
    constructor
    · rintro ⟨hxM, hxS⟩
      exact ⟨hxS, (er.mem_M₂_iff_faces_nonneg hxS).mp hxM⟩
    · rintro ⟨hxS, hxnn⟩
      exact ⟨(er.mem_M₂_iff_faces_nonneg hxS).mpr hxnn, hxS⟩
  exact mem_interior_of_forall_pos_of_frontier_exists_eq_zero hsub
    (fun x hx => er.face_complete x ⟨hx.1, hx.2⟩) hp hpos

end RelativeEdgeRestriction

end DifferentialGeometry.Geometry.Collapse
