module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimCutFaces
public import DifferentialGeometry.Topology.Maps.Proper.Frontier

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

theorem relFrontier_image_subset {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] {f : X → Y}
    {U : Set X} {Bs : Set Y} (hcont : ContinuousOn f U) (himg : f '' U = Bs)
    (hproper : ∀ Kc ⊆ Bs, IsCompact Kc → IsCompact (U ∩ f ⁻¹' Kc)) {M : Set X} (hM : IsClosed M)
    (hsat : ∀ p ∈ U, ∀ q ∈ U, f q = f p → p ∈ M → q ∈ M) :
    f '' (M ∩ U) \ relInterior Bs (f '' (M ∩ U)) ⊆ f '' (frontier M ∩ U) := by
  let g : U → Bs := fun p =>
    ⟨f p, by rw [← himg]; exact mem_image_of_mem f p.2⟩
  have hgc : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hcont).subtype_mk _
  have hgp : IsProperMap g := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hgc, fun K hK => ?_⟩
    have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
    have hc := hproper _ (Subtype.coe_image_subset _ _) hK'
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hc using 1
    ext q
    constructor
    · rintro ⟨q', hq', rfl⟩
      exact ⟨q'.2, g q', hq', rfl⟩
    · rintro ⟨hqU, z, hzK, hz⟩
      refine ⟨⟨q, hqU⟩, ?_, rfl⟩
      have : g ⟨q, hqU⟩ = z := Subtype.ext hz.symm
      change g ⟨q, hqU⟩ ∈ K
      rw [this]
      exact hzK
  simpa only [relInterior] using
    DifferentialGeometry.Topology.relFrontier_image_subset_frontier himg hgp hM hsat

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
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}

theorem BoundaryZeroDomains.relFrontier_slimBaseDomain_subset
    {Bs : Bases C} (Z : BoundaryZeroDomains C Bs) :
    Bs.slimBaseDomain \ relInterior (Bs.base 2) Bs.slimBaseDomain ⊆
      C.stageMap 2 '' (frontier C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2) :=
  relFrontier_image_subset (Bs.continuousOn_stageMap 2) (Bs.image_eq 2) (Bs.proper 2)
    C.isClosed_M₁ fun p hp q hq hpq hpM => Z.face_saturated 2 (by decide) p hp q hq hpq hpM

theorem Decomposition.relFrontier_slimBaseDomain_dec
    (dec : Decomposition C) :
    dec.bases.slimBaseDomain \ relInterior (dec.bases.base 2) dec.bases.slimBaseDomain ⊆
      C.stageMap 2 '' (frontier C.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2) :=
  dec.zero.relFrontier_slimBaseDomain_subset

end DifferentialGeometry.Geometry.Collapse
