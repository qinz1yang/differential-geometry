module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEnhancedPlaneSpecWithComparableRadii

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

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

namespace BoundaryEnhancedPlaneSpecWithComparableRadii

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {st : Fin 3} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
  {row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ}
  {R : BoundaryStageReferences Φ st E eta row} {Γ sg eg : ℝ}

theorem prune_blockDiagonal (hR : BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg)
    (a : W.pieceInterior ⊤) (v : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    augIntProjCLM (R.planes.prune a v) =
        (augIntProjCLM.comp ((R.planes.prune a).comp augIntInclCLM))
          (augIntProjCLM v) ∧
      ∀ i : Fin S.boundaryCollar.cusp.count, R.planes.prune a v (Sum.inr i) = v (Sum.inr i) := by
  have hK := hR.prune_eq_augmented a
  refine ⟨?_, hR.prune_slot a v⟩
  have h := augIntProj_augmentedPrune
    (augIntProjCLM.comp ((R.planes.prune a).comp augIntInclCLM)) v
  calc augIntProjCLM (R.planes.prune a v) =
        augIntProjCLM (augmentedPrune
          (augIntProjCLM.comp ((R.planes.prune a).comp augIntInclCLM)) v) :=
      congrArg (fun L : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ]
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) =>
          augIntProjCLM (L v)) hK
    _ = _ := h

theorem pruned_model_apply_inr_eq_zero_of_notMem_boundaryList (hR : BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg)
    {a : W.pieceInterior ⊤} (ha : a ∈ S.stageCentres st) {i : Fin S.boundaryCollar.cusp.count}
    (hi : i ∉ S.boundaryList st a) (z : E) :
    (R.planes.prune a ∘ R.planes.model a) z (Sum.inr i) = 0 :=
  (hR.prune_slot a (R.planes.model a z) i).trans (R.model_unlisted a ha i hi z)

theorem pruned_model_apply_inr_eq_planeBlockEmbed_of_mem_boundaryList (hR : BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg)
    {a : W.pieceInterior ⊤} (ha : a ∈ S.stageCentres st) {i : Fin S.boundaryCollar.cusp.count}
    (hi : i ∈ S.boundaryList st a) (z : E) :
    (R.planes.prune a ∘ R.planes.model a) z (Sum.inr i) = planeBlockEmbed
      (boundaryModel (S.boundaryCollar.height i a) (S.rho a) (row a i) (eta a a) z) :=
  (hR.prune_slot a (R.planes.model a z) i).trans (R.model_listed a ha i hi z)

end BoundaryEnhancedPlaneSpecWithComparableRadii

theorem pruned_model_boundary_eq_zero_of_comparableRadii {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc
    βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S}
    (D : BoundaryAugmentedData S Φ) {Γ sg eg : Fin 3 → ℝ}
    (hc : BoundaryEnhancedPlaneSpecWithComparableRadii D.circle (Γ 0) (sg 0) (eg 0))
    (he : BoundaryEnhancedPlaneSpecWithComparableRadii D.edge (Γ 1) (sg 1) (eg 1))
    (hs : BoundaryEnhancedPlaneSpecWithComparableRadii D.slim (Γ 2) (sg 2) (eg 2)) (i : Fin S.boundaryCollar.cusp.count) :
    (∀ a ∈ S.stageCentres 0, i ∉ S.boundaryList 0 a → ∀ z : ℝ²,
      (D.circle.planes.prune a ∘ D.circle.planes.model a) z (Sum.inr i) = 0) ∧
    (∀ a ∈ S.stageCentres 1, i ∉ S.boundaryList 1 a → ∀ z : ℝ,
      (D.edge.planes.prune a ∘ D.edge.planes.model a) z (Sum.inr i) = 0) ∧
    ∀ a ∈ S.stageCentres 2, i ∉ S.boundaryList 2 a → ∀ z : ℝ,
      (D.slim.planes.prune a ∘ D.slim.planes.model a) z (Sum.inr i) = 0 :=
  ⟨fun _ ha hi z => hc.pruned_model_apply_inr_eq_zero_of_notMem_boundaryList ha hi z,
    fun _ ha hi z => he.pruned_model_apply_inr_eq_zero_of_notMem_boundaryList ha hi z,
    fun _ ha hi z => hs.pruned_model_apply_inr_eq_zero_of_notMem_boundaryList ha hi z⟩

end DifferentialGeometry.Geometry.Collapse
