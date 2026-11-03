module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupplySlots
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

structure BoundaryAugmentedPlaneModel (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    (Γ Sg eg : Fin 3 → ℝ) extends BoundaryAugmentedData S Φ where
  circle_spec : BoundaryEnhancedPlaneSpecWithComparableRadii circle (Γ 0) (Sg 0) (eg 0)
  edge_spec : BoundaryEnhancedPlaneSpecWithComparableRadii edge (Γ 1) (Sg 1) (eg 1)
  slim_spec : BoundaryEnhancedPlaneSpecWithComparableRadii slim (Γ 2) (Sg 2) (eg 2)

namespace BoundaryAugmentedPlaneModel

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {Γ Sg eg : Fin 3 → ℝ}

theorem spec (DP : BoundaryAugmentedPlaneModel S Φ Γ Sg eg) (st : Fin 3) :
    DP.toBoundaryAugmentedData.EnhancedPlaneSpecWithComparableRadii Γ Sg eg st := by
  exact Fin.cases DP.circle_spec
    (Fin.cases DP.edge_spec (Fin.cases DP.slim_spec (fun i => Fin.elim0 i))) st

theorem preimage_comparable (DP : BoundaryAugmentedPlaneModel S Φ Γ Sg eg) (st : Fin 3) :
    ∀ x ∈ Φ.stageCloudEnlarged st, ∀ q₁ q₂ : W.pieceInterior ⊤,
      Φ.stageProj st (S.boundaryOriginalMap q₁.val) = x →
      Φ.stageProj st (S.boundaryOriginalMap q₂.val) = x → S.rho q₁ ≤ 5 / 3 * S.rho q₂ := by
  exact Fin.cases DP.circle_spec.preimage_comparable
    (Fin.cases DP.edge_spec.preimage_comparable (Fin.cases DP.slim_spec.preimage_comparable (fun i => Fin.elim0 i))) st

theorem cloud_subset (DP : BoundaryAugmentedPlaneModel S Φ Γ Sg eg) (st : Fin 3) :
    Φ.stageCore st ⊆ Φ.stageEnlargement st := by
  exact Fin.cases DP.circle_spec.cloud_subset
    (Fin.cases DP.edge_spec.cloud_subset (Fin.cases DP.slim_spec.cloud_subset (fun i => Fin.elim0 i))) st

end BoundaryAugmentedPlaneModel

section Inhabitant

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM)

theorem exists_boundaryStageTable_of_empty (Φ : BoundaryInteriorSlots S) (st : Fin 3)
    (hc : Φ.stageCore st = ∅) (he : Φ.stageEnlargement st = ∅)
    {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E)
    (row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ) (Γ sg eg : ℝ) :
    ∃ R : BoundaryStageReferences Φ st E eta row, BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg := by
  have hE : ∀ x, x ∉ Φ.stageCloud st := fun x ⟨p, hp, _⟩ => by
    rw [hc] at hp; exact Set.notMem_empty p hp
  have hE' : ∀ x, x ∉ Φ.stageCloudEnlarged st := fun x ⟨p, hp, _⟩ => by
    rw [he] at hp; exact Set.notMem_empty p hp
  have hspec (R : BoundaryStageReferences Φ st E eta row)
      (hprune : ∀ a v (i : Fin S.boundaryCollar.cusp.count),
        R.planes.prune a v (Sum.inr i) = v (Sum.inr i)) :
      BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg :=
    { prune_slot := hprune
      cloud_subset := by rw [hc]; exact Set.empty_subset _
      radius_mcb := fun _ _ _ _ _ x hx => (hE' x hx).elim
      preimage_comparable := fun x hx => (hE' x hx).elim
      dimension := fun x hx => (hE x hx).elim
      cloudy := fun _ _ x hx => (hE x hx).elim
      normal := fun x hx => (hE x hx).elim
      small_pp := fun x hx => (hE x hx).elim
      scale_zero := fun _ x hx => (hE x hx).elim
      small_block := fun x hx => (hE x hx).elim
      full_marker := fun _ _ _ _ _ _ _ _ _ _ y hy => (hE y hy).elim
      zero_block := fun _ _ _ _ _ _ _ hx => (hE _ hx).elim }
  let R₀ : BoundaryStageReferences Φ st E eta row :=
    { planes :=
        { rpre := fun x => (hE' x.1 x.2).elim
          pre := fun x => (hE x.1 x.2).elim
          ref := fun x => (hE x.1 x.2).elim
          model := fun a => augmentedModel 0 (S.boundaryList st a)
            (bmBlocks (fun i => S.boundaryCollar.height i a) (S.rho a) (row a) (eta a a))
          prune := fun _ => ContinuousLinearMap.id ℝ _
          coord := eta }
      ref_mem := fun x => (hE x.1 x.2).elim
      coord_eq := fun _ _ => rfl
      rpre_spec := fun x => (hE' x.1 x.2).elim
      pre_spec := fun x => (hE x.1 x.2).elim
      model_listed := fun a _ i hi z => by
        simp only [augmentedModel_apply_inr, augmentedBlocks_of_mem _ hi]
        rfl
      model_unlisted := fun a _ i hi z => by
        simp only [augmentedModel_apply_inr, augmentedBlocks_of_notMem _ hi,
          Pi.zero_apply, map_zero]
      prune_boundary := fun _ _ _ => rfl }
  exact ⟨R₀, hspec R₀ (fun _ _ _ => rfl)⟩

theorem exists_boundaryAugmentedPlaneModel_of_stageCentres_empty (hsep : S.SeparatedCollarZero)
    (hempty : ∀ st, S.stageCentres st = ∅) (Γ Sg eg : Fin 3 → ℝ) :
    Nonempty (BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg) := by
  have h0 := actualSlots_eq_empty_of_stageCentres S (hempty 0)
  have h1 := actualSlots_eq_empty_of_stageCentres S (hempty 1)
  have h2 := actualSlots_eq_empty_of_stageCentres S (hempty 2)
  obtain ⟨Rc, hRc⟩ := exists_boundaryStageTable_of_empty S (actualSlots S) 0
    h0.1 h0.2 S.circleEta S.circleRow (Γ 0) (Sg 0) (eg 0)
  obtain ⟨Re, hRe⟩ := exists_boundaryStageTable_of_empty S (actualSlots S) 1
    h1.1 h1.2 S.edgeEta S.edgeRow (Γ 1) (Sg 1) (eg 1)
  obtain ⟨Rs, hRs⟩ := exists_boundaryStageTable_of_empty S (actualSlots S) 2
    h2.1 h2.2 S.slimEta S.slimRow (Γ 2) (Sg 2) (eg 2)
  exact ⟨{ separated := hsep
           circle := Rc
           edge := Re
           slim := Rs
           circle_spec := hRc
           edge_spec := hRe
           slim_spec := hRs }⟩

end Inhabitant

end DifferentialGeometry.Geometry.Collapse
