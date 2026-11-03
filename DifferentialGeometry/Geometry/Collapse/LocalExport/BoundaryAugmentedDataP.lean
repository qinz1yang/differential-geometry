module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlot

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

structure BoundaryAugmentedDataP (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM) (Φ : BoundaryInteriorSlots S)
    (Γ Sg eg : Fin 3 → ℝ) extends BoundaryAugmentedData S Φ where
  circle_spec : BoundaryEnhancedPlaneSpec circle (Γ 0) (Sg 0) (eg 0)
  edge_spec : BoundaryEnhancedPlaneSpec edge (Γ 1) (Sg 1) (eg 1)
  slim_spec : BoundaryEnhancedPlaneSpec slim (Γ 2) (Sg 2) (eg 2)

namespace BoundaryAugmentedDataP

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {Γ Sg eg : Fin 3 → ℝ}

theorem spec (DP : BoundaryAugmentedDataP S Φ Γ Sg eg) (st : Fin 3) :
    DP.toBoundaryAugmentedData.EnhancedPlaneSpec Γ Sg eg st := by
  fin_cases st
  · exact DP.circle_spec
  · exact DP.edge_spec
  · exact DP.slim_spec

end BoundaryAugmentedDataP

section Inhabitant

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM)

theorem exists_boundaryStageReferences_of_empty_slots (Φ : BoundaryInteriorSlots S) (st : Fin 3)
    (hc : Φ.stageCore st = ∅) (he : Φ.stageEnlargement st = ∅)
    (hsc : S.scaleTag ∈ Φ.stageTags st) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E)
    (row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ) (Γ sg eg : ℝ) :
    ∃ R : BoundaryStageReferences Φ st E eta row, BoundaryEnhancedPlaneSpec R Γ sg eg := by
  have hE : ∀ x, x ∉ Φ.stageCloud st := fun x ⟨p, hp, _⟩ => by
    rw [hc] at hp; exact Set.notMem_empty p hp
  have hE' : ∀ x, x ∉ Φ.stageCloudEnlarged st := fun x ⟨p, hp, _⟩ => by
    rw [he] at hp; exact Set.notMem_empty p hp
  have empty_spec (R : BoundaryStageReferences Φ st E eta row)
      (hprune : ∀ a, R.planes.prune a = ContinuousLinearMap.id ℝ _) :
      BoundaryEnhancedPlaneSpec R Γ sg eg := by
    exact
      { prune_slot := fun a _ _ => by rw [hprune a]; rfl
        cloud_subset := by rw [hc]; exact Set.empty_subset _
        scale_kept := hsc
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
  refine ⟨R₀, ?_⟩
  exact empty_spec R₀ (fun _ => rfl)

theorem exists_boundaryAugmentedDataP_of_empty (hsep : S.SeparatedCollarZero)
    (hempty : ∀ st, S.stageCentres st = ∅) (Γ Sg eg : Fin 3 → ℝ) :
    Nonempty (BoundaryAugmentedDataP S (markerStageSlotsWithScale S) Γ Sg eg) := by
  have h0 := markerStageSlotsWithScale_eq_empty_of_stageCentres S (hempty 0)
  have h1 := markerStageSlotsWithScale_eq_empty_of_stageCentres S (hempty 1)
  have h2 := markerStageSlotsWithScale_eq_empty_of_stageCentres S (hempty 2)
  obtain ⟨Rc, hRc⟩ := exists_boundaryStageReferences_of_empty_slots S (markerStageSlotsWithScale S) 0 h0.1 h0.2
    (scaleTag_mem_markerStageSlotsWithScale_stageTags S 0) S.circleEta S.circleRow (Γ 0) (Sg 0) (eg 0)
  obtain ⟨Re, hRe⟩ := exists_boundaryStageReferences_of_empty_slots S (markerStageSlotsWithScale S) 1 h1.1 h1.2
    (scaleTag_mem_markerStageSlotsWithScale_stageTags S 1) S.edgeEta S.edgeRow (Γ 1) (Sg 1) (eg 1)
  obtain ⟨Rs, hRs⟩ := exists_boundaryStageReferences_of_empty_slots S (markerStageSlotsWithScale S) 2 h2.1 h2.2
    (scaleTag_mem_markerStageSlotsWithScale_stageTags S 2) S.slimEta S.slimRow (Γ 2) (Sg 2) (eg 2)
  exact ⟨{ separated := hsep
           circle := Rc
           edge := Re
           slim := Rs
           circle_spec := hRc
           edge_spec := hRe
           slim_spec := hRs }⟩

end Inhabitant

end DifferentialGeometry.Geometry.Collapse
