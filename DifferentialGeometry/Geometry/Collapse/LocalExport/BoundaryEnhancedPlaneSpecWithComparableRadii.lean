module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEnhancedPlaneSpec
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanProduct
public import DifferentialGeometry.Analysis.InnerProductSpace.Projection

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

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section Spec

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {st : Fin 3} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
  {row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ}

structure BoundaryEnhancedPlaneSpecWithComparableRadii (R : BoundaryStageReferences Φ st E eta row)
    (Γ sg eg : ℝ) : Prop where
  prune_slot : ∀ a v (i : Fin S.boundaryCollar.cusp.count),
    R.planes.prune a v (Sum.inr i) = v (Sum.inr i)
  cloud_subset : Φ.stageCore st ⊆ Φ.stageEnlargement st
  radius_mcb : ∀ sel : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
      W.pieceInterior ⊤,
    (∀ x ∈ Φ.stageCloudEnlarged st, Φ.stageProj st (S.boundaryOriginalMap (sel x).val) = x) →
    ∀ L' : ℝ, 0 ≤ L' → L' * sg ≤ 1 / 5 →
    ∀ x ∈ Φ.stageCloudEnlarged st, ∀ y ∈ Φ.stageCloudEnlarged st,
      dist y x ≤ L' * max (sg * S.rho (sel y)) (sg * S.rho (sel x)) →
      sg * S.rho (sel x) / (5 / 3) ≤ sg * S.rho (sel y) ∧
        sg * S.rho (sel y) ≤ 5 / 3 * (sg * S.rho (sel x))
  preimage_comparable : ∀ x ∈ Φ.stageCloudEnlarged st, ∀ q₁ q₂ : W.pieceInterior ⊤,
    Φ.stageProj st (S.boundaryOriginalMap q₁.val) = x →
    Φ.stageProj st (S.boundaryOriginalMap q₂.val) = x → S.rho q₁ ≤ 5 / 3 * S.rho q₂
  dimension : ∀ x ∈ Φ.stageCloud st,
    Module.finrank ℝ (R.planes.plane x) = gafStageDim st ∧ R.planes.plane x ≤ Φ.stageQ st
  cloudy : ∀ sel : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
      W.pieceInterior ⊤,
    (∀ x ∈ Φ.stageCloudEnlarged st, Φ.stageProj st (S.boundaryOriginalMap (sel x).val) = x) →
    ∀ x ∈ Φ.stageCloud st,
      hausdorffEDist (Φ.stageCloudEnlarged st ∩ ball x (sg * S.rho (sel x) / Γ))
        ((AffineSubspace.mk' x (R.planes.plane x) :
            Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) ∩
          ball x (sg * S.rho (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * S.rho (sel x)))
  normal : ∀ x ∈ Φ.stageCloud st, ∀ q : W.pieceInterior ⊤,
    Φ.stageProj st (S.boundaryOriginalMap q.val) = x →
    ∀ v : TangentSpace W.model q.val,
      ‖(R.planes.plane x)ᗮ.starProjection (Φ.stageProj st
          (mvfderiv W.model S.boundaryOriginalMap q.val v))‖ ≤
        eg * Real.sqrt (g.inner q.val v v)
  small_pp : ∀ x ∈ Φ.stageCloud st, ∀ q : W.pieceInterior ⊤,
    Φ.stageProj st (S.boundaryOriginalMap q.val) = x →
    ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) < S.rho q / 5 →
      R.planes.plane x ≤ LinearMap.ker ((S.markerCLM m :
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ))
  scale_zero : st = 0 → ∀ x ∈ Φ.stageCloud st,
    R.planes.plane x ≤ LinearMap.ker ((S.scaleCLM :
        BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ))
  small_block : ∀ x (hx : x ∈ Φ.stageCloud st) (m : S.MarkerIdx),
    S.rho (S.markerCentre m) ≤ smallBlockFactor st * S.rho (R.planes.ref ⟨x, hx⟩) →
      R.planes.plane x ≤ LinearMap.ker ((S.markerBlockCLM m :
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)))
  full_marker : ∀ εc σ : ℝ, 0 < εc → 0 ≤ σ → σ ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
    (m : S.MarkerIdx), S.markerStage m = st → ∀ p ∈ S.markerCore7 m,
    ∀ y ∈ Φ.stageCloud st,
      (closedBall y (80 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q) y) ∩
        ball (Φ.stageProj st (S.boundaryOriginalMap p.val)) (8 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q)
            (Φ.stageProj st (S.boundaryOriginalMap p.val)))).Nonempty →
      S.markerCLM m y = S.rho (S.markerCentre m) ∧
        R.planes.plane y ≤ LinearMap.ker ((S.markerCLM m :
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ))
  zero_block : ∀ εc σ : ℝ, 0 < εc → σ ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
    (k : S.ZeroIdx) (p : W.pieceInterior ⊤),
    Φ.stageProj st (S.boundaryOriginalMap p.val) ∈ Φ.stageCloud st →
    200 * S.zeroRadius k / T < S.rho p →
    ∀ y ∈ Φ.stageCloud st,
      (closedBall y (80 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q) y) ∩
        ball (Φ.stageProj st (S.boundaryOriginalMap p.val)) (8 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q)
            (Φ.stageProj st (S.boundaryOriginalMap p.val)))).Nonempty →
      S.zeroBlockCLM k y = 0 ∧
        R.planes.plane y ≤ LinearMap.ker ((S.zeroBlockCLM k :
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)))

namespace BoundaryEnhancedPlaneSpecWithComparableRadii

variable {R : BoundaryStageReferences Φ st E eta row} {Γ sg eg : ℝ}

theorem prune_eq_augmented (hR : BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg) (a : W.pieceInterior ⊤) :
    R.planes.prune a = augmentedPrune
      (augIntProjCLM.comp ((R.planes.prune a).comp augIntInclCLM)) :=
  eq_augmentedPrune_of_slots _ (R.prune_boundary a) (hR.prune_slot a)

theorem prune_comp_model_eq (hR : BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg) {a : W.pieceInterior ⊤}
    (ha : a ∈ S.stageCentres st) :
    ⇑(R.planes.prune a) ∘ R.planes.model a =
      ⇑(augmentedPrune (augIntProjCLM.comp ((R.planes.prune a).comp
          augIntInclCLM))) ∘
        augmentedModel (augIntProjCLM ∘ R.planes.model a) (S.boundaryList st a)
          (bmBlocks (fun i => S.boundaryCollar.height i a) (S.rho a) (row a) (eta a a)) :=
  (congrArg (fun f : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ]
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) => ⇑f ∘ R.planes.model a)
      (hR.prune_eq_augmented a)).trans
    (congrArg (fun m => ⇑(augmentedPrune (augIntProjCLM.comp
      ((R.planes.prune a).comp augIntInclCLM))) ∘ m) (R.model_eq_augmented ha))

theorem plane_eq_augmented (hR : BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg) {x : _}
    (hx : x ∈ Φ.stageCloud st)
    (hd : DifferentiableAt ℝ (⇑(augIntProjCLM.comp ((R.planes.prune (R.planes.ref ⟨x, hx⟩)).comp
        augIntInclCLM)) ∘ (augIntProjCLM ∘ R.planes.model (R.planes.ref ⟨x, hx⟩)))
      (eta (R.planes.ref ⟨x, hx⟩) (R.planes.pre ⟨x, hx⟩))) :
    R.planes.plane x = LinearMap.range (augDeriv
      (fderiv ℝ (⇑(augIntProjCLM.comp ((R.planes.prune (R.planes.ref ⟨x, hx⟩)).comp
        augIntInclCLM)) ∘ (augIntProjCLM ∘ R.planes.model (R.planes.ref ⟨x, hx⟩)))
        (eta (R.planes.ref ⟨x, hx⟩) (R.planes.pre ⟨x, hx⟩)))
      (augmentedBlockDeriv (S.boundaryList st (R.planes.ref ⟨x, hx⟩)) fun i =>
        fderiv ℝ (bmBlocks (fun i => S.boundaryCollar.height i (R.planes.ref ⟨x, hx⟩))
          (S.rho (R.planes.ref ⟨x, hx⟩)) (row (R.planes.ref ⟨x, hx⟩))
          (eta (R.planes.ref ⟨x, hx⟩) (R.planes.ref ⟨x, hx⟩)) i)
          (eta (R.planes.ref ⟨x, hx⟩) (R.planes.pre ⟨x, hx⟩))) :
        E →ₗ[ℝ] BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) := by
  have ha := R.ref_mem ⟨x, hx⟩
  have hF := fderiv_augmented_pruned (J := S.boundaryList st (R.planes.ref ⟨x, hx⟩))
    (Φb := bmBlocks (fun i => S.boundaryCollar.height i (R.planes.ref ⟨x, hx⟩))
      (S.rho (R.planes.ref ⟨x, hx⟩)) (row (R.planes.ref ⟨x, hx⟩))
      (eta (R.planes.ref ⟨x, hx⟩) (R.planes.ref ⟨x, hx⟩)))
    _ hd fun i _ => differentiableAt_bmBlocks _ (S.rho_pos _).ne' _ _ _ i
  have hK := hR.prune_comp_model_eq ha
  have hc := R.coord_eq _ ha
  rw [R.planes.plane_of_mem hx]
  simp only [hK, hc]
  exact congrArg (fun T : E →L[ℝ] BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) =>
    LinearMap.range (T : E →ₗ[ℝ] BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) hF

theorem input (hR : BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg) {εc σ : ℝ} (hε : 0 < εc)
    (hσ : 0 ≤ σ) (hσε : σ ≤ εc / 10000) (x₀ : W.pieceInterior ⊤) (m : S.MarkerIdx)
    (hm : S.markerStage m = st) {p : W.pieceInterior ⊤} (hp : p ∈ S.markerCore7 m)
    (hvx : S.markerCLM m (Φ.stageProj st (S.boundaryOriginalMap p.val)) =
      S.rho (S.markerCentre m)) :
    ∀ y ∈ Φ.stageCloud st,
      (closedBall y (80 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q) y) ∩
        ball (Φ.stageProj st (S.boundaryOriginalMap p.val)) (8 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q)
            (Φ.stageProj st (S.boundaryOriginalMap p.val)))).Nonempty →
      (LinearMap.ker ((S.markerCLM m :
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ)))ᗮ.starProjection
          y =
        (LinearMap.ker ((S.markerCLM m :
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ)))ᗮ.starProjection
          (Φ.stageProj st (S.boundaryOriginalMap p.val)) ∧
      R.planes.plane y ≤ (LinearMap.ker ((S.markerCLM m :
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ)))ᗮᗮ := by
  intro y hy hmeet
  obtain ⟨z, hz1, hz2⟩ := hmeet
  have hF := hR.full_marker εc σ hε hσ hσε x₀ m hm p hp y hy ⟨z, hz1, hz2⟩
  have hv2 := hF.1.trans hvx.symm
  exact Submodule.starProjection_orthogonal_ker_eq_and_le_of_eq_of_le (H := BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    _ _ hv2 hF.2

theorem zeroBlock_starProjection_eq_zero_and_plane_le_orthogonal_orthogonal (hR : BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg) {εc σ : ℝ} (hε : 0 < εc)
    (hσε : σ ≤ εc / 10000) (x₀ : W.pieceInterior ⊤) (k : S.ZeroIdx) {p : W.pieceInterior ⊤}
    (hx : Φ.stageProj st (S.boundaryOriginalMap p.val) ∈ Φ.stageCloud st)
    (hρp : 200 * S.zeroRadius k / T < S.rho p) :
    ∀ y ∈ Φ.stageCloud st,
      (closedBall y (80 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q) y) ∩
        ball (Φ.stageProj st (S.boundaryOriginalMap p.val)) (8 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q)
            (Φ.stageProj st (S.boundaryOriginalMap p.val)))).Nonempty →
      (LinearMap.ker ((S.zeroBlockCLM k :
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ))))ᗮ.starProjection y = 0 ∧
      R.planes.plane y ≤ (LinearMap.ker ((S.zeroBlockCLM k :
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ))))ᗮᗮ := by
  intro y hy hmeet
  obtain ⟨z, hz1, hz2⟩ := hmeet
  have hZ := hR.zero_block εc σ hε hσε x₀ k p hx hρp y hy ⟨z, hz1, hz2⟩
  exact Submodule.starProjection_orthogonal_ker_eq_zero_and_le_of_le (H := BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    _ _ hZ.1 hZ.2

end BoundaryEnhancedPlaneSpecWithComparableRadii

def BoundaryAugmentedData.EnhancedPlaneSpecWithComparableRadii (D : BoundaryAugmentedData S Φ) (Γ sg eg : Fin 3 → ℝ) :
    Fin 3 → Prop :=
  ![BoundaryEnhancedPlaneSpecWithComparableRadii D.circle (Γ 0) (sg 0) (eg 0),
    BoundaryEnhancedPlaneSpecWithComparableRadii D.edge (Γ 1) (sg 1) (eg 1),
    BoundaryEnhancedPlaneSpecWithComparableRadii D.slim (Γ 2) (sg 2) (eg 2)]

end Spec

section Inhabitant

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM)

private theorem augmentedModel_apply_inr_of_mem_BAUGCv3 {ι κ F : Type*}
    (Φint : F → BlockSpace (fun _ : ι => ℝ²)) (J : Set κ)
    (Φb : κ → F → ℝ × ℝ) (z : F) (i : κ) (hi : i ∈ J) :
    augmentedModel Φint J Φb z (Sum.inr i) = planeBlockEmbed (Φb i z) := by
  simp only [augmentedModel_apply_inr, augmentedBlocks_of_mem _ hi]

private theorem augmentedModel_apply_inr_of_notMem_BAUGCv3 {ι κ F : Type*}
    (Φint : F → BlockSpace (fun _ : ι => ℝ²)) (J : Set κ)
    (Φb : κ → F → ℝ × ℝ) (z : F) (i : κ) (hi : i ∉ J) :
    augmentedModel Φint J Φb z (Sum.inr i) = 0 := by
  simp only [augmentedModel_apply_inr, augmentedBlocks_of_notMem _ hi,
    Pi.zero_apply, map_zero]

theorem exists_boundaryEnhancedPlaneSpec (st : Fin 3) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E)
    (row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ) (Γ sg eg : ℝ) :
    ∃ (Φ : BoundaryInteriorSlots S) (R : BoundaryStageReferences Φ st E eta row),
      BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg ∧ ∀ a, R.planes.model a =
        augmentedModel 0 (S.boundaryList st a)
          (bmBlocks (fun i => S.boundaryCollar.height i a) (S.rho a) (row a) (eta a a)) := by
  let Φ₀ : BoundaryInteriorSlots S :=
    { stageTags := fun _ => {S.scaleTag}
      stageCore := fun _ => ∅
      stageEnlargement := fun _ => ∅
      cutoff := fun _ _ => 0 }
  have hE : ∀ x, x ∉ Φ₀.stageCloud st := fun x ⟨p, hp, _⟩ => Set.notMem_empty p hp
  have hE' : ∀ x, x ∉ Φ₀.stageCloudEnlarged st := fun x ⟨p, hp, _⟩ => Set.notMem_empty p hp
  have hcloud_subset : Φ₀.stageCore st ⊆ Φ₀.stageEnlargement st := subset_refl _
  refine ⟨Φ₀, ?_⟩
  clear_value Φ₀
  let R₀ : BoundaryStageReferences Φ₀ st E eta row :=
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
      model_listed := fun a _ i hi z =>
        augmentedModel_apply_inr_of_mem_BAUGCv3 (ι := S.IntTag) 0
          (S.boundaryList st a)
          (bmBlocks (fun i => S.boundaryCollar.height i a) (S.rho a) (row a) (eta a a)) z i hi
      model_unlisted := fun a _ i hi z =>
        augmentedModel_apply_inr_of_notMem_BAUGCv3 (ι := S.IntTag) 0
          (S.boundaryList st a)
          (bmBlocks (fun i => S.boundaryCollar.height i a) (S.rho a) (row a) (eta a a)) z i hi
      prune_boundary := fun _ _ _ => rfl }
  refine ⟨R₀, ?_, fun _ => rfl⟩
  have hprune_slot : ∀ a v (i : Fin S.boundaryCollar.cusp.count),
      R₀.planes.prune a v (Sum.inr i) = v (Sum.inr i) := fun _ _ _ => rfl
  clear_value R₀
  exact
    { prune_slot := hprune_slot
      cloud_subset := hcloud_subset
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

theorem exists_boundaryEnhancedPlaneSpec_stored (Γ sg eg : Fin 3 → ℝ) :
    (∃ (Φ : BoundaryInteriorSlots S)
      (R : BoundaryStageReferences Φ 0 ℝ² S.circleEta S.circleRow),
        BoundaryEnhancedPlaneSpecWithComparableRadii R (Γ 0) (sg 0) (eg 0)) ∧
    (∃ (Φ : BoundaryInteriorSlots S)
      (R : BoundaryStageReferences Φ 1 ℝ S.edgeEta S.edgeRow),
        BoundaryEnhancedPlaneSpecWithComparableRadii R (Γ 1) (sg 1) (eg 1)) ∧
    ∃ (Φ : BoundaryInteriorSlots S)
      (R : BoundaryStageReferences Φ 2 ℝ S.slimEta S.slimRow),
        BoundaryEnhancedPlaneSpecWithComparableRadii R (Γ 2) (sg 2) (eg 2) := by
  obtain ⟨Φc, Rc, hc, -⟩ := exists_boundaryEnhancedPlaneSpec S 0 S.circleEta
    S.circleRow (Γ 0) (sg 0) (eg 0)
  obtain ⟨Φe, Re, he, -⟩ := exists_boundaryEnhancedPlaneSpec S 1 S.edgeEta
    S.edgeRow (Γ 1) (sg 1) (eg 1)
  obtain ⟨Φs, Rs, hs, -⟩ := exists_boundaryEnhancedPlaneSpec S 2 S.slimEta
    S.slimRow (Γ 2) (sg 2) (eg 2)
  exact ⟨⟨Φc, Rc, hc⟩, ⟨Φe, Re, he⟩, ⟨Φs, Rs, hs⟩⟩

end Inhabitant

end DifferentialGeometry.Geometry.Collapse
