import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEnhancedPlaneSpec
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryActualSlotV2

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

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

local instance instContinuousSMulPlaneBlock_BAUGCv3 :
    ContinuousSMul ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
  IsBoundedSMul.continuousSMul

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section Spec

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots_BIF S} {st : Fin 3} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
  {row : W.pieceInterior ⊤ → Fin S.packet.cusp.count → E →L[ℝ] ℝ}

structure BoundaryEnhancedPlaneSpecV3 (R : BoundaryStageReferences_BIF Φ st E eta row)
    (Γ sg eg : ℝ) : Prop where
  prune_slot : ∀ a v (i : Fin S.packet.cusp.count),
    R.planes.prune a v (Sum.inr i) = v (Sum.inr i)
  cloud_subset : Φ.stageCore st ⊆ Φ.stageEnlargement st
  radius_mcb : ∀ sel : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →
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
  cloudy : ∀ sel : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →
      W.pieceInterior ⊤,
    (∀ x ∈ Φ.stageCloudEnlarged st, Φ.stageProj st (S.boundaryOriginalMap (sel x).val) = x) →
    ∀ x ∈ Φ.stageCloud st,
      hausdorffEDist (Φ.stageCloudEnlarged st ∩ ball x (sg * S.rho (sel x) / Γ))
        ((AffineSubspace.mk' x (R.planes.plane x) :
            Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))) ∩
          ball x (sg * S.rho (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * S.rho (sel x)))
  normal : ∀ x ∈ Φ.stageCloud st, ∀ q : W.pieceInterior ⊤,
    Φ.stageProj st (S.boundaryOriginalMap q.val) = x →
    ∀ v : TangentSpace W.model q.val,
      ‖(R.planes.plane x)ᗮ.starProjection (Φ.stageProj st
          (mvfderiv W.model S.boundaryOriginalMap q.val v))‖ ≤
        eg * Real.sqrt (g.inner q.val v v)
  small_pp : ∀ x ∈ Φ.stageCloud st, ∀ q : W.pieceInterior ⊤,
    Φ.stageProj st (S.boundaryOriginalMap q.val) = x →
    ∀ m : S.MarkerIdx_BAUGC, S.rho (S.markerCentre_BAUGC m) < S.rho q / 5 →
      R.planes.plane x ≤ LinearMap.ker ((S.markerCLM_BAUGC m :
          BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →ₗ[ℝ] ℝ))
  scale_zero : st = 0 → ∀ x ∈ Φ.stageCloud st,
    R.planes.plane x ≤ LinearMap.ker ((S.scaleCLM_BAUGC :
        BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →ₗ[ℝ] ℝ))
  small_block : ∀ x (hx : x ∈ Φ.stageCloud st) (m : S.MarkerIdx_BAUGC),
    S.rho (S.markerCentre_BAUGC m) ≤ smallBlockFactor_BAUGC st * S.rho (R.planes.ref ⟨x, hx⟩) →
      R.planes.plane x ≤ LinearMap.ker ((S.markerBlockCLM_BAUGC m :
          BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)))
  full_marker : ∀ εc σ : ℝ, 0 < εc → 0 ≤ σ → σ ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
    (m : S.MarkerIdx_BAUGC), S.markerStage_BAUGC m = st → ∀ p ∈ S.markerCore7_BAUGC m,
    ∀ y ∈ Φ.stageCloud st,
      (closedBall y (80 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q) y) ∩
        ball (Φ.stageProj st (S.boundaryOriginalMap p.val)) (8 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q)
            (Φ.stageProj st (S.boundaryOriginalMap p.val)))).Nonempty →
      S.markerCLM_BAUGC m y = S.rho (S.markerCentre_BAUGC m) ∧
        R.planes.plane y ≤ LinearMap.ker ((S.markerCLM_BAUGC m :
          BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →ₗ[ℝ] ℝ))
  zero_block : ∀ εc σ : ℝ, 0 < εc → σ ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
    (k : S.ZeroIdx_BAUGC) (p : W.pieceInterior ⊤),
    Φ.stageProj st (S.boundaryOriginalMap p.val) ∈ Φ.stageCloud st →
    200 * S.zeroRadius_BAUGC k / T < S.rho p →
    ∀ y ∈ Φ.stageCloud st,
      (closedBall y (80 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q) y) ∩
        ball (Φ.stageProj st (S.boundaryOriginalMap p.val)) (8 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q)
            (Φ.stageProj st (S.boundaryOriginalMap p.val)))).Nonempty →
      S.zeroBlockCLM_BAUGC k y = 0 ∧
        R.planes.plane y ≤ LinearMap.ker ((S.zeroBlockCLM_BAUGC k :
          BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)))

namespace BoundaryEnhancedPlaneSpecV3

variable {R : BoundaryStageReferences_BIF Φ st E eta row} {Γ sg eg : ℝ}

theorem prune_eq_augmented_BAUGC (hR : BoundaryEnhancedPlaneSpecV3 R Γ sg eg) (a : W.pieceInterior ⊤) :
    R.planes.prune a = augmentedPrune_BAUGC
      (augIntProjCLM_BAUGC.comp ((R.planes.prune a).comp augIntInclCLM_BAUGC)) :=
  eq_augmentedPrune_of_slots_BAUGC _ (R.prune_boundary a) (hR.prune_slot a)

theorem prune_comp_model_eq_BAUGC (hR : BoundaryEnhancedPlaneSpecV3 R Γ sg eg) {a : W.pieceInterior ⊤}
    (ha : a ∈ S.stageCentres_BIF st) :
    ⇑(R.planes.prune a) ∘ R.planes.model a =
      ⇑(augmentedPrune_BAUGC (augIntProjCLM_BAUGC.comp ((R.planes.prune a).comp
          augIntInclCLM_BAUGC))) ∘
        augmentedModel_BAUGC (augIntProjCLM_BAUGC ∘ R.planes.model a) (S.boundaryList_BIF st a)
          (bmBlocks_BAUGC (fun i => S.packet.height i a) (S.rho a) (row a) (eta a a)) :=
  (congrArg (fun f : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ]
      BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) => ⇑f ∘ R.planes.model a)
      (hR.prune_eq_augmented_BAUGC a)).trans
    (congrArg (fun m => ⇑(augmentedPrune_BAUGC (augIntProjCLM_BAUGC.comp
      ((R.planes.prune a).comp augIntInclCLM_BAUGC))) ∘ m) (R.model_eq_augmented_BAUGC ha))

theorem plane_eq_augmented_BAUGC (hR : BoundaryEnhancedPlaneSpecV3 R Γ sg eg) {x : _}
    (hx : x ∈ Φ.stageCloud st)
    (hd : DifferentiableAt ℝ (⇑(augIntProjCLM_BAUGC.comp ((R.planes.prune (R.planes.ref ⟨x, hx⟩)).comp
        augIntInclCLM_BAUGC)) ∘ (augIntProjCLM_BAUGC ∘ R.planes.model (R.planes.ref ⟨x, hx⟩)))
      (eta (R.planes.ref ⟨x, hx⟩) (R.planes.pre ⟨x, hx⟩))) :
    R.planes.plane x = LinearMap.range (augDeriv_BAUGC
      (fderiv ℝ (⇑(augIntProjCLM_BAUGC.comp ((R.planes.prune (R.planes.ref ⟨x, hx⟩)).comp
        augIntInclCLM_BAUGC)) ∘ (augIntProjCLM_BAUGC ∘ R.planes.model (R.planes.ref ⟨x, hx⟩)))
        (eta (R.planes.ref ⟨x, hx⟩) (R.planes.pre ⟨x, hx⟩)))
      (augmentedBlockDeriv_BAUGC (S.boundaryList_BIF st (R.planes.ref ⟨x, hx⟩)) fun i =>
        fderiv ℝ (bmBlocks_BAUGC (fun i => S.packet.height i (R.planes.ref ⟨x, hx⟩))
          (S.rho (R.planes.ref ⟨x, hx⟩)) (row (R.planes.ref ⟨x, hx⟩))
          (eta (R.planes.ref ⟨x, hx⟩) (R.planes.ref ⟨x, hx⟩)) i)
          (eta (R.planes.ref ⟨x, hx⟩) (R.planes.pre ⟨x, hx⟩))) :
        E →ₗ[ℝ] BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) := by
  have ha := R.ref_mem ⟨x, hx⟩
  have hF := fderiv_augmented_pruned_BAUGC (J := S.boundaryList_BIF st (R.planes.ref ⟨x, hx⟩))
    (Φb := bmBlocks_BAUGC (fun i => S.packet.height i (R.planes.ref ⟨x, hx⟩))
      (S.rho (R.planes.ref ⟨x, hx⟩)) (row (R.planes.ref ⟨x, hx⟩))
      (eta (R.planes.ref ⟨x, hx⟩) (R.planes.ref ⟨x, hx⟩)))
    _ hd fun i _ => differentiableAt_bmBlocks_BAUGC _ (S.rho_pos _).ne' _ _ _ i
  have hK := hR.prune_comp_model_eq_BAUGC ha
  have hc := R.coord_eq _ ha
  rw [R.planes.plane_of_mem hx]
  simp only [hK, hc]
  exact congrArg (fun T : E →L[ℝ] BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) =>
    LinearMap.range (T : E →ₗ[ℝ] BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))) hF

theorem gaf03_input_BAUGC (hR : BoundaryEnhancedPlaneSpecV3 R Γ sg eg) {εc σ : ℝ} (hε : 0 < εc)
    (hσ : 0 ≤ σ) (hσε : σ ≤ εc / 10000) (x₀ : W.pieceInterior ⊤) (m : S.MarkerIdx_BAUGC)
    (hm : S.markerStage_BAUGC m = st) {p : W.pieceInterior ⊤} (hp : p ∈ S.markerCore7_BAUGC m)
    (hvx : S.markerCLM_BAUGC m (Φ.stageProj st (S.boundaryOriginalMap p.val)) =
      S.rho (S.markerCentre_BAUGC m)) :
    ∀ y ∈ Φ.stageCloud st,
      (closedBall y (80 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q) y) ∩
        ball (Φ.stageProj st (S.boundaryOriginalMap p.val)) (8 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q)
            (Φ.stageProj st (S.boundaryOriginalMap p.val)))).Nonempty →
      (LinearMap.ker ((S.markerCLM_BAUGC m :
          BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →ₗ[ℝ] ℝ)))ᗮ.starProjection
          y =
        (LinearMap.ker ((S.markerCLM_BAUGC m :
          BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →ₗ[ℝ] ℝ)))ᗮ.starProjection
          (Φ.stageProj st (S.boundaryOriginalMap p.val)) ∧
      R.planes.plane y ≤ (LinearMap.ker ((S.markerCLM_BAUGC m :
          BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →ₗ[ℝ] ℝ)))ᗮᗮ := by
  intro y hy hmeet
  obtain ⟨z, hz1, hz2⟩ := hmeet
  have hF := hR.full_marker εc σ hε hσ hσε x₀ m hm p hp y hy ⟨z, hz1, hz2⟩
  have hv2 := hF.1.trans hvx.symm
  exact markerLine_input_PLN (H := BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))
    _ _ hv2 hF.2

theorem zsp01_input_BAUGC (hR : BoundaryEnhancedPlaneSpecV3 R Γ sg eg) {εc σ : ℝ} (hε : 0 < εc)
    (hσε : σ ≤ εc / 10000) (x₀ : W.pieceInterior ⊤) (k : S.ZeroIdx_BAUGC) {p : W.pieceInterior ⊤}
    (hx : Φ.stageProj st (S.boundaryOriginalMap p.val) ∈ Φ.stageCloud st)
    (hρp : 200 * S.zeroRadius_BAUGC k / T < S.rho p) :
    ∀ y ∈ Φ.stageCloud st,
      (closedBall y (80 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q) y) ∩
        ball (Φ.stageProj st (S.boundaryOriginalMap p.val)) (8 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q)
            (Φ.stageProj st (S.boundaryOriginalMap p.val)))).Nonempty →
      (LinearMap.ker ((S.zeroBlockCLM_BAUGC k :
          BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ))))ᗮ.starProjection y = 0 ∧
      R.planes.plane y ≤ (LinearMap.ker ((S.zeroBlockCLM_BAUGC k :
          BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ))))ᗮᗮ := by
  intro y hy hmeet
  obtain ⟨z, hz1, hz2⟩ := hmeet
  have hZ := hR.zero_block εc σ hε hσε x₀ k p hx hρp y hy ⟨z, hz1, hz2⟩
  exact zeroBlock_input_PLN (H := BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))
    _ _ hZ.1 hZ.2

end BoundaryEnhancedPlaneSpecV3

def BoundaryAugmentedData.EnhancedPlaneSpecV3 (D : BoundaryAugmentedData S Φ) (Γ sg eg : Fin 3 → ℝ) :
    Fin 3 → Prop :=
  ![BoundaryEnhancedPlaneSpecV3 D.circle (Γ 0) (sg 0) (eg 0),
    BoundaryEnhancedPlaneSpecV3 D.edge (Γ 1) (sg 1) (eg 1),
    BoundaryEnhancedPlaneSpecV3 D.slim (Γ 2) (sg 2) (eg 2)]

end Spec

section Inhabitant

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM)

private theorem augmentedModel_apply_inr_of_mem_BAUGCv3 {ι κ F : Type*}
    (Φint : F → BlockSpace (fun _ : ι => ℝ²)) (J : Set κ)
    (Φb : κ → F → ℝ × ℝ) (z : F) (i : κ) (hi : i ∈ J) :
    augmentedModel_BAUGC Φint J Φb z (Sum.inr i) = planeBlockEmbed_BAUGA (Φb i z) := by
  simp only [augmentedModel_apply_inr_BAUGC, augmentedBlocks_of_mem_BAUGC _ hi]

private theorem augmentedModel_apply_inr_of_notMem_BAUGCv3 {ι κ F : Type*}
    (Φint : F → BlockSpace (fun _ : ι => ℝ²)) (J : Set κ)
    (Φb : κ → F → ℝ × ℝ) (z : F) (i : κ) (hi : i ∉ J) :
    augmentedModel_BAUGC Φint J Φb z (Sum.inr i) = 0 := by
  simp only [augmentedModel_apply_inr_BAUGC, augmentedBlocks_of_notMem_BAUGC _ hi,
    Pi.zero_apply, map_zero]

theorem exists_boundaryEnhancedPlaneSpecV3_BAUGC (st : Fin 3) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E)
    (row : W.pieceInterior ⊤ → Fin S.packet.cusp.count → E →L[ℝ] ℝ) (Γ sg eg : ℝ) :
    ∃ (Φ : BoundaryInteriorSlots_BIF S) (R : BoundaryStageReferences_BIF Φ st E eta row),
      BoundaryEnhancedPlaneSpecV3 R Γ sg eg ∧ ∀ a, R.planes.model a =
        augmentedModel_BAUGC 0 (S.boundaryList_BIF st a)
          (bmBlocks_BAUGC (fun i => S.packet.height i a) (S.rho a) (row a) (eta a a)) := by
  let Φ₀ : BoundaryInteriorSlots_BIF S :=
    { stageTags := fun _ => {S.scaleTag_BAUGA}
      stageCore := fun _ => ∅
      stageEnlargement := fun _ => ∅
      cutoff := fun _ _ => 0 }
  have hE : ∀ x, x ∉ Φ₀.stageCloud st := fun x ⟨p, hp, _⟩ => Set.notMem_empty p hp
  have hE' : ∀ x, x ∉ Φ₀.stageCloudEnlarged st := fun x ⟨p, hp, _⟩ => Set.notMem_empty p hp
  have hcloud_subset : Φ₀.stageCore st ⊆ Φ₀.stageEnlargement st := subset_refl _
  refine ⟨Φ₀, ?_⟩
  clear_value Φ₀
  let R₀ : BoundaryStageReferences_BIF Φ₀ st E eta row :=
    { planes :=
        { rpre := fun x => (hE' x.1 x.2).elim
          pre := fun x => (hE x.1 x.2).elim
          ref := fun x => (hE x.1 x.2).elim
          model := fun a => augmentedModel_BAUGC 0 (S.boundaryList_BIF st a)
            (bmBlocks_BAUGC (fun i => S.packet.height i a) (S.rho a) (row a) (eta a a))
          prune := fun _ => ContinuousLinearMap.id ℝ _
          coord := eta }
      ref_mem := fun x => (hE x.1 x.2).elim
      coord_eq := fun _ _ => rfl
      rpre_spec := fun x => (hE' x.1 x.2).elim
      pre_spec := fun x => (hE x.1 x.2).elim
      model_listed := fun a _ i hi z =>
        augmentedModel_apply_inr_of_mem_BAUGCv3 (ι := S.IntTag_BAUGA) 0
          (S.boundaryList_BIF st a)
          (bmBlocks_BAUGC (fun i => S.packet.height i a) (S.rho a) (row a) (eta a a)) z i hi
      model_unlisted := fun a _ i hi z =>
        augmentedModel_apply_inr_of_notMem_BAUGCv3 (ι := S.IntTag_BAUGA) 0
          (S.boundaryList_BIF st a)
          (bmBlocks_BAUGC (fun i => S.packet.height i a) (S.rho a) (row a) (eta a a)) z i hi
      prune_boundary := fun _ _ _ => rfl }
  refine ⟨R₀, ?_, fun _ => rfl⟩
  have hprune_slot : ∀ a v (i : Fin S.packet.cusp.count),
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

theorem exists_boundaryEnhancedPlaneSpecV3_stored_BAUGC (Γ sg eg : Fin 3 → ℝ) :
    (∃ (Φ : BoundaryInteriorSlots_BIF S)
      (R : BoundaryStageReferences_BIF Φ 0 ℝ² S.circleEta_BIF S.circleRow_BIF),
        BoundaryEnhancedPlaneSpecV3 R (Γ 0) (sg 0) (eg 0)) ∧
    (∃ (Φ : BoundaryInteriorSlots_BIF S)
      (R : BoundaryStageReferences_BIF Φ 1 ℝ S.edgeEta_BIF S.edgeRow_BIF),
        BoundaryEnhancedPlaneSpecV3 R (Γ 1) (sg 1) (eg 1)) ∧
    ∃ (Φ : BoundaryInteriorSlots_BIF S)
      (R : BoundaryStageReferences_BIF Φ 2 ℝ S.slimEta_BIF S.slimRow_BIF),
        BoundaryEnhancedPlaneSpecV3 R (Γ 2) (sg 2) (eg 2) := by
  obtain ⟨Φc, Rc, hc, -⟩ := exists_boundaryEnhancedPlaneSpecV3_BAUGC S 0 S.circleEta_BIF
    S.circleRow_BIF (Γ 0) (sg 0) (eg 0)
  obtain ⟨Φe, Re, he, -⟩ := exists_boundaryEnhancedPlaneSpecV3_BAUGC S 1 S.edgeEta_BIF
    S.edgeRow_BIF (Γ 1) (sg 1) (eg 1)
  obtain ⟨Φs, Rs, hs, -⟩ := exists_boundaryEnhancedPlaneSpecV3_BAUGC S 2 S.slimEta_BIF
    S.slimRow_BIF (Γ 2) (sg 2) (eg 2)
  exact ⟨⟨Φc, Rc, hc⟩, ⟨Φe, Re, he⟩, ⟨Φs, Rs, hs⟩⟩

end Inhabitant

end DifferentialGeometry.Geometry.Collapse
