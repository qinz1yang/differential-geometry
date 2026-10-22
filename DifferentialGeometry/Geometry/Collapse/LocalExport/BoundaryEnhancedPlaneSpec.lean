import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedSupplyRows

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

local instance instContinuousSMulPlaneBlock_BAUGCs :
    ContinuousSMul ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
  IsBoundedSMul.continuousSMul

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

def smallBlockFactor_BAUGC : Fin 3 → ℝ :=
  ![1 / 2, 99 / 100, 99 / 100]

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

abbrev MarkerIdx_BAUGC : Type :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  S.family.circle.finite_centres.toFinset ⊕ S.family.slim.finite_centres.toFinset ⊕
    S.family.edgeB.finite_centres.toFinset

def markerTag_BAUGC : S.MarkerIdx_BAUGC → S.IntTag_BAUGA
  | .inl j => .inl j
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr j) => .inr (.inr (.inl j))

def markerCentre_BAUGC : S.MarkerIdx_BAUGC → W.pieceInterior ⊤
  | .inl j => j.1
  | .inr (.inl j) => j.1
  | .inr (.inr j) => j.1

def markerStage_BAUGC : S.MarkerIdx_BAUGC → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 2
  | .inr (.inr _) => 1

def markerCore7_BAUGC (m : S.MarkerIdx_BAUGC) : Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace S.completion.metric
  match m with
  | .inl j => {p | dist p j.1 < 200 * S.rho j.1 ∧ ‖S.circleEta_BIF j.1 p‖ ≤ 7}
  | .inr (.inl j) => {p | dist p j.1 < 1000000 * Δ * S.rho j.1 ∧
      |S.slimEta_BIF j.1 p| ≤ 7 * (100000 * Δ)}
  | .inr (.inr j) => {p | dist p j.1 < 100 * Δ * S.rho j.1 ∧ |S.edgeEta_BIF j.1 p| ≤ 7 * Δ ∧
      S.edgeHeightRaw p ≤ 7 * Δ}

abbrev ZeroIdx_BAUGC : Type :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  S.family.zero.finite_centres.toFinset

def zeroTag_BAUGC (k : S.ZeroIdx_BAUGC) : S.IntTag_BAUGA :=
  .inr (.inr (.inr (.inl k)))

def zeroRadius_BAUGC (k : S.ZeroIdx_BAUGC) : ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius

def markerCLM_BAUGC (m : S.MarkerIdx_BAUGC) :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
    (Sum.inl (S.markerTag_BAUGC m))

def markerBlockCLM_BAUGC (m : S.MarkerIdx_BAUGC) :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] WithLp 2 (ℝ² × ℝ) :=
  blockProjCLM_PLN (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
    (Sum.inl (S.markerTag_BAUGC m))

def zeroBlockCLM_BAUGC (k : S.ZeroIdx_BAUGC) :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] WithLp 2 (ℝ² × ℝ) :=
  blockProjCLM_PLN (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
    (Sum.inl (S.zeroTag_BAUGC k))

def scaleCLM_BAUGC : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
    (Sum.inl S.scaleTag_BAUGA)

def boundaryBlockCLM_BAUGC (i : Fin S.packet.cusp.count) :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] WithLp 2 (ℝ² × ℝ) :=
  blockProjCLM_PLN (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²) (Sum.inr i)

def boundaryMarkerCLM_BAUGC (i : Fin S.packet.cusp.count) :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²) (Sum.inr i)

end BoundarySupplyCore

section Spec

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots_BIF S} {st : Fin 3} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
  {row : W.pieceInterior ⊤ → Fin S.packet.cusp.count → E →L[ℝ] ℝ}

structure BoundaryEnhancedPlaneSpec (R : BoundaryStageReferences_BIF Φ st E eta row)
    (Γ sg eg : ℝ) : Prop where
  prune_slot : ∀ a v (i : Fin S.packet.cusp.count),
    R.planes.prune a v (Sum.inr i) = v (Sum.inr i)
  cloud_subset : Φ.stageCore st ⊆ Φ.stageEnlargement st
  scale_kept : S.scaleTag_BAUGA ∈ Φ.stageTags st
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

theorem eq_augmentedPrune_of_slots_BAUGC {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Kp : BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] BlockSpace (fun _ : ι ⊕ κ => ℝ²))
    (hbd : ∀ v ∈ (augmentedBoundarySubmodule_BC7C :
      Submodule ℝ (BlockSpace (fun _ : ι ⊕ κ => ℝ²))), Kp v = v)
    (hslot : ∀ v i, Kp v (Sum.inr i) = v (Sum.inr i)) :
    Kp = augmentedPrune_BAUGC (augIntProjCLM_BAUGC.comp (Kp.comp augIntInclCLM_BAUGC)) := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun t => ?_
  rcases t with t | i
  · rw [augmentedPrune_apply_inl_BAUGC]
    have hmem : x - augIntInclCLM_BAUGC (augIntProjCLM_BAUGC x) ∈
        (augmentedBoundarySubmodule_BC7C : Submodule ℝ (BlockSpace (fun _ : ι ⊕ κ => ℝ²))) := by
      intro i
      change x (Sum.inl i) - (augIntInclCLM_BAUGC (augIntProjCLM_BAUGC x)) (Sum.inl i) = 0
      rw [augIntInclCLM_apply_inl_BAUGC, augIntProjCLM_apply_BAUGC, sub_self]
    have h2 : Kp x = Kp (augIntInclCLM_BAUGC (augIntProjCLM_BAUGC x)) +
        (x - augIntInclCLM_BAUGC (augIntProjCLM_BAUGC x)) := by
      rw [← hbd _ hmem, ← map_add, add_sub_cancel]
    rw [h2, PiLp.add_apply, PiLp.sub_apply, augIntInclCLM_apply_inl_BAUGC,
      augIntProjCLM_apply_BAUGC, sub_self, add_zero]
    rfl
  · rw [hslot, augmentedPrune_apply_inr_BAUGC]

namespace BoundaryEnhancedPlaneSpec

variable {R : BoundaryStageReferences_BIF Φ st E eta row} {Γ sg eg : ℝ}

theorem prune_eq_augmented_BAUGC (hR : BoundaryEnhancedPlaneSpec R Γ sg eg) (a : W.pieceInterior ⊤) :
    R.planes.prune a = augmentedPrune_BAUGC
      (augIntProjCLM_BAUGC.comp ((R.planes.prune a).comp augIntInclCLM_BAUGC)) :=
  eq_augmentedPrune_of_slots_BAUGC _ (R.prune_boundary a) (hR.prune_slot a)

theorem prune_comp_model_eq_BAUGC (hR : BoundaryEnhancedPlaneSpec R Γ sg eg) {a : W.pieceInterior ⊤}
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

theorem plane_eq_augmented_BAUGC (hR : BoundaryEnhancedPlaneSpec R Γ sg eg) {x : _}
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

theorem gaf03_input_BAUGC (hR : BoundaryEnhancedPlaneSpec R Γ sg eg) {εc σ : ℝ} (hε : 0 < εc)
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

theorem zsp01_input_BAUGC (hR : BoundaryEnhancedPlaneSpec R Γ sg eg) {εc σ : ℝ} (hε : 0 < εc)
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

end BoundaryEnhancedPlaneSpec

def BoundaryAugmentedData.EnhancedPlaneSpec (D : BoundaryAugmentedData S Φ) (Γ sg eg : Fin 3 → ℝ) :
    Fin 3 → Prop :=
  ![BoundaryEnhancedPlaneSpec D.circle (Γ 0) (sg 0) (eg 0),
    BoundaryEnhancedPlaneSpec D.edge (Γ 1) (sg 1) (eg 1),
    BoundaryEnhancedPlaneSpec D.slim (Γ 2) (sg 2) (eg 2)]

end Spec

section Inhabitant

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM)

theorem exists_boundaryEnhancedPlaneSpec_BAUGC (st : Fin 3) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E)
    (row : W.pieceInterior ⊤ → Fin S.packet.cusp.count → E →L[ℝ] ℝ) (Γ sg eg : ℝ) :
    ∃ (Φ : BoundaryInteriorSlots_BIF S) (R : BoundaryStageReferences_BIF Φ st E eta row),
      BoundaryEnhancedPlaneSpec R Γ sg eg ∧ ∀ a, R.planes.model a =
        augmentedModel_BAUGC 0 (S.boundaryList_BIF st a)
          (bmBlocks_BAUGC (fun i => S.packet.height i a) (S.rho a) (row a) (eta a a)) := by
  let Φ₀ : BoundaryInteriorSlots_BIF S :=
    { stageTags := fun _ => {S.scaleTag_BAUGA}
      stageCore := fun _ => ∅
      stageEnlargement := fun _ => ∅
      cutoff := fun _ _ => 0 }
  have hE : ∀ x, x ∉ Φ₀.stageCloud st := fun x ⟨p, hp, _⟩ => Set.notMem_empty p hp
  have hE' : ∀ x, x ∉ Φ₀.stageCloudEnlarged st := fun x ⟨p, hp, _⟩ => Set.notMem_empty p hp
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
      model_listed := fun a _ i hi z => by
        simp only [augmentedModel_apply_inr_BAUGC, augmentedBlocks_of_mem_BAUGC _ hi]
        rfl
      model_unlisted := fun a _ i hi z => by
        simp only [augmentedModel_apply_inr_BAUGC, augmentedBlocks_of_notMem_BAUGC _ hi,
          Pi.zero_apply, map_zero]
      prune_boundary := fun _ _ _ => rfl }
  refine ⟨Φ₀, R₀, ?_, fun _ => rfl⟩
  exact
    { prune_slot := fun _ _ _ => rfl
      cloud_subset := subset_refl _
      scale_kept := Finset.mem_singleton_self _
      dimension := fun x hx => (hE x hx).elim
      cloudy := fun _ _ x hx => (hE x hx).elim
      normal := fun x hx => (hE x hx).elim
      small_pp := fun x hx => (hE x hx).elim
      scale_zero := fun _ x hx => (hE x hx).elim
      small_block := fun x hx => (hE x hx).elim
      full_marker := fun _ _ _ _ _ _ _ _ _ _ y hy => (hE y hy).elim
      zero_block := fun _ _ _ _ _ _ _ hx => (hE _ hx).elim }

theorem exists_boundaryEnhancedPlaneSpec_stored_BAUGC (Γ sg eg : Fin 3 → ℝ) :
    (∃ (Φ : BoundaryInteriorSlots_BIF S)
      (R : BoundaryStageReferences_BIF Φ 0 ℝ² S.circleEta_BIF S.circleRow_BIF),
        BoundaryEnhancedPlaneSpec R (Γ 0) (sg 0) (eg 0)) ∧
    (∃ (Φ : BoundaryInteriorSlots_BIF S)
      (R : BoundaryStageReferences_BIF Φ 1 ℝ S.edgeEta_BIF S.edgeRow_BIF),
        BoundaryEnhancedPlaneSpec R (Γ 1) (sg 1) (eg 1)) ∧
    ∃ (Φ : BoundaryInteriorSlots_BIF S)
      (R : BoundaryStageReferences_BIF Φ 2 ℝ S.slimEta_BIF S.slimRow_BIF),
        BoundaryEnhancedPlaneSpec R (Γ 2) (sg 2) (eg 2) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Φc, Rc, hc, -⟩ := exists_boundaryEnhancedPlaneSpec_BAUGC S 0 S.circleEta_BIF
      S.circleRow_BIF (Γ 0) (sg 0) (eg 0)
    exact ⟨Φc, Rc, hc⟩
  · obtain ⟨Φe, Re, he, -⟩ := exists_boundaryEnhancedPlaneSpec_BAUGC S 1 S.edgeEta_BIF
      S.edgeRow_BIF (Γ 1) (sg 1) (eg 1)
    exact ⟨Φe, Re, he⟩
  · obtain ⟨Φs, Rs, hs, -⟩ := exists_boundaryEnhancedPlaneSpec_BAUGC S 2 S.slimEta_BIF
      S.slimRow_BIF (Γ 2) (sg 2) (eg 2)
    exact ⟨Φs, Rs, hs⟩

end Inhabitant

end DifferentialGeometry.Geometry.Collapse
