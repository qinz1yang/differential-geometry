module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedSupplyRows
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.References
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanProduct
public import DifferentialGeometry.Analysis.InnerProductSpace.Projection

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

abbrev MarkerIdx : Type :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  S.family.circle.finite_centres.toFinset ⊕ S.family.slim.finite_centres.toFinset ⊕
    S.family.edgeB.finite_centres.toFinset

def markerTag : S.MarkerIdx → S.IntTag
  | .inl j => .inl j
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr j) => .inr (.inr (.inl j))

def markerCentre : S.MarkerIdx → W.pieceInterior ⊤
  | .inl j => j.1
  | .inr (.inl j) => j.1
  | .inr (.inr j) => j.1

def markerStage : S.MarkerIdx → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 2
  | .inr (.inr _) => 1

def markerCore7 (m : S.MarkerIdx) : Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace S.completion.metric
  match m with
  | .inl j => {p | dist p j.1 < 200 * S.rho j.1 ∧ ‖S.circleEta j.1 p‖ ≤ 7}
  | .inr (.inl j) => {p | dist p j.1 < 1000000 * Δ * S.rho j.1 ∧
      |S.slimEta j.1 p| ≤ 7 * (100000 * Δ)}
  | .inr (.inr j) => {p | dist p j.1 < 100 * Δ * S.rho j.1 ∧ |S.edgeEta j.1 p| ≤ 7 * Δ ∧
      S.edgeHeightRaw p ≤ 7 * Δ}

abbrev ZeroIdx : Type :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  S.family.zero.finite_centres.toFinset

def zeroTag (k : S.ZeroIdx) : S.IntTag :=
  .inr (.inr (.inr (.inl k)))

def zeroRadius (k : S.ZeroIdx) : ℝ :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  (S.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius

def markerCLM (m : S.MarkerIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
    (Sum.inl (S.markerTag m))

def markerBlockCLM (m : S.MarkerIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] WithLp 2 (ℝ² × ℝ) :=
  blockProjCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
    (Sum.inl (S.markerTag m))

def zeroBlockCLM (k : S.ZeroIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] WithLp 2 (ℝ² × ℝ) :=
  blockProjCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
    (Sum.inl (S.zeroTag k))

def scaleCLM : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
    (Sum.inl S.scaleTag)

def boundaryBlockCLM (i : Fin S.boundaryCollar.cusp.count) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] WithLp 2 (ℝ² × ℝ) :=
  blockProjCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) (Sum.inr i)

def boundaryMarkerCLM (i : Fin S.boundaryCollar.cusp.count) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) (Sum.inr i)

end BoundarySupplyCore

section Spec

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {st : Fin 3} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
  {row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ}

structure BoundaryEnhancedPlaneSpec (R : BoundaryStageReferences Φ st E eta row)
    (Γ sg eg : ℝ) : Prop where
  prune_slot : ∀ a v (i : Fin S.boundaryCollar.cusp.count),
    R.planes.prune a v (Sum.inr i) = v (Sum.inr i)
  cloud_subset : Φ.stageCore st ⊆ Φ.stageEnlargement st
  scale_kept : S.scaleTag ∈ Φ.stageTags st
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

theorem eq_augmentedPrune_of_slots {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Kp : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²))
    (hbd : ∀ v ∈ (augmentedBoundarySubmodule :
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²))), Kp v = v)
    (hslot : ∀ v i, Kp v (Sum.inr i) = v (Sum.inr i)) :
    Kp = augmentedPrune (augIntProjCLM.comp (Kp.comp augIntInclCLM)) := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun t => ?_
  rcases t with t | i
  · rw [augmentedPrune_apply_inl]
    have hmem : x - augIntInclCLM (augIntProjCLM x) ∈
        (augmentedBoundarySubmodule : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²))) := by
      intro i
      change x (Sum.inl i) - (augIntInclCLM (augIntProjCLM x)) (Sum.inl i) = 0
      rw [augIntInclCLM_apply_inl, augIntProjCLM_apply, sub_self]
    have h2 : Kp x = Kp (augIntInclCLM (augIntProjCLM x)) +
        (x - augIntInclCLM (augIntProjCLM x)) := by
      rw [← hbd _ hmem, ← map_add, add_sub_cancel]
    rw [h2, PiLp.add_apply, PiLp.sub_apply, augIntInclCLM_apply_inl,
      augIntProjCLM_apply, sub_self, add_zero]
    rfl
  · rw [hslot, augmentedPrune_apply_inr]

namespace BoundaryEnhancedPlaneSpec

variable {R : BoundaryStageReferences Φ st E eta row} {Γ sg eg : ℝ}

theorem prune_eq_augmented_of_prune_slot
    (hprune_slot : ∀ a v (i : Fin S.boundaryCollar.cusp.count),
      R.planes.prune a v (Sum.inr i) = v (Sum.inr i))
    (a : W.pieceInterior ⊤) :
    R.planes.prune a = augmentedPrune
      (augIntProjCLM.comp ((R.planes.prune a).comp augIntInclCLM)) :=
  eq_augmentedPrune_of_slots _ (R.prune_boundary a) (hprune_slot a)

theorem prune_comp_model_eq_of_prune_slot
    (hprune_slot : ∀ a v (i : Fin S.boundaryCollar.cusp.count),
      R.planes.prune a v (Sum.inr i) = v (Sum.inr i))
    {a : W.pieceInterior ⊤} (ha : a ∈ S.stageCentres st) :
    ⇑(R.planes.prune a) ∘ R.planes.model a =
      ⇑(augmentedPrune (augIntProjCLM.comp ((R.planes.prune a).comp
          augIntInclCLM))) ∘
        augmentedModel (augIntProjCLM ∘ R.planes.model a) (S.boundaryList st a)
          (bmBlocks (fun i => S.boundaryCollar.height i a) (S.rho a) (row a) (eta a a)) :=
  (congrArg (fun f : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ]
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) => ⇑f ∘ R.planes.model a)
      (prune_eq_augmented_of_prune_slot hprune_slot a)).trans
    (congrArg (fun m => ⇑(augmentedPrune (augIntProjCLM.comp
      ((R.planes.prune a).comp augIntInclCLM))) ∘ m) (R.model_eq_augmented ha))

theorem plane_eq_augmented_of_prune_slot
    (hprune_slot : ∀ a v (i : Fin S.boundaryCollar.cusp.count),
      R.planes.prune a v (Sum.inr i) = v (Sum.inr i)) {x : _}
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
  have hK := prune_comp_model_eq_of_prune_slot hprune_slot ha
  have hc := R.coord_eq _ ha
  rw [R.planes.plane_of_mem hx]
  simp only [hK, hc]
  exact congrArg (fun T : E →L[ℝ] BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) =>
    LinearMap.range (T : E →ₗ[ℝ] BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) hF

theorem input_of_full_marker
    (hfull_marker : ∀ εc σ : ℝ, 0 < εc → 0 ≤ σ → σ ≤ εc / 10000 →
      ∀ (x₀ : W.pieceInterior ⊤) (m : S.MarkerIdx), S.markerStage m = st →
      ∀ p ∈ S.markerCore7 m, ∀ y ∈ Φ.stageCloud st,
      (closedBall y (80 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q) y) ∩
        ball (Φ.stageProj st (S.boundaryOriginalMap p.val)) (8 * εc⁻¹ *
          R.planes.radius x₀ σ (fun q : W.pieceInterior ⊤ => S.rho q)
            (Φ.stageProj st (S.boundaryOriginalMap p.val)))).Nonempty →
      S.markerCLM m y = S.rho (S.markerCentre m) ∧
        R.planes.plane y ≤ LinearMap.ker ((S.markerCLM m :
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ)))
    {εc σ : ℝ} (hε : 0 < εc)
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
  have hF := hfull_marker εc σ hε hσ hσε x₀ m hm p hp y hy ⟨z, hz1, hz2⟩
  have hv2 := hF.1.trans hvx.symm
  exact Submodule.starProjection_orthogonal_ker_eq_and_le_of_eq_of_le (H := BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    _ _ hv2 hF.2

theorem zeroBlock_starProjection_eq_zero_and_plane_le_orthogonal_orthogonal_of_zero_block
    (hzero_block : ∀ εc σ : ℝ, 0 < εc → σ ≤ εc / 10000 →
      ∀ (x₀ : W.pieceInterior ⊤) (k : S.ZeroIdx) (p : W.pieceInterior ⊤),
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
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ))))
    {εc σ : ℝ} (hε : 0 < εc)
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
  have hZ := hzero_block εc σ hε hσε x₀ k p hx hρp y hy ⟨z, hz1, hz2⟩
  exact Submodule.starProjection_orthogonal_ker_eq_zero_and_le_of_le (H := BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    _ _ hZ.1 hZ.2

theorem prune_eq_augmented (hR : BoundaryEnhancedPlaneSpec R Γ sg eg) (a : W.pieceInterior ⊤) :
    R.planes.prune a = augmentedPrune
      (augIntProjCLM.comp ((R.planes.prune a).comp augIntInclCLM)) :=
  prune_eq_augmented_of_prune_slot hR.prune_slot a

theorem prune_comp_model_eq (hR : BoundaryEnhancedPlaneSpec R Γ sg eg) {a : W.pieceInterior ⊤}
    (ha : a ∈ S.stageCentres st) :
    ⇑(R.planes.prune a) ∘ R.planes.model a =
      ⇑(augmentedPrune (augIntProjCLM.comp ((R.planes.prune a).comp
          augIntInclCLM))) ∘
        augmentedModel (augIntProjCLM ∘ R.planes.model a) (S.boundaryList st a)
          (bmBlocks (fun i => S.boundaryCollar.height i a) (S.rho a) (row a) (eta a a)) :=
  prune_comp_model_eq_of_prune_slot hR.prune_slot ha

theorem plane_eq_augmented (hR : BoundaryEnhancedPlaneSpec R Γ sg eg) {x : _}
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
        E →ₗ[ℝ] BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  plane_eq_augmented_of_prune_slot hR.prune_slot hx hd

theorem input (hR : BoundaryEnhancedPlaneSpec R Γ sg eg) {εc σ : ℝ} (hε : 0 < εc)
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
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ)))ᗮᗮ :=
  input_of_full_marker hR.full_marker hε hσ hσε x₀ m hm hp hvx

theorem zeroBlock_starProjection_eq_zero_and_plane_le_orthogonal_orthogonal (hR : BoundaryEnhancedPlaneSpec R Γ sg eg) {εc σ : ℝ} (hε : 0 < εc)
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
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ))))ᗮᗮ :=
  zeroBlock_starProjection_eq_zero_and_plane_le_orthogonal_orthogonal_of_zero_block hR.zero_block hε hσε x₀ k hx hρp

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

theorem exists_boundaryEnhancedPlaneSpecWithScaleKept (st : Fin 3) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E)
    (row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ) (Γ sg eg : ℝ) :
    ∃ (Φ : BoundaryInteriorSlots S) (R : BoundaryStageReferences Φ st E eta row),
      BoundaryEnhancedPlaneSpec R Γ sg eg ∧ ∀ a, R.planes.model a =
        augmentedModel 0 (S.boundaryList st a)
          (bmBlocks (fun i => S.boundaryCollar.height i a) (S.rho a) (row a) (eta a a)) := by
  let Φ₀ : BoundaryInteriorSlots S :=
    { stageTags := fun _ => {S.scaleTag}
      stageCore := fun _ => ∅
      stageEnlargement := fun _ => ∅
      cutoff := fun _ _ => 0 }
  have hE : ∀ x, x ∉ Φ₀.stageCloud st := fun x ⟨p, hp, _⟩ => Set.notMem_empty p hp
  have hE' : ∀ x, x ∉ Φ₀.stageCloudEnlarged st := fun x ⟨p, hp, _⟩ => Set.notMem_empty p hp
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
      model_listed := fun a _ i hi z => by
        simp only [augmentedModel_apply_inr, augmentedBlocks_of_mem _ hi]
        rfl
      model_unlisted := fun a _ i hi z => by
        simp only [augmentedModel_apply_inr, augmentedBlocks_of_notMem _ hi,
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

theorem exists_boundaryEnhancedPlaneSpec_withScaleKept_all_stages (Γ sg eg : Fin 3 → ℝ) :
    (∃ (Φ : BoundaryInteriorSlots S)
      (R : BoundaryStageReferences Φ 0 ℝ² S.circleEta S.circleRow),
        BoundaryEnhancedPlaneSpec R (Γ 0) (sg 0) (eg 0)) ∧
    (∃ (Φ : BoundaryInteriorSlots S)
      (R : BoundaryStageReferences Φ 1 ℝ S.edgeEta S.edgeRow),
        BoundaryEnhancedPlaneSpec R (Γ 1) (sg 1) (eg 1)) ∧
    ∃ (Φ : BoundaryInteriorSlots S)
      (R : BoundaryStageReferences Φ 2 ℝ S.slimEta S.slimRow),
        BoundaryEnhancedPlaneSpec R (Γ 2) (sg 2) (eg 2) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Φc, Rc, hc, -⟩ := exists_boundaryEnhancedPlaneSpecWithScaleKept S 0 S.circleEta
      S.circleRow (Γ 0) (sg 0) (eg 0)
    exact ⟨Φc, Rc, hc⟩
  · obtain ⟨Φe, Re, he, -⟩ := exists_boundaryEnhancedPlaneSpecWithScaleKept S 1 S.edgeEta
      S.edgeRow (Γ 1) (sg 1) (eg 1)
    exact ⟨Φe, Re, he⟩
  · obtain ⟨Φs, Rs, hs, -⟩ := exists_boundaryEnhancedPlaneSpecWithScaleKept S 2 S.slimEta
      S.slimRow (Γ 2) (sg 2) (eg 2)
    exact ⟨Φs, Rs, hs⟩

end Inhabitant

end DifferentialGeometry.Geometry.Collapse
