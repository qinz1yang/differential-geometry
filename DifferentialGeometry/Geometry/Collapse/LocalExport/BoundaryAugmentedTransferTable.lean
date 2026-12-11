module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlot
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageNativeOutput
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedTransfer
public import DifferentialGeometry.Analysis.Calculus.FDeriv.BlockCoordinate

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

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*} [Fintype ι]
  [Fintype κ]

theorem augmentedPrune_eq_self_of_mem_boundary
    (Kint : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    {v : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)}
    (hv : v ∈ (augmentedBoundarySubmodule : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)))) :
    augmentedPrune Kint v = v :=
  augmentedPrune_eq_self_of_proj_eq_zero Kint (PiLp.ext fun i => hv i)

theorem range_fderiv_augmented_le_ker_marker
    (Kint : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    {Φint : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)} {J : Set κ} {Φb : κ → E → ℝ × ℝ} {z : E}
    (hint : DifferentiableAt ℝ (Kint ∘ Φint) z) (hb : ∀ b ∈ J, DifferentiableAt ℝ (Φb b) z)
    (t : ι) (h : ∀ v, ((fderiv ℝ (Kint ∘ Φint) z v) t).snd = 0) :
    LinearMap.range (fderiv ℝ (augmentedPrune Kint ∘ augmentedModel Φint J Φb) z :
        E →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) ≤
      LinearMap.ker ((blockMarkerCLM (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] ℝ) : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) →ₗ[ℝ] ℝ) := by
  classical
  rw [fderiv_augmented_pruned Kint hint hb]
  exact range_augDeriv_le_ker_marker _ _ t h

theorem range_fderiv_augmented_le_ker_block
    (Kint : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    {Φint : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)} {J : Set κ} {Φb : κ → E → ℝ × ℝ} {z : E}
    (hint : DifferentiableAt ℝ (Kint ∘ Φint) z) (hb : ∀ b ∈ J, DifferentiableAt ℝ (Φb b) z)
    (t : ι) (h : ∀ v, fderiv ℝ (Kint ∘ Φint) z v t = 0) :
    LinearMap.range (fderiv ℝ (augmentedPrune Kint ∘ augmentedModel Φint J Φb) z :
        E →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) ≤
      LinearMap.ker ((blockProjCLM (V := fun _ : ι ⊕ κ => ℝ²) (Sum.inl t) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] WithLp 2 (ℝ² × ℝ)) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  classical
  rw [fderiv_augmented_pruned Kint hint hb]
  exact range_augDeriv_le_ker_block _ _ t h

theorem augmented_plane_dimension_range [DecidableEq ι] [DecidableEq κ]
    (Kint : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    (Φint : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (J : Set κ) (Φb : κ → E → ℝ × ℝ) {z : E}
    (Pc : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] E) (hPc : ∀ u, Pc ((Kint ∘ Φint) u) = u)
    (s : Finset ι) (hQ : ∀ u, DifferentialGeometry.Geometry.Metric.blockRestrict s ((Kint ∘ Φint) u) = (Kint ∘ Φint) u)
    (hint : DifferentiableAt ℝ (Kint ∘ Φint) z) (hb : ∀ b ∈ J, DifferentiableAt ℝ (Φb b) z) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (augmentedPrune Kint ∘
        augmentedModel Φint J Φb) z : E →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²))) =
      Module.finrank ℝ E ∧
    LinearMap.range (fderiv ℝ (augmentedPrune Kint ∘
        augmentedModel Φint J Φb) z : E →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) ≤
      LinearMap.range (DifferentialGeometry.Geometry.Metric.blockRestrict (V := fun _ : ι ⊕ κ => ℝ²) (s.disjSum Finset.univ) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) := by
  have h := augmented_plane_dimension Kint Φint J Φb Pc hPc s hQ hint hb
  exact And.intro h.1 (fun w hw => LinearMap.mem_range.mpr ⟨w, h.2 w hw⟩)

end Generic

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section Table

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} (Φ : BoundaryInteriorSlots S) (st : Fin 3) {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E)
  (row : W.pieceInterior ⊤ → Fin S.boundaryCollar.cusp.count → E →L[ℝ] ℝ)
  (Ψ : W.pieceInterior ⊤ → E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
  (Kint : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ]
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
  (rpre : Φ.stageCloudEnlarged st → W.pieceInterior ⊤)
  (pre ref : Φ.stageCloud st → W.pieceInterior ⊤)

def portModel (a : W.pieceInterior ⊤) :
    E → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) :=
  augmentedModel (Ψ a) (S.boundaryList st a)
    (bmBlocks (fun i => S.boundaryCollar.height i a) (S.rho a) (row a) (eta a a))

def portTable (href : ∀ x, ref x ∈ S.stageCentres st)
    (hrpre : ∀ x, Φ.stageProj st (S.boundaryOriginalMap (rpre x).val) = x.1)
    (hpre : ∀ x, Φ.stageProj st (S.boundaryOriginalMap (pre x).val) = x.1 ∧
      (letI := inducedMetricSpace S.completion.metric
       dist (pre x) (ref x) < boundaryStageDomain Δ st * S.rho (ref x))) :
    BoundaryStageReferences Φ st E eta row where
  planes :=
    { rpre := rpre
      pre := pre
      ref := ref
      model := portModel st eta row Ψ
      prune := fun a => augmentedPrune (Kint a)
      coord := eta }
  ref_mem := href
  coord_eq := fun _ _ => rfl
  rpre_spec := hrpre
  pre_spec := hpre
  model_listed := fun a _ i hi z => by
    simp only [portModel, augmentedModel_apply_inr, augmentedBlocks_of_mem _ hi]
    rfl
  model_unlisted := fun a _ i hi z => by
    simp only [portModel, augmentedModel_apply_inr,
      augmentedBlocks_of_notMem _ hi, Pi.zero_apply, map_zero]
  prune_boundary := fun a _ hv => augmentedPrune_eq_self_of_mem_boundary (Kint a) hv

variable (href : ∀ x, ref x ∈ S.stageCentres st)
  (hrpre : ∀ x, Φ.stageProj st (S.boundaryOriginalMap (rpre x).val) = x.1)
  (hpre : ∀ x, Φ.stageProj st (S.boundaryOriginalMap (pre x).val) = x.1 ∧
    (letI := inducedMetricSpace S.completion.metric
     dist (pre x) (ref x) < boundaryStageDomain Δ st * S.rho (ref x)))

theorem portModel_blocks_differentiableAt (a : W.pieceInterior ⊤) (z : E) :
    ∀ i, DifferentiableAt ℝ
      (bmBlocks (fun i => S.boundaryCollar.height i a) (S.rho a) (row a) (eta a a) i) z :=
  fun i => differentiableAt_bmBlocks _ (S.rho_pos a).ne' _ _ z i

theorem portTable_plane {x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hx : x ∈ Φ.stageCloud st) :
    (portTable Φ st eta row Ψ Kint rpre pre ref href hrpre hpre).planes.plane x =
      LinearMap.range (fderiv ℝ (augmentedPrune (Kint (ref ⟨x, hx⟩)) ∘
        portModel st eta row Ψ (ref ⟨x, hx⟩)) (eta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) :
          E →ₗ[ℝ] BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  StagePlaneData.plane_of_mem _ hx

theorem portTable_prune_slot (a : W.pieceInterior ⊤)
    (v : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (i : Fin S.boundaryCollar.cusp.count) :
    (portTable Φ st eta row Ψ Kint rpre pre ref href hrpre hpre).planes.prune a v (Sum.inr i) =
      v (Sum.inr i) :=
  augmentedPrune_apply_inr (Kint a) v i

theorem portTable_dimension (hdim : Module.finrank ℝ E = gafStageDim st)
    (Pc : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ] E)
    (hM : ∀ a ∈ S.stageCentres st, ContDiff ℝ 2 (Kint a ∘ Ψ a))
    (hOWN : ∀ a ∈ S.stageCentres st, ∀ u, Pc a ((Kint a ∘ Ψ a) u) = u)
    (hQ : ∀ a ∈ S.stageCentres st, ∀ u,
      DifferentialGeometry.Geometry.Metric.blockRestrict (Φ.stageTags st) ((Kint a ∘ Ψ a) u) = (Kint a ∘ Ψ a) u) :
    ∀ x ∈ Φ.stageCloud st,
      Module.finrank ℝ
          ((portTable Φ st eta row Ψ Kint rpre pre ref href hrpre hpre).planes.plane x) =
        gafStageDim st ∧
      (portTable Φ st eta row Ψ Kint rpre pre ref href hrpre hpre).planes.plane x ≤
        Φ.stageQ st := by
  intro x hx
  have ha := href ⟨x, hx⟩
  have h := augmented_plane_dimension_range (Kint (ref ⟨x, hx⟩)) (Ψ (ref ⟨x, hx⟩))
    (S.boundaryList st (ref ⟨x, hx⟩))
    (bmBlocks (fun i => S.boundaryCollar.height i (ref ⟨x, hx⟩)) (S.rho (ref ⟨x, hx⟩))
      (row (ref ⟨x, hx⟩)) (eta (ref ⟨x, hx⟩) (ref ⟨x, hx⟩)))
    (z := eta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) (Pc (ref ⟨x, hx⟩)) (hOWN _ ha) (Φ.stageTags st)
    (hQ _ ha) ((hM _ ha).differentiable (by norm_num) _)
    (fun b _ => portModel_blocks_differentiableAt eta row (ref ⟨x, hx⟩) (eta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) b)
  have hplane := portTable_plane Φ st eta row Ψ Kint rpre pre ref href hrpre hpre hx
  exact ⟨(congrArg (fun P : Submodule ℝ
      (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) => Module.finrank ℝ P)
      hplane).trans (h.1.trans hdim), hplane.le.trans h.2⟩

theorem portTable_small_pp (hM : ∀ a ∈ S.stageCentres st, ContDiff ℝ 2 (Kint a ∘ Ψ a))
    (hPP : ∀ x (hx : x ∈ Φ.stageCloud st), ∀ q : W.pieceInterior ⊤,
      Φ.stageProj st (S.boundaryOriginalMap q.val) = x →
      ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) < S.rho q / 5 →
        ∀ v : E, ((fderiv ℝ (Kint (ref ⟨x, hx⟩) ∘ Ψ (ref ⟨x, hx⟩))
          (eta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) v) (S.markerTag m)).snd = 0) :
    ∀ x ∈ Φ.stageCloud st, ∀ q : W.pieceInterior ⊤,
      Φ.stageProj st (S.boundaryOriginalMap q.val) = x →
      ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) < S.rho q / 5 →
        (portTable Φ st eta row Ψ Kint rpre pre ref href hrpre hpre).planes.plane x ≤
          LinearMap.ker ((S.markerCLM m :
            BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ)) := by
  intro x hx q hq m hm
  have ha := href ⟨x, hx⟩
  rw [portTable_plane Φ st eta row Ψ Kint rpre pre ref href hrpre hpre hx]
  exact range_fderiv_augmented_le_ker_marker (Kint (ref ⟨x, hx⟩))
    ((hM _ ha).differentiable (by norm_num) _)
    (fun b _ => portModel_blocks_differentiableAt eta row (ref ⟨x, hx⟩) (eta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) b) _ (hPP x hx q hq m hm)

theorem portTable_scale_zero
    (hM : ∀ a ∈ S.stageCentres st, ContDiff ℝ 2 (Kint a ∘ Ψ a))
    (hSCL : st = 0 → ∀ a ∈ S.stageCentres st, ∀ u v : E,
      ((fderiv ℝ (Kint a ∘ Ψ a) u v) S.scaleTag).snd = 0) :
    st = 0 → ∀ x ∈ Φ.stageCloud st,
      (portTable Φ st eta row Ψ Kint rpre pre ref href hrpre hpre).planes.plane x ≤
        LinearMap.ker ((S.scaleCLM :
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ)) := by
  intro hst x hx
  have ha := href ⟨x, hx⟩
  rw [portTable_plane Φ st eta row Ψ Kint rpre pre ref href hrpre hpre hx]
  exact range_fderiv_augmented_le_ker_marker (Kint (ref ⟨x, hx⟩))
    ((hM _ ha).differentiable (by norm_num) _)
    (fun b _ => portModel_blocks_differentiableAt eta row (ref ⟨x, hx⟩) (eta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) b) _
    (hSCL hst _ ha _)

theorem portTable_small_block
    (hM : ∀ a ∈ S.stageCentres st, ContDiff ℝ 2 (Kint a ∘ Ψ a))
    (hSB : ∀ a ∈ S.stageCentres st, ∀ m : S.MarkerIdx,
      S.rho (S.markerCentre m) ≤ smallBlockFactor st * S.rho a →
      ∀ u, (Kint a ∘ Ψ a) u (S.markerTag m) = 0) :
    ∀ x (hx : x ∈ Φ.stageCloud st) (m : S.MarkerIdx),
      S.rho (S.markerCentre m) ≤ smallBlockFactor st *
          S.rho ((portTable Φ st eta row Ψ Kint rpre pre ref href hrpre hpre).planes.ref
            ⟨x, hx⟩) →
        (portTable Φ st eta row Ψ Kint rpre pre ref href hrpre hpre).planes.plane x ≤
          LinearMap.ker ((S.markerBlockCLM m :
            BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ]
              WithLp 2 (ℝ² × ℝ))) := by
  intro x hx m hm
  have ha := href ⟨x, hx⟩
  have hd := (hM _ ha).differentiable (by norm_num) (eta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩))
  rw [portTable_plane Φ st eta row Ψ Kint rpre pre ref href hrpre hpre hx]
  exact range_fderiv_augmented_le_ker_block (Kint (ref ⟨x, hx⟩)) hd
    (fun b _ => portModel_blocks_differentiableAt eta row (ref ⟨x, hx⟩) (eta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) b) _
    (fderiv_apply_block_eq_zero _ (hSB _ ha m hm))

open Classical in
theorem portTable_radius (x₀ : W.pieceInterior ⊤) (σ : ℝ)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    (portTable Φ st eta row Ψ Kint rpre pre ref href hrpre hpre).planes.radius x₀ σ
        (fun q : W.pieceInterior ⊤ => S.rho q) y =
      σ * S.rho (if hyT : y ∈ Φ.stageCloudEnlarged st then rpre ⟨y, hyT⟩ else x₀) := by
  by_cases hyT : y ∈ Φ.stageCloudEnlarged st
  · rw [StagePlaneData.radius_of_mem _ _ _ _ hyT, dite_eq_left hyT]
    rfl
  · rw [StagePlaneData.radius, StagePlaneData.rsel, dite_eq_right hyT, dite_eq_right hyT]

open Classical in
theorem portTable_full_marker
    (hM : ∀ a ∈ S.stageCentres st, ContDiff ℝ 2 (Kint a ∘ Ψ a))
    (hFM : ∀ εc σ' : ℝ, 0 < εc → 0 ≤ σ' → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
      (m : S.MarkerIdx), S.markerStage m = st → ∀ p ∈ S.markerCore7 m,
      ∀ y (hy : y ∈ Φ.stageCloud st),
        (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈ Φ.stageCloudEnlarged st
            then rpre ⟨y, hyT⟩ else x₀))) ∩
          ball (Φ.stageProj st (S.boundaryOriginalMap p.val))
            (8 * εc⁻¹ * (σ' * S.rho (if hpT : Φ.stageProj st
                (S.boundaryOriginalMap p.val) ∈ Φ.stageCloudEnlarged st
              then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
        S.markerCLM m y = S.rho (S.markerCentre m) ∧
        ∀ v : E, ((fderiv ℝ (Kint (ref ⟨y, hy⟩) ∘ Ψ (ref ⟨y, hy⟩))
          (eta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.markerTag m)).snd = 0) :
    ∀ εc σ : ℝ, 0 < εc → 0 ≤ σ → σ ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
      (m : S.MarkerIdx), S.markerStage m = st → ∀ p ∈ S.markerCore7 m,
      ∀ y ∈ Φ.stageCloud st,
        (closedBall y (80 * εc⁻¹ *
            (portTable Φ st eta row Ψ Kint rpre pre ref href hrpre hpre).planes.radius x₀ σ
              (fun q : W.pieceInterior ⊤ => S.rho q) y) ∩
          ball (Φ.stageProj st (S.boundaryOriginalMap p.val)) (8 * εc⁻¹ *
            (portTable Φ st eta row Ψ Kint rpre pre ref href hrpre hpre).planes.radius x₀ σ
              (fun q : W.pieceInterior ⊤ => S.rho q)
              (Φ.stageProj st (S.boundaryOriginalMap p.val)))).Nonempty →
        S.markerCLM m y = S.rho (S.markerCentre m) ∧
          (portTable Φ st eta row Ψ Kint rpre pre ref href hrpre hpre).planes.plane y ≤
            LinearMap.ker ((S.markerCLM m :
              BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ)) := by
  intro εc σ hε hσ hσε x₀ m hm p hp y hy hmeet
  rw [portTable_radius, portTable_radius] at hmeet
  have hF := hFM εc σ hε hσ hσε x₀ m hm p hp y hy hmeet
  have ha := href ⟨y, hy⟩
  refine ⟨hF.1, ?_⟩
  rw [portTable_plane Φ st eta row Ψ Kint rpre pre ref href hrpre hpre hy]
  exact range_fderiv_augmented_le_ker_marker (Kint (ref ⟨y, hy⟩))
    ((hM _ ha).differentiable (by norm_num) _)
    (fun b _ => portModel_blocks_differentiableAt eta row (ref ⟨y, hy⟩) (eta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) b) _ hF.2

open Classical in
theorem portTable_zero_block
    (hM : ∀ a ∈ S.stageCentres st, ContDiff ℝ 2 (Kint a ∘ Ψ a))
    (hZB : ∀ εc σ' : ℝ, 0 < εc → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
      (k : S.ZeroIdx) (p : W.pieceInterior ⊤),
      Φ.stageProj st (S.boundaryOriginalMap p.val) ∈ Φ.stageCloud st →
      200 * S.zeroRadius k / T < S.rho p →
      ∀ y (hy : y ∈ Φ.stageCloud st),
        (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈ Φ.stageCloudEnlarged st
            then rpre ⟨y, hyT⟩ else x₀))) ∩
          ball (Φ.stageProj st (S.boundaryOriginalMap p.val))
            (8 * εc⁻¹ * (σ' * S.rho (if hpT : Φ.stageProj st
                (S.boundaryOriginalMap p.val) ∈ Φ.stageCloudEnlarged st
              then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
        S.zeroBlockCLM k y = 0 ∧
        ∀ v : E, (fderiv ℝ (Kint (ref ⟨y, hy⟩) ∘ Ψ (ref ⟨y, hy⟩))
          (eta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.zeroTag k) = 0) :
    ∀ εc σ : ℝ, 0 < εc → σ ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
      (k : S.ZeroIdx) (p : W.pieceInterior ⊤),
      Φ.stageProj st (S.boundaryOriginalMap p.val) ∈ Φ.stageCloud st →
      200 * S.zeroRadius k / T < S.rho p →
      ∀ y ∈ Φ.stageCloud st,
        (closedBall y (80 * εc⁻¹ *
            (portTable Φ st eta row Ψ Kint rpre pre ref href hrpre hpre).planes.radius x₀ σ
              (fun q : W.pieceInterior ⊤ => S.rho q) y) ∩
          ball (Φ.stageProj st (S.boundaryOriginalMap p.val)) (8 * εc⁻¹ *
            (portTable Φ st eta row Ψ Kint rpre pre ref href hrpre hpre).planes.radius x₀ σ
              (fun q : W.pieceInterior ⊤ => S.rho q)
              (Φ.stageProj st (S.boundaryOriginalMap p.val)))).Nonempty →
        S.zeroBlockCLM k y = 0 ∧
          (portTable Φ st eta row Ψ Kint rpre pre ref href hrpre hpre).planes.plane y ≤
            LinearMap.ker ((S.zeroBlockCLM k :
              BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ]
                WithLp 2 (ℝ² × ℝ))) := by
  intro εc σ hε hσε x₀ k p hpx hρp y hy hmeet
  rw [portTable_radius, portTable_radius] at hmeet
  have hZ := hZB εc σ hε hσε x₀ k p hpx hρp y hy hmeet
  have ha := href ⟨y, hy⟩
  refine ⟨hZ.1, ?_⟩
  rw [portTable_plane Φ st eta row Ψ Kint rpre pre ref href hrpre hpre hy]
  exact range_fderiv_augmented_le_ker_block (Kint (ref ⟨y, hy⟩))
    ((hM _ ha).differentiable (by norm_num) _)
    (fun b _ => portModel_blocks_differentiableAt eta row (ref ⟨y, hy⟩) (eta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) b) _ hZ.2

end Table

section Scale

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S}

theorem radius_mcb_of_scale_kept {st : Fin 3} (hsc : S.scaleTag ∈ Φ.stageTags st)
    {sg : ℝ} (hsg : 0 < sg) :
    ∀ sel : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → W.pieceInterior ⊤,
      (∀ x ∈ Φ.stageCloudEnlarged st, Φ.stageProj st (S.boundaryOriginalMap (sel x).val) = x) →
      ∀ L' : ℝ, L' * sg ≤ 1 / 5 →
      ∀ x ∈ Φ.stageCloudEnlarged st, ∀ y ∈ Φ.stageCloudEnlarged st,
        dist y x ≤ L' * max (sg * S.rho (sel y)) (sg * S.rho (sel x)) →
        sg * S.rho (sel x) / (5 / 3) ≤ sg * S.rho (sel y) ∧
          sg * S.rho (sel y) ≤ 5 / 3 * (sg * S.rho (sel x)) := by
  intro sel hsel L' hL x hx y hy hd
  have hrx : S.rho (sel x) = S.scaleMarker x := by
    rw [← scaleMarker_stageProj hsc (sel x).val, hsel x hx]
  have hry : S.rho (sel y) = S.scaleMarker y := by
    rw [← scaleMarker_stageProj hsc (sel y).val, hsel y hy]
  refine radius_ratio_of_scale (S.rho_pos _) (S.rho_pos _) hsg hL ?_
  have hlip : |S.scaleMarker x - S.scaleMarker y| ≤ dist y x := by
    rw [← map_sub, dist_comm, dist_eq_norm, ← S.scaleCLM_eq_scaleMarker]
    exact abs_blockMarkerCLM_le _ _
  rw [hrx, hry]
  rw [hrx, hry] at hd
  exact hlip.trans hd

theorem preimage_comparable_of_scale_kept {st : Fin 3}
    (hsc : S.scaleTag ∈ Φ.stageTags st) :
    ∀ x, ∀ q₁ q₂ : W.pieceInterior ⊤,
      Φ.stageProj st (S.boundaryOriginalMap q₁.val) = x →
      Φ.stageProj st (S.boundaryOriginalMap q₂.val) = x → S.rho q₁ ≤ 5 / 3 * S.rho q₂ := by
  intro x q₁ q₂ h₁ h₂
  have he : S.rho q₁ = S.rho q₂ := by
    rw [← scaleMarker_stageProj hsc q₁.val, ← scaleMarker_stageProj hsc q₂.val, h₁, h₂]
  have hp := S.rho_pos q₂
  rw [he]
  linarith only [hp]

theorem radius_mcb_of_port {st : Fin 3} {sg : ℝ}
    (hMCb : ∀ sel : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
        W.pieceInterior ⊤,
      (∀ x ∈ Φ.stageCloudEnlarged st, Φ.stageProj st (S.boundaryOriginalMap (sel x).val) = x) →
      ∀ L' : ℝ, 0 ≤ L' → L' * (5 / 4 * sg) ≤ 1 / 5 →
      ∀ x ∈ Φ.stageCloudEnlarged st, ∀ y ∈ Φ.stageCloudEnlarged st,
        dist y x ≤ L' * max (5 / 4 * sg * S.rho (sel y)) (5 / 4 * sg * S.rho (sel x)) →
        5 / 4 * sg * S.rho (sel x) / (5 / 3) ≤ 5 / 4 * sg * S.rho (sel y) ∧
          5 / 4 * sg * S.rho (sel y) ≤ 5 / 3 * (5 / 4 * sg * S.rho (sel x))) :
    ∀ sel : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → W.pieceInterior ⊤,
      (∀ x ∈ Φ.stageCloudEnlarged st, Φ.stageProj st (S.boundaryOriginalMap (sel x).val) = x) →
      ∀ L' : ℝ, 0 ≤ L' → L' * sg ≤ 1 / 5 →
      ∀ x ∈ Φ.stageCloudEnlarged st, ∀ y ∈ Φ.stageCloudEnlarged st,
        dist y x ≤ L' * max (sg * S.rho (sel y)) (sg * S.rho (sel x)) →
        sg * S.rho (sel x) / (5 / 3) ≤ sg * S.rho (sel y) ∧
          sg * S.rho (sel y) ≤ 5 / 3 * (sg * S.rho (sel x)) := by
  intro sel hsel L' hL0 hL x hx y hy hd
  have hL'' : 4 / 5 * L' * (5 / 4 * sg) ≤ 1 / 5 := by
    calc
      4 / 5 * L' * (5 / 4 * sg) = L' * sg := by ring
      _ ≤ 1 / 5 := hL
  have hmax : max (5 / 4 * sg * S.rho (sel y)) (5 / 4 * sg * S.rho (sel x)) =
      5 / 4 * max (sg * S.rho (sel y)) (sg * S.rho (sel x)) := by
    rw [mul_assoc (5 / 4 : ℝ) sg, mul_assoc (5 / 4 : ℝ) sg,
      mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  have hd' : dist y x ≤ 4 / 5 * L' *
      max (5 / 4 * sg * S.rho (sel y)) (5 / 4 * sg * S.rho (sel x)) := by
    rw [hmax]
    calc dist y x ≤ L' * max (sg * S.rho (sel y)) (sg * S.rho (sel x)) := hd
      _ = 4 / 5 * L' * (5 / 4 * max (sg * S.rho (sel y)) (sg * S.rho (sel x))) := by ring
  have h := hMCb sel hsel (4 / 5 * L') (by positivity) hL'' x hx y hy hd'
  constructor
  · nlinarith only [h.1]
  · nlinarith only [h.2]

end Scale

section Consumer

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM}

theorem portTable_circle_fields (hΔ : 0 ≤ Δ) {sg : ℝ} (hsg : 0 < sg)
    (Ψ : W.pieceInterior ⊤ → ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
    (Kint : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ]
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
    (Pc : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ] ℝ²)
    (rpre : (actualSlots S).stageCloudEnlarged 0 → W.pieceInterior ⊤)
    (pre ref : (actualSlots S).stageCloud 0 → W.pieceInterior ⊤)
    (href : ∀ x, ref x ∈ S.stageCentres 0)
    (hrpre : ∀ x, (actualSlots S).stageProj 0 (S.boundaryOriginalMap (rpre x).val) = x.1)
    (hpre : ∀ x, (actualSlots S).stageProj 0 (S.boundaryOriginalMap (pre x).val) = x.1 ∧
      (letI := inducedMetricSpace S.completion.metric
       dist (pre x) (ref x) < boundaryStageDomain Δ 0 * S.rho (ref x)))
    (hM : ∀ a ∈ S.stageCentres 0, ContDiff ℝ 2 (Kint a ∘ Ψ a))
    (hOWN : ∀ a ∈ S.stageCentres 0, ∀ u, Pc a ((Kint a ∘ Ψ a) u) = u)
    (hQ : ∀ a ∈ S.stageCentres 0, ∀ u,
      DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) ((Kint a ∘ Ψ a) u) = (Kint a ∘ Ψ a) u) :
    (∀ a v i, (portTable (actualSlots S) 0 S.circleEta S.circleRow Ψ Kint
        rpre pre ref href hrpre hpre).planes.prune a v (Sum.inr i) = v (Sum.inr i)) ∧
    (actualSlots S).stageCore 0 ⊆ (actualSlots S).stageEnlargement 0 ∧
    (∀ x ∈ (actualSlots S).stageCloud 0,
      Module.finrank ℝ ((portTable (actualSlots S) 0 S.circleEta
          S.circleRow Ψ Kint rpre pre ref href hrpre hpre).planes.plane x) = gafStageDim 0 ∧
        (portTable (actualSlots S) 0 S.circleEta S.circleRow Ψ Kint
          rpre pre ref href hrpre hpre).planes.plane x ≤ (actualSlots S).stageQ 0) ∧
    (∀ sel : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → W.pieceInterior ⊤,
      (∀ x ∈ (actualSlots S).stageCloudEnlarged 0,
        (actualSlots S).stageProj 0 (S.boundaryOriginalMap (sel x).val) = x) →
      ∀ L' : ℝ, 0 ≤ L' → L' * sg ≤ 1 / 5 →
      ∀ x ∈ (actualSlots S).stageCloudEnlarged 0,
      ∀ y ∈ (actualSlots S).stageCloudEnlarged 0,
        dist y x ≤ L' * max (sg * S.rho (sel y)) (sg * S.rho (sel x)) →
        sg * S.rho (sel x) / (5 / 3) ≤ sg * S.rho (sel y) ∧
          sg * S.rho (sel y) ≤ 5 / 3 * (sg * S.rho (sel x))) ∧
    (∀ x ∈ (actualSlots S).stageCloudEnlarged 0, ∀ q₁ q₂ : W.pieceInterior ⊤,
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap q₁.val) = x →
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap q₂.val) = x →
        S.rho q₁ ≤ 5 / 3 * S.rho q₂) :=
  ⟨portTable_prune_slot _ 0 _ _ Ψ Kint rpre pre ref href hrpre hpre,
    actualSlots_cloud_subset S hΔ 0,
    portTable_dimension _ 0 _ _ Ψ Kint rpre pre ref href hrpre hpre
      (finrank_euclideanSpace_fin) Pc hM hOWN hQ,
    (fun sel hsel L' _ hL x hx y hy hd => radius_mcb_of_scale_kept (actualSlots_scale_kept S) hsg sel hsel L' hL x hx y hy hd),
    (fun x _ q₁ q₂ h₁ h₂ => preimage_comparable_of_scale_kept (actualSlots_scale_kept S) x q₁ q₂ h₁ h₂)⟩

end Consumer

end DifferentialGeometry.Geometry.Collapse
