module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEnhancedPlaneSpec
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceChain
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlot
public import DifferentialGeometry.Geometry.Collapse.Fibration.SelectionMeanBounds
public import DifferentialGeometry.Topology.Compactness.UniformPositivity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

section Generic

variable {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]

omit [Fintype κ] in
theorem blockMarkerCLM_blockRestrict [DecidableEq κ] (s : Finset κ) {t : κ} (ht : t ∈ s)
    (y : BlockSpace V) : blockMarkerCLM (V := V) t (blockRestrict s y) = blockMarkerCLM t y := by
  simp only [blockMarkerCLM_apply, blockRestrict_apply, ht, ite_true]

theorem abs_blockMarkerCLM_le (t : κ) (y : BlockSpace V) :
    |blockMarkerCLM (V := V) t y| ≤ ‖y‖ := by
  rw [blockMarkerCLM_apply, ← Real.norm_eq_abs]
  exact (WithLp.norm_snd_le (x := y t)).trans (PiLp.norm_apply_le y t)

end Generic

theorem radius_ratio_of_scale {ρx ρy sg L : ℝ} (hx : 0 < ρx) (hy : 0 < ρy) (hsg : 0 < sg)
    (hLsg : L * sg ≤ 1 / 5) (h : |ρx - ρy| ≤ L * max (sg * ρy) (sg * ρx)) :
    sg * ρx / (5 / 3) ≤ sg * ρy ∧ sg * ρy ≤ 5 / 3 * (sg * ρx) := by
  have hmax : L * max (sg * ρy) (sg * ρx) ≤ 1 / 5 * max ρy ρx := by
    rw [← mul_max_of_nonneg _ _ hsg.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hLsg (le_max_of_le_left hy.le)
  have h' := h.trans hmax
  rcases le_total ρy ρx with hyx | hxy
  · rw [max_eq_right hyx] at h'
    have h1 := (abs_le.mp h').2
    constructor
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5 / 3)]
      nlinarith
    · nlinarith
  · rw [max_eq_left hxy] at h'
    have h1 := (abs_le.mp h').1
    constructor
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5 / 3)]
      nlinarith
    · nlinarith

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem BoundarySupplyCore.scaleCLM_eq_scaleMarker
    (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      W g δn n B oM) : S.scaleCLM = S.scaleMarker :=
  rfl

section Stage

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S}

theorem scaleMarker_stageProj {st : Fin 3} (hsc : S.scaleTag ∈ Φ.stageTags st)
    (q : W.Carrier) :
    S.scaleMarker (Φ.stageProj st (S.boundaryOriginalMap q)) = S.rho q := by
  have hmem : (Sum.inl S.scaleTag : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∈
      Φ.stageTagsAug st := Finset.inl_mem_disjSum.mpr hsc
  rw [← S.scaleMarker_boundaryOriginalMap q]
  exact blockMarkerCLM_blockRestrict _ hmem _

theorem BoundaryAugmentedData.EnhancedPlaneSpec.stage_inputs (D : BoundaryAugmentedData S Φ)
    {Γs sgs egs : Fin 3 → ℝ} {st : Fin 3} (h : D.EnhancedPlaneSpec Γs sgs egs st) :
    Φ.stageCore st ⊆ Φ.stageEnlargement st ∧ S.scaleTag ∈ Φ.stageTags st ∧
    (∀ x ∈ Φ.stageCloudEnlarged st,
      Φ.stageProj st (S.boundaryOriginalMap (D.stageSel st x).val) = x) ∧
    (∀ x ∈ Φ.stageCloud st, Module.finrank ℝ (D.stagePlane st x) = gafStageDim st) ∧
    ∀ x ∈ Φ.stageCloud st,
      hausdorffEDist (Φ.stageCloudEnlarged st ∩ ball x (D.stageRadius st (sgs st) x / Γs st))
        ((AffineSubspace.mk' x (D.stagePlane st x) :
            Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) ∩
          ball x (D.stageRadius st (sgs st) x / Γs st)) ≤
        ENNReal.ofReal (Γs st * D.stageRadius st (sgs st) x) := by
  fin_cases st
  · have hc : BoundaryEnhancedPlaneSpec D.circle (Γs 0) (sgs 0) (egs 0) := h
    have hsel := D.circle.planes.rsel_spec (Classical.arbitrary _)
      (fun q : W.pieceInterior ⊤ => Φ.stageProj 0 (S.boundaryOriginalMap q.val))
      fun x => D.circle.rpre_spec x
    exact ⟨hc.cloud_subset, hc.scale_kept, hsel, fun x hx => (hc.dimension x hx).1,
      hc.cloudy _ hsel⟩
  · have hc : BoundaryEnhancedPlaneSpec D.edge (Γs 1) (sgs 1) (egs 1) := h
    have hsel := D.edge.planes.rsel_spec (Classical.arbitrary _)
      (fun q : W.pieceInterior ⊤ => Φ.stageProj 1 (S.boundaryOriginalMap q.val))
      fun x => D.edge.rpre_spec x
    exact ⟨hc.cloud_subset, hc.scale_kept, hsel, fun x hx => (hc.dimension x hx).1,
      hc.cloudy _ hsel⟩
  · have hc : BoundaryEnhancedPlaneSpec D.slim (Γs 2) (sgs 2) (egs 2) := h
    have hsel := D.slim.planes.rsel_spec (Classical.arbitrary _)
      (fun q : W.pieceInterior ⊤ => Φ.stageProj 2 (S.boundaryOriginalMap q.val))
      fun x => D.slim.rpre_spec x
    exact ⟨hc.cloud_subset, hc.scale_kept, hsel, fun x hx => (hc.dimension x hx).1,
      hc.cloudy _ hsel⟩

theorem boundary_stage_cloud_inputs (D : BoundaryAugmentedData S Φ) {Γs sgs egs : Fin 3 → ℝ}
    {st : Fin 3} (h : D.EnhancedPlaneSpec Γs sgs egs st) (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ)
    (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V)
    (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10) {εa : ℝ} (hsg : 0 < sgs st)
    (hmo : 128 * εa⁻¹ * sgs st ≤ 1 / 5) :
    Φ.stageCloud st ⊆ Φ.stageCloudEnlarged st ∧ TotallyBounded (Φ.stageCloud st) ∧
    (∃ rmin R : ℝ, 0 < rmin ∧ (∀ x ∈ Φ.stageCloud st, rmin ≤ D.stageRadius st (sgs st) x) ∧
      (∀ x ∈ Φ.stageCloud st, D.stageRadius st (sgs st) x ≤ R)) ∧
    ∀ x ∈ Φ.stageCloudEnlarged st, ∀ y ∈ Φ.stageCloudEnlarged st,
      dist y x ≤ 128 * εa⁻¹ * max (D.stageRadius st (sgs st) y) (D.stageRadius st (sgs st) x) →
      D.stageRadius st (sgs st) x / (5 / 3) ≤ D.stageRadius st (sgs st) y ∧
        D.stageRadius st (sgs st) y ≤ 5 / 3 * D.stageRadius st (sgs st) x := by
  have hsp := h.stage_inputs
  have hsub := hsp.1
  have hsc := hsp.2.1
  have hsel := hsp.2.2.1
  have hcont : Continuous fun q : W.Carrier => Φ.stageProj st (S.boundaryOriginalMap q) :=
    (Φ.stageProj st).continuous.comp
      (S.boundaryOriginalMap_smooth hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he).continuous
  obtain ⟨m, M, hm, hmM⟩ := DifferentialGeometry.Topology.Continuous.exists_pos_bounds_of_continuous S.rho S.scale_spec.1.continuous S.rho_pos
  refine ⟨Set.image_mono hsub, (isCompact_range hcont).totallyBounded.subset ?_,
    ⟨sgs st * m, sgs st * M, mul_pos hsg hm,
      fun x _ => mul_le_mul_of_nonneg_left (hmM _).1 hsg.le,
      fun x _ => mul_le_mul_of_nonneg_left (hmM _).2 hsg.le⟩, fun x hx y hy hd => ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    exact ⟨p.val, rfl⟩
  · have hρx : S.scaleMarker x = S.rho (D.stageSel st x) :=
      (congrArg S.scaleMarker (hsel x hx)).symm.trans
        (scaleMarker_stageProj hsc (D.stageSel st x).val)
    have hρy : S.scaleMarker y = S.rho (D.stageSel st y) :=
      (congrArg S.scaleMarker (hsel y hy)).symm.trans
        (scaleMarker_stageProj hsc (D.stageSel st y).val)
    have hdiff : |S.rho (D.stageSel st x) - S.rho (D.stageSel st y)| ≤ dist y x := by
      have h1 : S.rho (D.stageSel st x) - S.rho (D.stageSel st y) = S.scaleMarker (x - y) := by
        rw [map_sub, hρx, hρy]
      rw [h1, dist_comm, dist_eq_norm]
      exact abs_blockMarkerCLM_le (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
        _ (x - y)
    exact radius_ratio_of_scale (S.rho_pos _) (S.rho_pos _) hsg hmo (hdiff.trans hd)

end Stage

theorem boundaryStage_output {Kj : ℕ} {Ξ : ℝ → ℝ} {Γ : ℝ} (st : Fin 3) (hΓ : 0 < Γ)
    (hat : smoothingModulusAt (gafStageDim st) Kj (5 / 3) Ξ Γ)
    (hint : Γ * ((80 * (5 / 3) + 31) * (Ξ Γ)⁻¹ + 2) < 1) :
    ∃ cw : ℝ, 0 ≤ cw ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
        {B : NearlyCuspidalBoundary W g K δn}
        {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
        {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
          Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} (D : BoundaryAugmentedData S Φ),
        0 ≤ Λ → 0 < Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 →
        0 < b → e ≤ 1 / 10 →
        ∀ Γs sgs egs : Fin 3 → ℝ, Γs st = Γ → 0 < sgs st → 128 * (Ξ Γ)⁻¹ * sgs st ≤ 1 / 5 →
        D.EnhancedPlaneSpec Γs sgs egs st →
        Nonempty (CloudManifold (gafStageDim st) Kj (Ξ Γ) cw (Φ.stageCloud st)
          (Φ.stageCloudEnlarged st) (D.stageRadius st (sgs st)) (D.stagePlane st)) := by
  obtain ⟨cw, hcw, hout⟩ := exists_stage_output_of_modulus hΓ hat hint
  refine ⟨cw, hcw, ?_⟩
  intro K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM S
    Φ D hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he Γs sgs egs hΓs hsg hmo h
  have hin := boundary_stage_cloud_inputs D h hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he hsg hmo
  have hsp := h.stage_inputs
  obtain ⟨rmin, R, hr, hlo, hhi⟩ := hin.2.2.1
  subst hΓs
  exact hout (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) (Φ.stageCloud st)
    (Φ.stageCloudEnlarged st) hin.1 hin.2.1 (D.stageRadius st (sgs st)) (D.stagePlane st)
    hsp.2.2.2.1 rmin R hr hlo hhi hin.2.2.2 hsp.2.2.2.2

theorem boundaryStage_slot_with_mean {Kj : ℕ} {Ξ : ℝ → ℝ} {Γ : ℝ} (st : Fin 3)
    (hΓ : 0 < Γ) (hat : smoothingModulusAt (gafStageDim st) Kj (5 / 3) Ξ Γ)
    (hint : Γ * ((80 * (5 / 3) + 31) * (Ξ Γ)⁻¹ + 2) < 1) :
    ∃ cw : ℝ, 0 ≤ cw ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
        {B : NearlyCuspidalBoundary W g K δn}
        {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
        {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
          Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} (D : BoundaryAugmentedData S Φ),
        0 ≤ Λ → 0 < Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 →
        0 < b → e ≤ 1 / 10 →
        ∀ Γs sgs egs : Fin 3 → ℝ, Γs st = Γ → 0 < sgs st → 128 * (Ξ Γ)⁻¹ * sgs st ≤ 1 / 5 →
        D.EnhancedPlaneSpec Γs sgs egs st →
        ∃ O : CloudManifold (gafStageDim st) Kj (Ξ Γ) cw (Φ.stageCloud st)
            (Φ.stageCloudEnlarged st) (D.stageRadius st (sgs st)) (D.stagePlane st),
          (BoundaryStageSlot.active O :
              BoundaryStageSlot D st Kj (Ξ Γ) (sgs st) cw).map = O.ambient ∧
          (∀ x ∈ Φ.stageCloud st,
            ∀ (Kk : Submodule ℝ (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
              (c : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
              (∀ i ∈ Φ.stageCloud st,
                (closedBall i (80 * (Ξ Γ)⁻¹ * D.stageRadius st (sgs st) i) ∩
                  ball x (8 * (Ξ Γ)⁻¹ * D.stageRadius st (sgs st) x)).Nonempty →
                Kk.starProjection i = c ∧ D.stagePlane st i ≤ Kkᗮ) →
              (∀ z ∈ ball x (8 * (Ξ Γ)⁻¹ * D.stageRadius st (sgs st) x),
                Kk.starProjection (cloudSpectralSection (Ξ Γ) (D.stageRadius st (sgs st))
                  (D.stagePlane st) O.hI z) = Kk.starProjection z - c) ∧
              (∀ w ∈ O.zeroSet ∩ ball x (8 * (Ξ Γ)⁻¹ * D.stageRadius st (sgs st) x),
                Kk.starProjection w = c) ∧
              (∀ z ∈ ball x (D.stageRadius st (sgs st) x), Kk.starProjection (O.ambient z) = c)) ∧
          (∀ (x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
            (ℓ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ),
              (∀ i ∈ Φ.stageCloud st,
                (closedBall i (80 * (Ξ Γ)⁻¹ * D.stageRadius st (sgs st) i) ∩
                  ball x (8 * (Ξ Γ)⁻¹ * D.stageRadius st (sgs st) x)).Nonempty →
                D.stagePlane st i ≤ LinearMap.ker
                  (ℓ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ)) →
              ∀ w ∈ O.zeroSet ∩ ball x (8 * (Ξ Γ)⁻¹ * D.stageRadius st (sgs st) x),
                ℓ w = ∑ i ∈ O.hI.toFinset,
                  cloudWeight (Ξ Γ) (D.stageRadius st (sgs st)) O.hI i w * ℓ i) ∧
          ∀ x ∈ Φ.stageCloud st,
            ∀ ℓ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ,
              (∀ i ∈ Φ.stageCloud st,
                (closedBall i (80 * (Ξ Γ)⁻¹ * D.stageRadius st (sgs st) i) ∩
                  ball x (8 * (Ξ Γ)⁻¹ * D.stageRadius st (sgs st) x)).Nonempty →
                D.stagePlane st i ≤ LinearMap.ker
                  (ℓ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →ₗ[ℝ] ℝ)) →
              ∀ R₀ βm : ℝ,
              (∀ i ∈ Φ.stageCloud st,
                (closedBall i (80 * (Ξ Γ)⁻¹ * D.stageRadius st (sgs st) i) ∩
                  ball x (8 * (Ξ Γ)⁻¹ * D.stageRadius st (sgs st) x)).Nonempty →
                |ℓ i - R₀| ≤ βm) →
              ∀ z ∈ ball x (D.stageRadius st (sgs st) x),
                |ℓ (O.ambient z) - R₀| ≤ βm ∧
                  ‖ℓ.comp (fderiv ℝ O.ambient z)‖ ≤ 2 * cw * βm / D.stageRadius st (sgs st) x := by
  have h0 := boundaryStage_output (Kj := Kj) (Ξ := Ξ) (Γ := Γ) st hΓ hat hint
  refine h0.elim fun cw h1 => ⟨cw, h1.1, ?_⟩
  intro K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM S
    Φ D hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he Γs sgs egs hΓs hsg hmo h
  refine (h1.2 D hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he Γs sgs egs hΓs hsg hmo h).elim fun O => ?_
  refine ⟨O, rfl, ?_, ?_, ?_⟩
  · intro x hx Kk c hc
    exact O.locality_of_cloud hx Kk c hc
  · intro x ℓ hpl
    exact O.mean_of_cloud (x := x) ℓ hpl
  · intro x hx ℓ hpl R₀ βm hβ
    exact O.scalar_mean_value_estimate_of_cloud hx ℓ hpl R₀ βm hβ

end DifferentialGeometry.Geometry.Collapse

section SupplySlotsBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric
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

def isSlimEdgeOrZero : S.IntTag → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => true
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr _))) => false

def isSlimOrZero : S.IntTag → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr _))) => false

def stageTags : Fin 3 → Finset S.IntTag :=
  ![Finset.univ, Finset.univ.filter fun t => S.isSlimEdgeOrZero t = true,
    Finset.univ.filter fun t => S.isSlimOrZero t = true]

variable {S} in
theorem mem_stageTags_one {t : S.IntTag} :
    t ∈ S.stageTags 1 ↔ S.isSlimEdgeOrZero t = true := by
  change t ∈ Finset.univ.filter _ ↔ _
  simp

variable {S} in
theorem mem_stageTags_two {t : S.IntTag} :
    t ∈ S.stageTags 2 ↔ S.isSlimOrZero t = true := by
  change t ∈ Finset.univ.filter _ ↔ _
  simp

theorem stageTags_two_subset_one : S.stageTags 2 ⊆ S.stageTags 1 := by
  intro t ht
  have ht' := mem_stageTags_two.mp ht
  refine mem_stageTags_one.mpr ?_
  rcases t with t | t | t | t | t <;> simp_all [isSlimEdgeOrZero, isSlimOrZero]

theorem scaleTag_notMem_stageTags {st : Fin 3} (hst : st ≠ 0) :
    S.scaleTag ∉ S.stageTags st := by
  fin_cases st
  · exact absurd rfl hst
  · exact fun h => absurd (mem_stageTags_one.mp h) (by simp [isSlimEdgeOrZero])
  · exact fun h => absurd (mem_stageTags_two.mp h) (by simp [isSlimOrZero])

theorem edgeTag_notMem_stageTags {st : Fin 3} (hst : st ≠ 0) :
    S.edgeTag ∉ S.stageTags st := by
  fin_cases st
  · exact absurd rfl hst
  · exact fun h => absurd (mem_stageTags_one.mp h) (by simp [isSlimEdgeOrZero])
  · exact fun h => absurd (mem_stageTags_two.mp h) (by simp [isSlimOrZero])

theorem circleTag_notMem_stageTags {st : Fin 3} (hst : st ≠ 0)
    (j : S.CircleIdx) : (.inl j : S.IntTag) ∉ S.stageTags st := by
  fin_cases st
  · exact absurd rfl hst
  · exact fun h => absurd (mem_stageTags_one.mp h) (by simp [isSlimEdgeOrZero])
  · exact fun h => absurd (mem_stageTags_two.mp h) (by simp [isSlimOrZero])

theorem edgeBTag_notMem_stageTags_two (j : S.EdgeIdx) :
    (.inr (.inr (.inl j)) : S.IntTag) ∉ S.stageTags 2 :=
  fun h => absurd (mem_stageTags_two.mp h) (by simp [isSlimOrZero])

theorem slimTag_mem_stageTags (st : Fin 3) (j : S.SlimIdx) :
    (.inr (.inl j) : S.IntTag) ∈ S.stageTags st := by
  refine Fin.cases ?_
    (fun i => Fin.cases ?_ (fun k => Fin.cases ?_ (fun q => Fin.elim0 q) k) i) st
  · exact Finset.mem_univ _
  · exact mem_stageTags_one.mpr rfl
  · exact mem_stageTags_two.mpr rfl

end BoundarySupplyCore

def actualSlots (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr
    e T V vs ζ Λz θ W g δn n B oM) : BoundaryInteriorSlots S where
  stageTags := S.stageTags
  stageCore := fun st =>
    ⋃ m ∈ {m : S.MarkerIdx | S.markerStage m = st}, S.markerCore7 m
  stageEnlargement := fun st =>
    ⋃ m ∈ {m : S.MarkerIdx | S.markerStage m = st}, S.markerCore8 m
  cutoff := ![S.cutoffZero, S.cutoffOne, S.cutoffTwo]

section Slot

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

theorem actualSlots_stageCore (st : Fin 3) :
    (actualSlots S).stageCore st =
      ⋃ m ∈ {m : S.MarkerIdx | S.markerStage m = st}, S.markerCore7 m :=
  rfl

theorem actualSlots_stageEnlargement (st : Fin 3) :
    (actualSlots S).stageEnlargement st =
      ⋃ m ∈ {m : S.MarkerIdx | S.markerStage m = st}, S.markerCore8 m :=
  rfl

theorem actualSlots_stageTags : (actualSlots S).stageTags = S.stageTags :=
  rfl

theorem actualSlots_cutoff :
    (actualSlots S).cutoff 0 = S.cutoffZero ∧
      (actualSlots S).cutoff 1 = S.cutoffOne ∧
      (actualSlots S).cutoff 2 = S.cutoffTwo :=
  ⟨rfl, rfl, rfl⟩

theorem actualSlots_eq_cores :
    (actualSlots S).stageCore = (markerStageSlotsWithScale S).stageCore ∧
      (actualSlots S).stageEnlargement = (markerStageSlotsWithScale S).stageEnlargement ∧
      (actualSlots S).cutoff = (markerStageSlotsWithScale S).cutoff :=
  ⟨rfl, rfl, rfl⟩

theorem actualSlots_cloud_subset (hΔ : 0 ≤ Δ) (st : Fin 3) :
    (actualSlots S).stageCore st ⊆ (actualSlots S).stageEnlargement st :=
  markerStageSlotsWithScale_stageCore_subset_stageEnlargement S hΔ st

theorem actualSlots_stageCloud_subset (hΔ : 0 ≤ Δ) (st : Fin 3) :
    (actualSlots S).stageCloud st ⊆ (actualSlots S).stageCloudEnlarged st :=
  Set.image_mono (actualSlots_cloud_subset S hΔ st)

theorem actualSlots_scale_kept :
    S.scaleTag ∈ (actualSlots S).stageTags 0 :=
  Finset.mem_univ _

theorem mem_actualSlots_stageCore_circle {j q : W.pieceInterior ⊤}
    (hj : j ∈ S.stageCentres 0)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j < 200 * S.rho j)
    (hη : ‖S.circleEta j q‖ ≤ 7) : q ∈ (actualSlots S).stageCore 0 :=
  mem_markerStageSlotsWithScale_stageCore_circle S hj hd hη

theorem mem_actualSlots_stageCore_edge {j q : W.pieceInterior ⊤}
    (hj : j ∈ S.stageCentres 1)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j < 100 * Δ * S.rho j)
    (hη : |S.edgeEta j q| ≤ 7 * Δ) (ht : S.edgeHeightRaw q ≤ 7 * Δ) :
    q ∈ (actualSlots S).stageCore 1 :=
  mem_markerStageSlotsWithScale_stageCore_edge S hj hd hη ht

theorem mem_actualSlots_stageCore_slim {j q : W.pieceInterior ⊤}
    (hj : j ∈ S.stageCentres 2)
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j < 1000000 * Δ * S.rho j)
    (hη : |S.slimEta j q| ≤ 7 * (100000 * Δ)) : q ∈ (actualSlots S).stageCore 2 :=
  mem_markerStageSlotsWithScale_stageCore_slim S hj hd hη

theorem actualSlots_eq_empty_of_stageCentres {st : Fin 3}
    (h : S.stageCentres st = ∅) :
    (actualSlots S).stageCore st = ∅ ∧
      (actualSlots S).stageEnlargement st = ∅ :=
  markerStageSlotsWithScale_eq_empty_of_stageCentres S h

def actualSlotsInactiveSlot {D : BoundaryAugmentedData S (actualSlots S)}
    {st : Fin 3} (h : S.stageCentres st = ∅) (Kj : ℕ) (Ξ sg cw : ℝ) :
    BoundaryStageSlot D st Kj Ξ sg cw :=
  .inactive (actualSlots_eq_empty_of_stageCentres S h).1
    (actualSlots_eq_empty_of_stageCentres S h).2

theorem slimVector_stageProj (st : Fin 3) (j : S.SlimIdx)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.slimVector j ((actualSlots S).stageProj st y) = S.slimVector j y := by
  have hmem : (Sum.inl (.inr (.inl j)) : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∈
      (actualSlots S).stageTagsAug st :=
    Finset.inl_mem_disjSum.mpr (S.slimTag_mem_stageTags st j)
  simp only [BoundarySupplyCore.slimVector, blockVectorCLM_apply,
    BoundaryInteriorSlots.stageProj, blockRestrict_apply, hmem, ite_true]

theorem slimMarker_stageProj (st : Fin 3) (j : S.SlimIdx)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.slimMarker j ((actualSlots S).stageProj st y) = S.slimMarker j y := by
  have hmem : (Sum.inl (.inr (.inl j)) : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∈
      (actualSlots S).stageTagsAug st :=
    Finset.inl_mem_disjSum.mpr (S.slimTag_mem_stageTags st j)
  exact blockMarkerCLM_blockRestrict _ hmem y

theorem cutoffTwo_stageProj (st : Fin 3)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.cutoffTwo ((actualSlots S).stageProj st y) = S.cutoffTwo y := by
  simp only [BoundarySupplyCore.cutoffTwo, Calculus.Cutoff.cfsUniformAxisCutoff, Calculus.Cutoff.cfsAxisGate,
    slimVector_stageProj, slimMarker_stageProj]

end Slot

end DifferentialGeometry.Geometry.Collapse

end SupplySlotsBody
