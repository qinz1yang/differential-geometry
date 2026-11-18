module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEnhancedPlaneSpec
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceChain
public import DifferentialGeometry.Geometry.Fibration.SelectionMeanBounds
public import DifferentialGeometry.Topology.Compactness.UniformPositivity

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
