module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEnhancedPlaneSpecWithComparableRadii
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.SelectionMeanBounds
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Chain
public import DifferentialGeometry.Topology.Compactness.UniformPositivity
import all Mathlib.Geometry.Manifold.Submersion

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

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

namespace LocalExport

variable {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g} {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : BoundaryStage.Slots P M F}

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStage.AugmentedData.EnhancedPlaneSpecWithComparableRadii.stage_inputs
    (D : BoundaryStage.AugmentedData P M Bscale F Φ)
    {Γs sgs egs : Fin 3 → ℝ} {st : Fin 3}
    (h : D.EnhancedPlaneSpecWithComparableRadii Γs sgs egs st) :
    Φ.stageCore st ⊆ Φ.stageEnlargement st ∧
    (∀ L' : ℝ, 0 ≤ L' → L' * sgs st ≤ 1 / 5 →
      ∀ x ∈ Φ.stageCloudEnlarged st, ∀ y ∈ Φ.stageCloudEnlarged st,
        dist y x ≤ L' * max (D.stageRadius st (sgs st) y) (D.stageRadius st (sgs st) x) →
        D.stageRadius st (sgs st) x / (5 / 3) ≤ D.stageRadius st (sgs st) y ∧
          D.stageRadius st (sgs st) y ≤ 5 / 3 * D.stageRadius st (sgs st) x) ∧
    (∀ x ∈ Φ.stageCloudEnlarged st,
      Φ.stageProj st (Φ.stageMap (D.stageSel st x).val) = x) ∧
    (∀ x ∈ Φ.stageCloud st, Module.finrank ℝ (D.stagePlane st x) = gafStageDim st) ∧
    ∀ x ∈ Φ.stageCloud st,
      hausdorffEDist (Φ.stageCloudEnlarged st ∩ ball x (D.stageRadius st (sgs st) x / Γs st))
        ((AffineSubspace.mk' x (D.stagePlane st x) :
            Set (BoundaryAmbient (BoundaryStage.BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
              (Fin P.cusp.count))) ∩
          ball x (D.stageRadius st (sgs st) x / Γs st)) ≤
        ENNReal.ofReal (Γs st * D.stageRadius st (sgs st) x) := by
  fin_cases st
  · have hc : BoundaryStage.BoundaryEnhancedPlaneSpecWithComparableRadii D.circle (Γs 0) (sgs 0) (egs 0) := h
    have hsel := D.circle.planes.rsel_spec (Classical.arbitrary _)
      (fun q : W.pieceInterior ⊤ => Φ.stageProj 0 (Φ.stageMap q.val))
      fun x => D.circle.rpre_spec x
    exact ⟨hc.cloud_subset, hc.radius_mcb _ hsel, hsel, fun x hx => (hc.dimension x hx).1,
      hc.cloudy _ hsel⟩
  · have hc : BoundaryStage.BoundaryEnhancedPlaneSpecWithComparableRadii D.edge (Γs 1) (sgs 1) (egs 1) := h
    have hsel := D.edge.planes.rsel_spec (Classical.arbitrary _)
      (fun q : W.pieceInterior ⊤ => Φ.stageProj 1 (Φ.stageMap q.val))
      fun x => D.edge.rpre_spec x
    exact ⟨hc.cloud_subset, hc.radius_mcb _ hsel, hsel, fun x hx => (hc.dimension x hx).1,
      hc.cloudy _ hsel⟩
  · have hc : BoundaryStage.BoundaryEnhancedPlaneSpecWithComparableRadii D.slim (Γs 2) (sgs 2) (egs 2) := h
    have hsel := D.slim.planes.rsel_spec (Classical.arbitrary _)
      (fun q : W.pieceInterior ⊤ => Φ.stageProj 2 (Φ.stageMap q.val))
      fun x => D.slim.rpre_spec x
    exact ⟨hc.cloud_subset, hc.radius_mcb _ hsel, hsel, fun x hx => (hc.dimension x hx).1,
      hc.cloudy _ hsel⟩

theorem stageCloud_totallyBounded_and_radius_comparable (D : BoundaryStage.AugmentedData P M Bscale F Φ)
    {Γs sgs egs : Fin 3 → ℝ} {st : Fin 3}
    (h : D.EnhancedPlaneSpecWithComparableRadii Γs sgs egs st)
    (hcont : Continuous fun q : W.Carrier => Φ.stageProj st (Φ.stageMap q))
    {εa : ℝ} (hεa : 0 < εa) (hsg : 0 < sgs st)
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
  obtain ⟨rmin, R, hrmin, hrR⟩ :=
    DifferentialGeometry.Topology.Continuous.exists_pos_bounds_of_continuous Bscale.rho
      Bscale.smooth.continuous Bscale.rho_pos
  refine ⟨Set.image_mono hsub, (isCompact_range hcont).totallyBounded.subset ?_,
    ⟨sgs st * rmin, sgs st * R, mul_pos hsg hrmin,
      fun x _ => mul_le_mul_of_nonneg_left (hrR _).1 hsg.le,
      fun x _ => mul_le_mul_of_nonneg_left (hrR _).2 hsg.le⟩,
    hsp.2.1 _ (by positivity) hmo⟩
  rintro _ ⟨p, -, rfl⟩
  exact ⟨p.val, rfl⟩

end LocalExport

theorem exists_stageOutput_of_modulusAt {Kj : ℕ} {Ξ : ℝ → ℝ} {Γ : ℝ} (st : Fin 3) (hΓ : 0 < Γ)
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
        D.EnhancedPlaneSpecWithComparableRadii Γs sgs egs st →
        Nonempty (CloudManifold (gafStageDim st) Kj (Ξ Γ) cw (Φ.stageCloud st)
          (Φ.stageCloudEnlarged st) (D.stageRadius st (sgs st)) (D.stagePlane st)) := by
  obtain ⟨cw, hcw, hout⟩ := exists_stage_output_of_modulus hΓ hat hint
  refine ⟨cw, hcw, ?_⟩
  intro K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM S
    Φ D hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he Γs sgs egs hΓs hsg hmo h
  have hεa : 0 < Ξ Γ := by
    obtain ⟨⟨m, hm⟩, -⟩ := hat
    rw [hm]
    positivity
  have hsp :
      Φ.stageCore st ⊆ Φ.stageEnlargement st ∧
      (∀ L' : ℝ, 0 ≤ L' → L' * sgs st ≤ 1 / 5 →
        ∀ x ∈ Φ.stageCloudEnlarged st, ∀ y ∈ Φ.stageCloudEnlarged st,
          dist y x ≤ L' * max (D.stageRadius st (sgs st) y) (D.stageRadius st (sgs st) x) →
          D.stageRadius st (sgs st) x / (5 / 3) ≤ D.stageRadius st (sgs st) y ∧
            D.stageRadius st (sgs st) y ≤ 5 / 3 * D.stageRadius st (sgs st) x) ∧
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
    · have hc : BoundaryEnhancedPlaneSpecWithComparableRadii D.circle (Γs 0) (sgs 0) (egs 0) := h
      have hsel := D.circle.planes.rsel_spec (Classical.arbitrary _)
        (fun q : W.pieceInterior ⊤ => Φ.stageProj 0 (S.boundaryOriginalMap q.val))
        fun x => D.circle.rpre_spec x
      exact ⟨hc.cloud_subset, hc.radius_mcb _ hsel, hsel, fun x hx => (hc.dimension x hx).1,
        hc.cloudy _ hsel⟩
    · have hc : BoundaryEnhancedPlaneSpecWithComparableRadii D.edge (Γs 1) (sgs 1) (egs 1) := h
      have hsel := D.edge.planes.rsel_spec (Classical.arbitrary _)
        (fun q : W.pieceInterior ⊤ => Φ.stageProj 1 (S.boundaryOriginalMap q.val))
        fun x => D.edge.rpre_spec x
      exact ⟨hc.cloud_subset, hc.radius_mcb _ hsel, hsel, fun x hx => (hc.dimension x hx).1,
        hc.cloudy _ hsel⟩
    · have hc : BoundaryEnhancedPlaneSpecWithComparableRadii D.slim (Γs 2) (sgs 2) (egs 2) := h
      have hsel := D.slim.planes.rsel_spec (Classical.arbitrary _)
        (fun q : W.pieceInterior ⊤ => Φ.stageProj 2 (S.boundaryOriginalMap q.val))
        fun x => D.slim.rpre_spec x
      exact ⟨hc.cloud_subset, hc.radius_mcb _ hsel, hsel, fun x hx => (hc.dimension x hx).1,
        hc.cloudy _ hsel⟩
  have hin :
      Φ.stageCloud st ⊆ Φ.stageCloudEnlarged st ∧ TotallyBounded (Φ.stageCloud st) ∧
      (∃ rmin R : ℝ, 0 < rmin ∧ (∀ x ∈ Φ.stageCloud st, rmin ≤ D.stageRadius st (sgs st) x) ∧
        (∀ x ∈ Φ.stageCloud st, D.stageRadius st (sgs st) x ≤ R)) ∧
      ∀ x ∈ Φ.stageCloudEnlarged st, ∀ y ∈ Φ.stageCloudEnlarged st,
        dist y x ≤ 128 * (Ξ Γ)⁻¹ * max (D.stageRadius st (sgs st) y) (D.stageRadius st (sgs st) x) →
        D.stageRadius st (sgs st) x / (5 / 3) ≤ D.stageRadius st (sgs st) y ∧
          D.stageRadius st (sgs st) y ≤ 5 / 3 * D.stageRadius st (sgs st) x := by
    have hsub := hsp.1
    have hcont : Continuous fun q : W.Carrier => Φ.stageProj st (S.boundaryOriginalMap q) :=
      (Φ.stageProj st).continuous.comp
        (S.boundaryOriginalMap_smooth hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he).continuous
    obtain ⟨m, M, hm, hmM⟩ :=
      DifferentialGeometry.Topology.Continuous.exists_pos_bounds_of_continuous S.rho
        S.scale_spec.1.continuous S.rho_pos
    refine ⟨Set.image_mono hsub, (isCompact_range hcont).totallyBounded.subset ?_,
      ⟨sgs st * m, sgs st * M, mul_pos hsg hm,
        fun x _ => mul_le_mul_of_nonneg_left (hmM _).1 hsg.le,
        fun x _ => mul_le_mul_of_nonneg_left (hmM _).2 hsg.le⟩,
      hsp.2.1 _ (by positivity) hmo⟩
    rintro _ ⟨p, -, rfl⟩
    exact ⟨p.val, rfl⟩
  obtain ⟨rmin, R, hr, hlo, hhi⟩ := hin.2.2.1
  subst hΓs
  exact hout (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) (Φ.stageCloud st)
    (Φ.stageCloudEnlarged st) hin.1 hin.2.1 (D.stageRadius st (sgs st)) (D.stagePlane st)
    hsp.2.2.2.1 rmin R hr hlo hhi hin.2.2.2 hsp.2.2.2.2


namespace LocalExport

theorem exists_stageOutput_of_modulusAt {Kj : ℕ} {Ξ : ℝ → ℝ} {Γ : ℝ} (st : Fin 3) (hΓ : 0 < Γ)
    (hat : smoothingModulusAt (gafStageDim st) Kj (5 / 3) Ξ Γ)
    (hint : Γ * ((80 * (5 / 3) + 31) * (Ξ Γ)⁻¹ + 2) < 1) :
    ∃ cw : ℝ, 0 ≤ cw ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ}
        {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
        {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
        {M : BoundaryCompletion W g} {Bscale : BoundaryScale W g w Λ}
        {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
        {Φ : BoundaryStage.Slots P M F} (D : BoundaryStage.AugmentedData P M Bscale F Φ),
        ∀ Γs sgs egs : Fin 3 → ℝ, Γs st = Γ → 0 < sgs st →
          128 * (Ξ Γ)⁻¹ * sgs st ≤ 1 / 5 →
        (Continuous fun q : W.Carrier => Φ.stageProj st (Φ.stageMap q)) →
        D.EnhancedPlaneSpecWithComparableRadii Γs sgs egs st →
        Nonempty (CloudManifold (gafStageDim st) Kj (Ξ Γ) cw (Φ.stageCloud st)
          (Φ.stageCloudEnlarged st) (D.stageRadius st (sgs st)) (D.stagePlane st)) := by
  obtain ⟨cw, hcw, hout⟩ := exists_stage_output_of_modulus hΓ hat hint
  refine ⟨cw, hcw, ?_⟩
  intro K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W _ g δn oM
    P M Bscale F Φ D Γs sgs egs hΓs hsg hmo hcont h
  have hεa : 0 < Ξ Γ := by
    obtain ⟨⟨m, hm⟩, -⟩ := hat
    rw [hm]
    positivity
  have hin := stageCloud_totallyBounded_and_radius_comparable D h hcont hεa hsg hmo
  have hsp := h.stage_inputs
  obtain ⟨rmin, R, hr, hlo, hhi⟩ := hin.2.2.1
  subst hΓs
  exact hout (BoundaryAmbient (BoundaryStage.BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count)) (Φ.stageCloud st) (Φ.stageCloudEnlarged st) hin.1 hin.2.1
    (D.stageRadius st (sgs st)) (D.stagePlane st)
    hsp.2.2.2.1 rmin R hr hlo hhi hin.2.2.2 hsp.2.2.2.2

end LocalExport

theorem exists_stageSlot_with_mean {Kj : ℕ} {Ξ : ℝ → ℝ} {Γ : ℝ} (st : Fin 3)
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
        D.EnhancedPlaneSpecWithComparableRadii Γs sgs egs st →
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
  have h0 := exists_stageOutput_of_modulusAt (Kj := Kj) (Ξ := Ξ) (Γ := Γ) st hΓ hat hint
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
