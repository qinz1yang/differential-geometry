module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedTransferStages
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeTable
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeCloudApplications

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

section

theorem beta_cube_cap {x D : ℝ} (hx : 0 < x) (hD : 1200 ≤ D)
    (hxD : x ≤ 1 / (2 * (1000000 * D))) : x ^ 3 * (1000000 * D) < 1 := by
  have hD0 : 0 < D := by linarith only [hD]
  have hD' : 0 < 1000000 * D := by positivity
  have hxle : x ≤ 1 := hxD.trans (by rw [div_le_one (by positivity)]; nlinarith only [hD])
  have h3 : x ^ 3 ≤ x := by
    have := pow_le_pow_of_le_one hx.le hxle (by norm_num : 1 ≤ 3)
    simpa using this
  have hk : 1 / (2 * (1000000 * D)) * (1000000 * D) = 1 / 2 := by field_simp
  have h4 : x * (1000000 * D) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hxD hD'.le).trans_eq hk
  calc
    x ^ 3 * (1000000 * D) ≤ x * (1000000 * D) :=
      mul_le_mul_of_nonneg_right h3 hD'.le
    _ ≤ 1 / 2 := h4
    _ < 1 := by norm_num

open Classical in
theorem exists_boundaryCircleTable_of_port
    (hport : ∀ {ν Γ sg eg : ℝ}, 0 < Γ → Γ < 1 → 0 < sg → sg < Γ / 200 →
      sg < Γ ^ 3 / (100 * tcpGraphConst) → 0 < eg → eg < 1 / 100 → eg < Γ * sg / 100 →
      0 < ν → ν < 1 →
      ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ ηc θt : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧
      0 < ηc ∧ 0 < θt ∧ θt < 1 ∧ ∀ Δ : ℝ, 1200 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
        {B : NearlyCuspidalBoundary W g K δn}
        {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
        (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
          θ W g δn n B oM),
        0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 10 ^ 6 * Δ * Λ < 1 / 10 ^ 5 →
        4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θt ^ 2 / 1000 → μ * Δ ≤ θt / 100 →
        3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ → βc ≤ ηc →
        b ≤ η₁ → β 1 ≤ η₁ → 0 < σs → σs ≤ θt ^ 2 / 1000 → vs ≤ θt / 100 → 0 < ζ →
        ζ ≤ θt ^ 2 / 1000 → εr ≤ θt / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
        1000 * tcpGraphConst * Δ * Λ < eg →
        0 < Δ → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 → 0 < b → e ≤ 1 / 10 →
        S.SeparatedCollarZero →
        letI := inducedMetricSpace S.completion.metric
        ∃ (Ψ : W.pieceInterior ⊤ → ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
          (Kint : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ]
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
          (Pc : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ] ℝ²)
          (rpre : (actualSlots S).stageCloudEnlarged 0 → W.pieceInterior ⊤)
          (pre : (actualSlots S).stageCloud 0 → W.pieceInterior ⊤)
          (ref : (actualSlots S).stageCloud 0 → W.pieceInterior ⊤),
        (∀ a ∈ S.stageCentres 0, ContDiff ℝ 2 (Kint a ∘ Ψ a) ∧ ∀ u,
          ‖fderiv ℝ (Kint a ∘ Ψ a) u‖ ≤ tcpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ (Kint a ∘ Ψ a)) u‖ ≤
            tcpGraphConst) ∧
        (∀ a ∈ S.stageCentres 0, (∀ z, ‖Pc a z‖ ≤ ‖z‖) ∧ (∀ u, Pc a ((Kint a ∘ Ψ a) u) = u) ∧
          ∀ x : W.pieceInterior ⊤, (dist x a < 200 * S.rho a ∧ ‖S.circleEta a x‖ ≤ 8) →
            Pc a ((S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) (S.interiorMapOn x)) =
              S.circleEta a x) ∧
        (∀ a ∈ S.stageCentres 0, ∀ u,
          DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) ((Kint a ∘ Ψ a) u) = (Kint a ∘ Ψ a) u) ∧
        (∀ a ∈ S.stageCentres 0, ∀ x : W.pieceInterior ⊤, (dist x a < 200 * S.rho a ∧
          ‖S.circleEta a x‖ ≤ 8) →
          ‖(S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) (S.interiorMapOn x) -
              (Kint a ∘ Ψ a) (S.circleEta a x)‖ < eg ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) x,
            ‖(S.rho a)⁻¹ • mvfderiv 𝓘(ℝ, E3)
                (fun y => DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) (S.interiorMapOn y)) x w -
                fderiv ℝ (Kint a ∘ Ψ a) (S.circleEta a x) (mvfderiv 𝓘(ℝ, E3) (S.circleEta
                  a) x w)‖ ≤
              eg * Real.sqrt ((S.rho a)⁻¹ ^ 2 * S.completion.metric.inner x w w)) ∧
        (∀ x, (actualSlots S).stageProj 0 (S.boundaryOriginalMap (rpre x).val) = x.1) ∧
        (∀ x, ref x ∈ S.stageCentres 0 ∧ (dist (pre x) (ref x) < 200 * S.rho (ref x) ∧
          ‖S.circleEta (ref x) (pre x)‖ ≤ 7) ∧
          dist (pre x) (ref x) < boundaryStageDomain Δ 0 * S.rho (ref x) ∧
          (actualSlots S).stageProj 0 (S.boundaryOriginalMap (pre x).val) = x.1) ∧
        (∀ x (hx : x ∈ (actualSlots S).stageCloud 0),
          ∀ y ∈ (actualSlots S).stageCloudEnlarged 0,
            ‖augIntProjCLM (y - x)‖ ≤ sg * S.rho (ref ⟨x, hx⟩) / Γ →
            ∃ q : W.pieceInterior ⊤, (dist q (ref ⟨x, hx⟩) < 200 * S.rho (ref ⟨x, hx⟩) ∧
              ‖S.circleEta (ref ⟨x, hx⟩) q‖ ≤ 8) ∧
              dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 0 * S.rho (ref ⟨x, hx⟩) ∧
              (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) = y) ∧
        (∀ x (hx : x ∈ (actualSlots S).stageCloud 0), ∀ u : ℝ²,
          ‖u - S.circleEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)‖ ≤ 2 * sg / Γ →
          ∃ q : W.pieceInterior ⊤, (dist q (ref ⟨x, hx⟩) < 200 * S.rho (ref ⟨x, hx⟩) ∧
            ‖S.circleEta (ref ⟨x, hx⟩) q‖ ≤ 8) ∧
            dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 0 * S.rho (ref ⟨x, hx⟩) ∧
            S.circleEta (ref ⟨x, hx⟩) q = u ∧
            (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) ∈
              (actualSlots S).stageCloudEnlarged 0) ∧
        (∀ x (hx : x ∈ (actualSlots S).stageCloud 0), ∀ q : W.pieceInterior ⊤,
          (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) = x →
          (dist q (ref ⟨x, hx⟩) < 200 * S.rho (ref ⟨x, hx⟩) ∧ ‖S.circleEta (ref ⟨x, hx⟩) q‖ ≤
            8) ∧ dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 0 * S.rho (ref ⟨x, hx⟩) ∧
            S.circleEta (ref ⟨x, hx⟩) q = S.circleEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) ∧
        (∀ x (hx : x ∈ (actualSlots S).stageCloud 0), ∀ q : W.pieceInterior ⊤,
          (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) = x →
          ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) < S.rho q / 5 →
            ∀ v : ℝ², ((fderiv ℝ (Kint (ref ⟨x, hx⟩) ∘ Ψ (ref ⟨x, hx⟩))
              (S.circleEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) v) (S.markerTag m)).snd = 0) ∧
        (∀ a ∈ S.stageCentres 0, ∀ m : S.MarkerIdx,
          S.rho (S.markerCentre m) ≤ smallBlockFactor 0 * S.rho a →
          ∀ u, (Kint a ∘ Ψ a) u (S.markerTag m) = 0) ∧
        (∀ εc σ' : ℝ, 0 < εc → 0 ≤ σ' → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
          (m : S.MarkerIdx), S.markerStage m = 0 → ∀ p ∈ S.markerCore7 m,
          ∀ y (hy : y ∈ (actualSlots S).stageCloud 0),
            (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈ (actualSlots
              S).stageCloudEnlarged 0
                then rpre ⟨y, hyT⟩ else x₀))) ∩
              ball ((actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val))
                (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 0
                    (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 0
                  then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
            S.markerCLM m y = S.rho (S.markerCentre m) ∧
            ∀ v : ℝ², ((fderiv ℝ (Kint (ref ⟨y, hy⟩) ∘ Ψ (ref ⟨y, hy⟩))
              (S.circleEta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.markerTag m)).snd = 0) ∧
        (∀ εc σ' : ℝ, 0 < εc → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
          (k : S.ZeroIdx) (p : W.pieceInterior ⊤),
          (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val) ∈
            (actualSlots S).stageCloud 0 →
          200 * S.zeroRadius k / T < S.rho p →
          ∀ y (hy : y ∈ (actualSlots S).stageCloud 0),
            (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈ (actualSlots
              S).stageCloudEnlarged 0
                then rpre ⟨y, hyT⟩ else x₀))) ∩
              ball ((actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val))
                (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 0
                    (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 0
                  then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
            S.zeroBlockCLM k y = 0 ∧
            ∀ v : ℝ², (fderiv ℝ (Kint (ref ⟨y, hy⟩) ∘ Ψ (ref ⟨y, hy⟩))
              (S.circleEta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.zeroTag k) = 0) ∧
        (∀ a ∈ S.stageCentres 0, ∀ u v : ℝ²,
          ((fderiv ℝ (Kint a ∘ Ψ a) u v) S.scaleTag).snd = 0))
    {ν Γ sg eg : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1)
    (hsg : 0 < sg) (hsgΓ : sg < Γ / 250)
    (hsgC : sg < Γ ^ 3 / (125 * (tcpGraphConst + 2 * bmConst)))
    (heg : 0 < eg) (heg1 : eg < 1 / 100) (hegΓ : eg < Γ * sg / 100) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ ηc θt : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧
    0 < ηc ∧ 0 < θt ∧ θt < 1 ∧ ∀ Δ : ℝ, 1200 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
      {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
      {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
      {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
      {B : NearlyCuspidalBoundary W g K δn}
      {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
      (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
        θ W g δn n B oM),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 10 ^ 6 * Δ * Λ < 1 / 10 ^ 5 →
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θt ^ 2 / 1000 → μ * Δ ≤ θt / 100 →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ → βc ≤ ηc →
      b ≤ η₁ → β 1 ≤ η₁ → 0 < σs → σs ≤ θt ^ 2 / 1000 → vs ≤ θt / 100 → 0 < ζ →
      ζ ≤ θt ^ 2 / 1000 → εr ≤ θt / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
      1000 * tcpGraphConst * Δ * Λ < eg / 2 →
      0 < Δ → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 → 0 < b → e ≤ 1 / 10 →
      0 ≤ θ → 16 * bmConst * θ ≤ eg →
      S.SeparatedCollarZero →
      ∃ R : BoundaryStageReferences (actualSlots S) 0 ℝ² S.circleEta
        S.circleRow, BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg := by
  have hC1 : 0 < tcpGraphConst := lt_of_lt_of_le one_pos one_le_tcpGraphConst
  obtain ⟨hsgΓ', hsgC', hegΓ', -⟩ := transfer_numbers (θ := 0) hΓ hC1 hsgΓ hsgC heg hegΓ
    (by simpa using heg.le)
  obtain ⟨σ, hσ, hσ1, η₂, γ₀, ηc, θt, hη₂, hγ₀, hηc, hθt, hθt1, h⟩ :=
    @hport ν Γ (5 / 4 * sg) (eg / 2) hΓ hΓ1 (mul_pos (by norm_num) hsg) hsgΓ' hsgC'
      (div_pos heg (by norm_num)) (by linarith only [heg1]) hegΓ' hν hν1
  clear hport
  refine ⟨σ, hσ, hσ1, η₂, min γ₀ 1, ηc, θt, hη₂, lt_min hγ₀ one_pos, hηc, hθt, hθt1, ?_⟩
  intro Δ hΔ
  obtain ⟨η₁, hη₁, h'⟩ := h Δ hΔ
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  refine ⟨min η₁ (1 / (2 * (1000000 * Δ))),
    lt_min hη₁ (one_div_pos.mpr (mul_pos (by norm_num) (mul_pos (by norm_num) hΔ0))), ?_⟩
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM S
    hΛ hμ hτ hΛΔ hLmax he40 hT hε0 hε1 hσc0 hσcθ hμΔ hβ3 hβ31 hβ2σ hβ2η hγ hγc0 hγc hβc hb1 hβ1η
    hσs0 hσsθ hvs hζ0 hζθ hεr hΛz hσL hC hΔ0' hΔΛ hV hβ1 hb he hθ h16 hsep
  have hβ1' : β 1 ≤ 1 / (2 * (1000000 * Δ)) := hβ1η.trans (min_le_right _ _)
  have hreq : β 1 ^ 3 * (1000000 * Δ) < 1 := beta_cube_cap hβ1 hΔ hβ1'
  have hΛΔ' : 1000000 * Δ * Λ < 1 / 100000 := by norm_num at hΛΔ ⊢; linarith only [hΛΔ]
  exact S.exists_boundaryCircleSpec_of_port hΓ hΓ1 hsg hsgΓ hsgC heg hegΓ hΛ
    (by linarith only [hΔ]) hμ hτ hΔΛ hV hβ1 hb he hΛΔ' hreq (hγ.trans (min_le_right _ _)) hθ h16
    hsep
    (h' S hΛ hμ hτ hΛΔ hLmax he40 hT hε0 hε1 hσc0 hσcθ hμΔ hβ3 hβ31 hβ2σ hβ2η
      (hγ.trans (min_le_left _ _)) hγc0 (hγc.trans (min_le_left _ _)) hβc
      (hb1.trans (min_le_left _ _)) (hβ1η.trans (min_le_left _ _)) hσs0 hσsθ hvs hζ0 hζθ hεr hΛz
      hσL hC hΔ0' hΔΛ hV hβ1 hb he hsep)

end

section

open Classical in
theorem port_edge_interior_table_transfer {Γ sg eg : ℝ} (hΓ : 0 < Γ) (hsg : 0 < sg)
    (hsgΓ : sg < Γ / 250) (heg : 0 < eg) (heg1 : eg < 1 / 100) :
    ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 / 1000000 → ∀ Δ : ℝ, 1200 ≤ Δ →
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
    ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
      {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
      {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
      {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
      {B : NearlyCuspidalBoundary W g K δn} {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤)
        3}
      (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
        θ W g δn n B oM),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 10 ^ 6 * Δ * Λ < 1 / 10 ^ 5 →
      e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
      b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax →
      σc ≤ ((eg / 2) / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → μ * Δ < (eg / 2) / (20 *
        egpGraphConst) / 100 →
      0 < σs → σs ≤ ((eg / 2) / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
      vs < (eg / 2) / (20 * egpGraphConst) / 100 → 0 < ζ →
      ζ ≤ ((eg / 2) / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
      εr < (eg / 2) / (20 * egpGraphConst) / (100 * (1000000 * Δ)) → β 2 = β₂ →
      0 < Δ → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 → 0 < b → e ≤ 1 / 10 →
      S.SeparatedCollarZero →
      letI := inducedMetricSpace S.completion.metric
      ∃ (Ψ : W.pieceInterior ⊤ → ℝ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
        (Kint : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ]
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
        (Pc : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ] ℝ)
        (rpre : (actualSlots S).stageCloudEnlarged 1 → W.pieceInterior ⊤)
        (pre : (actualSlots S).stageCloud 1 → W.pieceInterior ⊤)
        (ref : (actualSlots S).stageCloud 1 → W.pieceInterior ⊤),
      (∀ a ∈ S.stageCentres 1, ContDiff ℝ 2 (Kint a ∘ Ψ a) ∧ ∀ u,
        ‖fderiv ℝ (Kint a ∘ Ψ a) u‖ ≤ egpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ (Kint a ∘ Ψ a)) u‖ ≤
          egpGraphConst) ∧
      (∀ a ∈ S.stageCentres 1, (∀ z, ‖Pc a z‖ ≤ ‖z‖) ∧ (∀ u, Pc a ((Kint a ∘ Ψ a) u) = u) ∧
        ∀ x : W.pieceInterior ⊤, (dist x a < 100 * Δ * S.rho a ∧ |S.edgeEta a x| ≤ 8 * Δ ∧
          S.edgeHeightRaw x ≤ 8 * Δ) →
          Pc a ((S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 1) (S.interiorMapOn x)) =
            S.edgeEta a x) ∧
      (∀ a ∈ S.stageCentres 1, ∀ u,
        DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 1) ((Kint a ∘ Ψ a) u) = (Kint a ∘ Ψ a) u) ∧
      (∀ a ∈ S.stageCentres 1, ∀ x : W.pieceInterior ⊤, (dist x a < 100 * Δ * S.rho a ∧
        |S.edgeEta a x| ≤ 8 * Δ ∧ S.edgeHeightRaw x ≤ 8 * Δ) →
        ‖(S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 1) (S.interiorMapOn x) -
            (Kint a ∘ Ψ a) (S.edgeEta a x)‖ < (eg / 2) ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x,
          ‖(S.rho a)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (fun y => DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 1) (S.interiorMapOn y)) x w -
              fderiv ℝ (Kint a ∘ Ψ a) (S.edgeEta a x) (mvfderiv 𝓘(ℝ, E3) (S.edgeEta a) x
                w)‖ ≤
            (eg / 2) * Real.sqrt ((S.rho a)⁻¹ ^ 2 * S.completion.metric.inner x w w)) ∧
      (∀ x, (actualSlots S).stageProj 1 (S.boundaryOriginalMap (rpre x).val) = x.1) ∧
      (∀ x, ref x ∈ S.stageCentres 1 ∧ (dist (pre x) (ref x) < 100 * Δ * S.rho (ref x) ∧
        |S.edgeEta (ref x) (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ) ∧
        dist (pre x) (ref x) < boundaryStageDomain Δ 1 * S.rho (ref x) ∧
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 1),
        ∀ y ∈ (actualSlots S).stageCloudEnlarged 1,
          ‖augIntProjCLM (y - x)‖ ≤ (5 / 4 * sg) * S.rho (ref ⟨x, hx⟩) / Γ →
          ∃ q : W.pieceInterior ⊤, (dist q (ref ⟨x, hx⟩) < 100 * Δ * S.rho (ref ⟨x, hx⟩) ∧
            |S.edgeEta (ref ⟨x, hx⟩) q| ≤ 8 * Δ ∧ S.edgeHeightRaw q ≤ 8 * Δ) ∧
            dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 1 * S.rho (ref ⟨x, hx⟩) ∧
            (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) = y) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 1), ∀ u : ℝ,
        ‖u - S.edgeEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)‖ ≤ 2 * (5 / 4 * sg) / Γ →
        ∃ q : W.pieceInterior ⊤, (dist q (ref ⟨x, hx⟩) < 100 * Δ * S.rho (ref ⟨x, hx⟩) ∧
          |S.edgeEta (ref ⟨x, hx⟩) q| ≤ 8 * Δ ∧ S.edgeHeightRaw q ≤ 8 * Δ) ∧
          dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 1 * S.rho (ref ⟨x, hx⟩) ∧
          S.edgeEta (ref ⟨x, hx⟩) q = u ∧
          (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) ∈
            (actualSlots S).stageCloudEnlarged 1) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 1), ∀ q : W.pieceInterior ⊤,
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) = x →
        (dist q (ref ⟨x, hx⟩) < 100 * Δ * S.rho (ref ⟨x, hx⟩) ∧ |S.edgeEta (ref ⟨x, hx⟩) q| ≤
          8 * Δ ∧ S.edgeHeightRaw q ≤ 8 * Δ) ∧ dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 1 * S.rho
          (ref ⟨x, hx⟩) ∧
          S.edgeEta (ref ⟨x, hx⟩) q = S.edgeEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) ∧
      (∀ sel : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → W.pieceInterior ⊤,
        (∀ x ∈ (actualSlots S).stageCloudEnlarged 1,
          (actualSlots S).stageProj 1 (S.boundaryOriginalMap (sel x).val) = x) →
        ∀ L' : ℝ, 0 ≤ L' → L' * (5 / 4 * sg) ≤ 1 / 5 →
        ∀ x ∈ (actualSlots S).stageCloudEnlarged 1,
        ∀ y ∈ (actualSlots S).stageCloudEnlarged 1,
          dist y x ≤ L' * max ((5 / 4 * sg) * S.rho (sel y)) ((5 / 4 * sg) * S.rho (sel x)) →
          (5 / 4 * sg) * S.rho (sel x) / (5 / 3) ≤ (5 / 4 * sg) * S.rho (sel y) ∧
            (5 / 4 * sg) * S.rho (sel y) ≤ 5 / 3 * ((5 / 4 * sg) * S.rho (sel x))) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 1), ∀ q : W.pieceInterior ⊤,
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) = x →
        ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) < S.rho q / 5 →
          ∀ v : ℝ, ((fderiv ℝ (Kint (ref ⟨x, hx⟩) ∘ Ψ (ref ⟨x, hx⟩))
            (S.edgeEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) v) (S.markerTag m)).snd = 0) ∧
      (∀ a ∈ S.stageCentres 1, ∀ m : S.MarkerIdx,
        S.rho (S.markerCentre m) ≤ smallBlockFactor 1 * S.rho a →
        ∀ u, (Kint a ∘ Ψ a) u (S.markerTag m) = 0) ∧
      (∀ εc σ' : ℝ, 0 < εc → 0 ≤ σ' → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
        (m : S.MarkerIdx), S.markerStage m = 1 → ∀ p ∈ S.markerCore7 m,
        ∀ y (hy : y ∈ (actualSlots S).stageCloud 1),
          (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈ (actualSlots
            S).stageCloudEnlarged 1
              then rpre ⟨y, hyT⟩ else x₀))) ∩
            ball ((actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val))
              (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 1
                  (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 1
                then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
          S.markerCLM m y = S.rho (S.markerCentre m) ∧
          ∀ v : ℝ, ((fderiv ℝ (Kint (ref ⟨y, hy⟩) ∘ Ψ (ref ⟨y, hy⟩))
            (S.edgeEta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.markerTag m)).snd = 0) ∧
      (∀ εc σ' : ℝ, 0 < εc → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
        (k : S.ZeroIdx) (p : W.pieceInterior ⊤),
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val) ∈
          (actualSlots S).stageCloud 1 →
        200 * S.zeroRadius k / T < S.rho p →
        ∀ y (hy : y ∈ (actualSlots S).stageCloud 1),
          (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈ (actualSlots
            S).stageCloudEnlarged 1
              then rpre ⟨y, hyT⟩ else x₀))) ∩
            ball ((actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val))
              (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 1
                  (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 1
                then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
          S.zeroBlockCLM k y = 0 ∧
          ∀ v : ℝ, (fderiv ℝ (Kint (ref ⟨y, hy⟩) ∘ Ψ (ref ⟨y, hy⟩))
            (S.edgeEta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.zeroTag k) = 0)
  := port_edge_interior_table (sg := 5 / 4 * sg) (eg := eg / 2) hΓ
    (by linarith only [hsg]) (by linarith only [hsgΓ]) (by linarith only [heg])
    (by linarith only [heg1])

theorem port_edge_cloud_scale_core {Δ : ℝ} (hΔ : 1200 ≤ Δ) {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
    {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
    {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
    {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
    {B : NearlyCuspidalBoundary W g K δn}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
    (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      θ W g δn n B oM)
    (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (hΛΔ : 10 ^ 6 * Δ * Λ < 1 / 10 ^ 5)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hΛzT : 20 * Λz ≤ T) (hΔ0 : 0 < Δ)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he10 : e ≤ 1 / 10)
    (hsep : S.SeparatedCollarZero)
    {x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hx : x ∈ (actualSlots S).stageCloud 1) {q₁ q₂ : W.pieceInterior ⊤}
    (h1 : (actualSlots S).stageProj 1 (S.boundaryOriginalMap q₁.val) = x)
    (h2 : (actualSlots S).stageProj 1 (S.boundaryOriginalMap q₂.val) = x) :
    S.rho q₁ ≤ 5 / 3 * S.rho q₂ ∧ S.rho q₂ ≤ 5 / 3 * S.rho q₁ := by
  have hxT := actualSlots_stageCloud_subset S hΔ0.le 1 hx
  exact ⟨port_edge_cloud_scale Δ hΔ S hΛ hμ hτ hΛΔ he hT hΛzT hΔ0 hΔΛ hV hβ1 hb he10 hsep
    x hxT q₁ q₂ h1 h2, port_edge_cloud_scale Δ hΔ S hΛ hμ hτ hΛΔ he hT hΛzT hΔ0 hΔΛ hV hβ1
    hb he10 hsep x hxT q₂ q₁ h2 h1⟩

end

private theorem boundaryEdge_sigma_bound_BAUGC {eg σc : ℝ}
    (heg : 0 < eg) (heg1 : eg < 1 / 100)
    (hσc : σc ≤ (eg / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8) : σc ≤ 1 := by
  have hC : 1 ≤ egpGraphConst := one_le_egpGraphConst
  have hCpos : 0 < egpGraphConst := lt_of_lt_of_le zero_lt_one hC
  have hx : eg / 2 / (20 * egpGraphConst) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [heg1, hC]
  have hx0 : 0 ≤ eg / 2 / (20 * egpGraphConst) := by positivity
  have hx2 : (eg / 2 / (20 * egpGraphConst)) ^ 2 ≤ 1 := pow_le_one₀ hx0 hx
  have hx3 : (eg / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hx2.trans (by norm_num)
  exact hσc.trans hx3

theorem exists_boundaryEdgeTable {Γ sg eg : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1)
    (hsg : 0 < sg) (hsgΓ : sg < Γ / 250)
    (hsgC : sg < Γ ^ 3 / (125 * (egpGraphConst + 2 * bmConst)))
    (heg : 0 < eg) (heg1 : eg < 1 / 100) (hegΓ : eg < Γ * sg / 100) :
    ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 / 1000000 → ∀ Δ : ℝ, 1200 ≤ Δ →
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
    ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
      {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
      {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
      {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
      {B : NearlyCuspidalBoundary W g K δn}
      {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
      (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
        θ W g δn n B oM),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 10 ^ 6 * Δ * Λ < 1 / 10 ^ 5 →
      e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
      b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax →
      0 ≤ σc → σc ≤ (eg / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
      μ * Δ < eg / 2 / (20 * egpGraphConst) / 100 →
      0 < σs → σs ≤ (eg / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
      vs < eg / 2 / (20 * egpGraphConst) / 100 → 0 < ζ →
      ζ ≤ (eg / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
      εr < eg / 2 / (20 * egpGraphConst) / (100 * (1000000 * Δ)) → β 2 = β₂ →
      0 < Δ → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 → 0 < b → e ≤ 1 / 10 →
      0 ≤ θ → 16 * bmConst * θ ≤ eg →
      S.SeparatedCollarZero →
      ∃ R : BoundaryStageReferences (actualSlots S) 1 ℝ S.edgeEta
        S.edgeRow, BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg := by
  intro β₂ hβ₂ hβ₂1 Δ hΔ
  obtain ⟨Lc, η₀, hLc, hη₀, h⟩ :=
    port_edge_interior_table_transfer hΓ hsg hsgΓ heg heg1 β₂ hβ₂ hβ₂1 Δ hΔ
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1200) hΔ
  refine ⟨Lc, min η₀ (1 / (2 * (1000000 * Δ))), hLc, lt_min hη₀ (by positivity), ?_⟩
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM S
    hΛ hμ hτ hΛΔ he40 hT hΛz hbη hs hβ1η hLcL hσc0 hσc hμΔ hσs0 hσs hvs hζ0 hζθ hζΔ hεr hβ2
    hΔ0' hΔΛ hV hβ1 hb he hθ h16 hsep
  have hβ1' : β 1 ≤ 1 / (2 * (1000000 * Δ)) := hβ1η.trans (min_le_right _ _)
  have hreq : β 1 ^ 3 * (1000000 * Δ) < 1 :=
    beta_cube_cap hβ1 hΔ hβ1'
  have hΛΔ' : 1000000 * Δ * Λ < 1 / 100000 := by
    norm_num only at hΛΔ
    exact hΛΔ
  have hσc1 : σc ≤ 1 := boundaryEdge_sigma_bound_BAUGC heg heg1 hσc
  exact S.exists_boundaryEdgeSpec_of_port hΓ hΓ1 hsg hsgΓ hsgC heg hegΓ hΛ (by linarith) hμ
    hτ hΔΛ hV hβ1 hb he hΛΔ' hreq hσc0 hσc1 hθ h16 hsep
    (h S hΛ hμ hτ hΛΔ he40 hT hΛz (hbη.trans (min_le_left _ _)) hs (hβ1η.trans (min_le_left _ _))
      hLcL hσc hμΔ hσs0 hσs hvs hζ0 hζθ hζΔ hεr hβ2 hΔ0' hΔΛ hV hβ1 hb he hsep)
    (port_edge_cloud_scale Δ hΔ S hΛ hμ hτ hΛΔ he40 hT hΛz hΔ0' hΔΛ hV hβ1 hb he hsep)

end DifferentialGeometry.Geometry.Collapse
