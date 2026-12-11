module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainFromPlaneModel
public import DifferentialGeometry.Geometry.Collapse.BoundaryEdgePlaneModelExistence
public import DifferentialGeometry.Geometry.Collapse.BoundarySlimPlaneModelExistence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortCircleTable

public section

section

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

open Classical in
theorem exists_boundaryAugmentedDataP_of_circlePort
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
    {ν : ℝ} {Γ Sg eg : Fin 3 → ℝ} (hΓ : ∀ j, 0 < Γ j) (hΓ1 : ∀ j, Γ j < 1)
    (hsg : ∀ j, 0 < Sg j) (hsgΓ : ∀ j, Sg j < Γ j / 250)
    (hsgC0 : Sg 0 < Γ 0 ^ 3 / (125 * (tcpGraphConst + 2 * bmConst)))
    (hsgC1 : Sg 1 < Γ 1 ^ 3 / (125 * (egpGraphConst + 2 * bmConst)))
    (hsgC2 : Sg 2 < Γ 2 ^ 3 / (125 * (sgpGraphBound + 2 * bmConst)))
    (heg : ∀ j, 0 < eg j) (heg1 : ∀ j, eg j < 1 / 100) (hegΓ : ∀ j, eg j < Γ j * Sg j / 100)
    (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ ηc θt : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧
    0 < ηc ∧ 0 < θt ∧ θt < 1 ∧
    ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 / 1000000 → ∀ Δ : ℝ, 1200 ≤ Δ →
    ∃ η₁ θs Lc η₀ : ℝ, 0 < η₁ ∧ 0 < θs ∧ θs < 1 ∧ 0 < Lc ∧ 0 < η₀ ∧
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
      1000 * tcpGraphConst * Δ * Λ < eg 0 / 2 →
      0 < Δ → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 → 0 < b → e ≤ 1 / 10 →
      b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax →
      σc ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
      μ * Δ < eg 1 / 2 / (20 * egpGraphConst) / 100 →
      0 < σs → σs ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
      vs < eg 1 / 2 / (20 * egpGraphConst) / 100 → 0 < ζ →
      ζ ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
      εr < eg 1 / 2 / (20 * egpGraphConst) / (100 * (1000000 * Δ)) → β 2 = β₂ →
      σs < θs ^ 2 / 10 ^ 6 → vs < θs / 100 →
      ζ < θs ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
      εr < θs / (100 * (1000000 * Δ)) → 0 ≤ εr →
      0 ≤ θ → (∀ j, 16 * bmConst * θ ≤ eg j) →
      S.SeparatedCollarZero →
      Nonempty (BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg) := by
  obtain ⟨σ, hσ, hσ1, η₂, γ₀, ηc, θt, hη₂, hγ₀, hηc, hθt, hθt1, hC⟩ :=
    exists_boundaryCircleTable_of_port hport (hΓ 0) (hΓ1 0) (hsg 0) (hsgΓ 0) hsgC0 (heg 0)
      (heg1 0) (hegΓ 0) hν hν1
  clear hport
  refine ⟨σ, hσ, hσ1, η₂, γ₀, ηc, θt, hη₂, hγ₀, hηc, hθt, hθt1,
    fun β₂ hβ₂ hβ₂1 Δ hΔ => ?_⟩
  obtain ⟨η₁, hη₁, hCΔ⟩ := hC Δ hΔ
  obtain ⟨Lc₁, η₀₁, hLc₁, hη₀₁, hE⟩ :=
    exists_boundaryEdgeTable (hΓ 1) (hΓ1 1) (hsg 1) (hsgΓ 1) hsgC1 (heg 1) (heg1 1)
      (hegΓ 1) β₂ hβ₂ hβ₂1 Δ hΔ
  obtain ⟨θs, hθs, hθs1, Lc₂, η₀₂, hLc₂, hη₀₂, hS⟩ :=
    exists_boundarySlimTable (hΓ 2) (hΓ1 2) (hsg 2) (hsgΓ 2) hsgC2 (heg 2) (heg1 2)
      (hegΓ 2) β₂ hβ₂ (hβ₂1.trans (by norm_num)) Δ hΔ
  refine ⟨η₁, θs, max Lc₁ Lc₂, min η₀₁ η₀₂, hη₁, hθs, hθs1, lt_max_of_lt_left hLc₁,
    lt_min hη₀₁ hη₀₂, ?_⟩
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM S
    hΛ hμ hτ hΛΔ hLmax he40 hT hε0 hε1 hσc0 hσcθ hμΔ hβ3 hβ31 hβ2σ hβ2η hγ hγc0 hγc hβc hb1
    hβ1η1 hσs0 hσsθ hvs hζ0 hζθ hεr hΛz hσL hCc hΔ0 hΔΛ hV hβ1 hb he
    hbη₀ hs hβ1η₀ hLcL hσcE hμΔE _ hσsE hvsE _ hζE hζΔE hεrE hβ2
    hσsS hvsS hζθS hζΔS hεrS hεr0 hθ hR hsep
  obtain ⟨R₀, hR₀⟩ := hCΔ S hΛ hμ hτ hΛΔ hLmax he40 hT hε0 hε1 hσc0 hσcθ hμΔ hβ3 hβ31 hβ2σ hβ2η
    hγ hγc0 hγc hβc hb1 hβ1η1 hσs0 hσsθ hvs hζ0 hζθ hεr hΛz hσL hCc hΔ0 hΔΛ hV hβ1 hb he hθ
    (hR 0) hsep
  obtain ⟨R₁, hR₁⟩ := hE S hΛ hμ hτ hΛΔ he40 hT hΛz (hbη₀.trans (min_le_left _ _)) hs
    (hβ1η₀.trans (min_le_left _ _)) ((le_max_left _ _).trans hLcL) hσc0 hσcE hμΔE hσs0 hσsE hvsE
    hζ0 hζE hζΔE hεrE hβ2 hΔ0 hΔΛ hV hβ1 hb he hθ (hR 1) hsep
  obtain ⟨R₂, hR₂⟩ := hS S hΛ hμ hτ hΛΔ he40 hT hΛz hβ2 (hβ1η₀.trans (min_le_right _ _))
    ((le_max_right _ _).trans hLcL) hσs0 hσsS hvsS hζ0 hζθS hζΔS hεrS hεr0 hΔ0 hΔΛ hV hβ1 hb he
    hθ (hR 2) hsep
  exact ⟨{ separated := hsep, circle := R₀, edge := R₁, slim := R₂,
           circle_spec := hR₀, edge_spec := hR₁, slim_spec := hR₂ }⟩

end DifferentialGeometry.Geometry.Collapse

end
end

section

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

theorem exists_boundaryAugmentedDataP
    {ν : ℝ} {Γ Sg eg : Fin 3 → ℝ} (hΓ : ∀ j, 0 < Γ j) (hΓ1 : ∀ j, Γ j < 1)
    (hsg : ∀ j, 0 < Sg j) (hsgΓ : ∀ j, Sg j < Γ j / 250)
    (hsgC0 : Sg 0 < Γ 0 ^ 3 / (125 * (tcpGraphConst + 2 * bmConst)))
    (hsgC1 : Sg 1 < Γ 1 ^ 3 / (125 * (egpGraphConst + 2 * bmConst)))
    (hsgC2 : Sg 2 < Γ 2 ^ 3 / (125 * (sgpGraphBound + 2 * bmConst)))
    (heg : ∀ j, 0 < eg j) (heg1 : ∀ j, eg j < 1 / 100) (hegΓ : ∀ j, eg j < Γ j * Sg j / 100)
    (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ ηc θt : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧
    0 < ηc ∧ 0 < θt ∧ θt < 1 ∧
    ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 / 1000000 → ∀ Δ : ℝ, 1200 ≤ Δ →
    ∃ η₁ θs Lc η₀ : ℝ, 0 < η₁ ∧ 0 < θs ∧ θs < 1 ∧ 0 < Lc ∧ 0 < η₀ ∧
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
      1000 * tcpGraphConst * Δ * Λ < eg 0 / 2 →
      0 < Δ → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 → 0 < b → e ≤ 1 / 10 →
      b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax →
      σc ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
      μ * Δ < eg 1 / 2 / (20 * egpGraphConst) / 100 →
      0 < σs → σs ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
      vs < eg 1 / 2 / (20 * egpGraphConst) / 100 → 0 < ζ →
      ζ ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
      εr < eg 1 / 2 / (20 * egpGraphConst) / (100 * (1000000 * Δ)) → β 2 = β₂ →
      σs < θs ^ 2 / 10 ^ 6 → vs < θs / 100 →
      ζ < θs ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
      εr < θs / (100 * (1000000 * Δ)) → 0 ≤ εr →
      0 ≤ θ → (∀ j, 16 * bmConst * θ ≤ eg j) →
      S.SeparatedCollarZero →
      Nonempty (BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg) :=
  @exists_boundaryAugmentedDataP_of_circlePort
    (fun {ν' Γ' sg' eg'} hΓ' _ hsg' hsgΓ' _ heg' heg1' _ hν' hν1' =>
      @port_circle_interior_table ν' Γ' sg' eg' hΓ' hsg' hsgΓ' heg' heg1' hν' hν1')
    ν Γ Sg eg hΓ hΓ1 hsg
    hsgΓ hsgC0 hsgC1 hsgC2 heg heg1 hegΓ hν hν1

end DifferentialGeometry.Geometry.Collapse

end
end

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

theorem exists_stageChain_of_boundarySupply (Kj : ℕ) {cadj ν : ℝ} (hcadj : 0 < cadj)
    (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ (Ξ Γ Sg eg c cw : Fin 3 → ℝ),
      BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj ∧
      ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ ηc θt : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧
      0 < ηc ∧ 0 < θt ∧ θt < 1 ∧
      ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 / 1000000 → ∀ Δ : ℝ, 1200 ≤ Δ →
      ∃ η₁ θs Lc η₀ : ℝ, 0 < η₁ ∧ 0 < θs ∧ θs < 1 ∧ 0 < Lc ∧ 0 < η₀ ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
        {B : NearlyCuspidalBoundary W g K δn}
        {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
        (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
          Λz θ W g δn n B oM),
        0 ≤ Λ → 0 < Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 →
        0 < b → e ≤ 1 / 10 → 1 ≤ Δ → 1000000 * Δ * Λ < 1 / 100000 →
        4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        σs ∈ Icc (0 : ℝ) 1 → σc ∈ Icc (0 : ℝ) 1 → γc ∈ Icc (0 : ℝ) 1 → εr ∈ Icc (0 : ℝ) 1 →
        0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 10 ^ 6 * Δ * Λ < 1 / 10 ^ 5 →
        4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θt ^ 2 / 1000 → μ * Δ ≤ θt / 100 →
        3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ → βc ≤ ηc →
        b ≤ η₁ → β 1 ≤ η₁ → 0 < σs → σs ≤ θt ^ 2 / 1000 → vs ≤ θt / 100 → 0 < ζ →
        ζ ≤ θt ^ 2 / 1000 → εr ≤ θt / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
        1000 * tcpGraphConst * Δ * Λ < eg 0 / 2 →
        0 < Δ → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 → 0 < b → e ≤ 1 / 10 →
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax →
        σc ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg 1 / 2 / (20 * egpGraphConst) / 100 →
        0 < σs → σs ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        vs < eg 1 / 2 / (20 * egpGraphConst) / 100 → 0 < ζ →
        ζ ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg 1 / 2 / (20 * egpGraphConst) / (100 * (1000000 * Δ)) → β 2 = β₂ →
        σs < θs ^ 2 / 10 ^ 6 → vs < θs / 100 →
        ζ < θs ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θs / (100 * (1000000 * Δ)) → 0 ≤ εr →
        0 ≤ θ → (∀ j, 16 * bmConst * θ ≤ eg j) →
        S.SeparatedCollarZero →
        ∃ DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg,
          ∃ C : BoundaryStageChainWithBounds DP Kj Ξ c cw boundaryChainCutoffConst
              boundaryDerivBound cutoffKappa cadj,
            ∀ st, ∃ O, C.toChain.slot st = .active O := by
  exact exists_stageChain_of_augmentedPlaneModel Kj hcadj hν hν1
    (fun {Γ Sg eg} hΓ hΓ1 hsg hsgΓ hsgC0 hsgC1 hsgC2 heg heg1 hegΓ _ hν' hν1' =>
      exists_boundaryAugmentedDataP hΓ hΓ1 hsg hsgΓ hsgC0 hsgC1 hsgC2 heg heg1 hegΓ hν'
        hν1')

end DifferentialGeometry.Geometry.Collapse
