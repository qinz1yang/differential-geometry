module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeTable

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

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
      ∃ (Ψ : W.pieceInterior ⊤ → ℝ → BlockSpace (fun _ : S.IntTag => ℝ²))
        (Kint : W.pieceInterior ⊤ → BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ]
          BlockSpace (fun _ : S.IntTag => ℝ²))
        (Pc : W.pieceInterior ⊤ → BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ] ℝ)
        (rpre : (actualSlots S).stageCloudEnlarged 1 → W.pieceInterior ⊤)
        (pre : (actualSlots S).stageCloud 1 → W.pieceInterior ⊤)
        (ref : (actualSlots S).stageCloud 1 → W.pieceInterior ⊤),
      (∀ a ∈ S.stageCentres 1, ContDiff ℝ 2 (Kint a ∘ Ψ a) ∧ ∀ u,
        ‖fderiv ℝ (Kint a ∘ Ψ a) u‖ ≤ egpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ (Kint a ∘ Ψ a)) u‖ ≤
          egpGraphConst) ∧
      (∀ a ∈ S.stageCentres 1, (∀ z, ‖Pc a z‖ ≤ ‖z‖) ∧ (∀ u, Pc a ((Kint a ∘ Ψ a) u) = u) ∧
        ∀ x : W.pieceInterior ⊤, (dist x a < 100 * Δ * S.rho a ∧ |S.edgeEta a x| ≤ 8 * Δ ∧
          S.edgeHeightRaw x ≤ 8 * Δ) →
          Pc a ((S.rho a)⁻¹ • blockRestrict (S.stageTags 1) (S.interiorMapOn x)) =
            S.edgeEta a x) ∧
      (∀ a ∈ S.stageCentres 1, ∀ u,
        blockRestrict (S.stageTags 1) ((Kint a ∘ Ψ a) u) = (Kint a ∘ Ψ a) u) ∧
      (∀ a ∈ S.stageCentres 1, ∀ x : W.pieceInterior ⊤, (dist x a < 100 * Δ * S.rho a ∧
        |S.edgeEta a x| ≤ 8 * Δ ∧ S.edgeHeightRaw x ≤ 8 * Δ) →
        ‖(S.rho a)⁻¹ • blockRestrict (S.stageTags 1) (S.interiorMapOn x) -
            (Kint a ∘ Ψ a) (S.edgeEta a x)‖ < (eg / 2) ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x,
          ‖(S.rho a)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (fun y => blockRestrict (S.stageTags 1) (S.interiorMapOn y)) x w -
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

end DifferentialGeometry.Geometry.Collapse
