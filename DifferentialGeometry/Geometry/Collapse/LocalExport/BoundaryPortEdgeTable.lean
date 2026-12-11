module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeTableB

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

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM) (sgnf cf : S.EdgeIdx → S.IntTag → ℝ)
  (jref : (actualSlots S).stageCloud 1 → S.EdgeIdx)
  (pre : (actualSlots S).stageCloud 1 → W.pieceInterior ⊤)
  (rpre : (actualSlots S).stageCloudEnlarged 1 → W.pieceInterior ⊤)

open Classical in
theorem stage_table_full_marker (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) {eg : ℝ} (heg0 : 0 ≤ eg) (heg : eg < 1 / 100)
    (hTG : ∀ i : S.EdgeIdx, ∀ x : W.pieceInterior ⊤,
      (letI := inducedMetricSpace S.completion.metric
       dist x i.1 < 100 * Δ * S.rho i.1) →
      |S.edgeEta i.1 x| ≤ 8 * Δ → S.edgeHeightRaw x ≤ 8 * Δ →
      ‖(S.rho i.1)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 1) (S.interiorMapOn x) -
        S.edgeModelOf i (sgnf i) (cf i) (S.edgeEta i.1 x)‖ < eg)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 100 * Δ * S.rho (jref x).1) ∧
      |S.edgeEta (jref x).1 (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1)
    (hrpre : ∀ x, (actualSlots S).stageProj 1 (S.boundaryOriginalMap (rpre x).val) = x.1) :
    ∀ εc σ' : ℝ, 0 < εc → 0 ≤ σ' → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
      (m : S.MarkerIdx), S.markerStage m = 1 → ∀ p ∈ S.markerCore7 m,
      ∀ y (hy : y ∈ (actualSlots S).stageCloud 1),
        (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈
            (actualSlots S).stageCloudEnlarged 1
            then rpre ⟨y, hyT⟩ else x₀))) ∩
          ball ((actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val))
            (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 1
                (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 1
              then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
        S.markerCLM m y = S.rho (S.markerCentre m) ∧
        ∀ v : ℝ, ((fderiv ℝ
            (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.edgeStageModel sgnf cf (jref ⟨y, hy⟩).1)
          (S.edgeEta (jref ⟨y, hy⟩).1 (pre ⟨y, hy⟩)) v) (S.markerTag m)).snd = 0 := by
  intro εc σ' hε hσ hσε x₀ m hm p hp y hy hwin
  rcases m with i | i | i
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])
  · exact absurd hm (by simp [BoundarySupplyCore.markerStage])
  · have hp' : (letI := inducedMetricSpace S.completion.metric
        dist p i.1 < 100 * Δ * S.rho i.1) ∧ |S.edgeEta i.1 p| ≤ 7 * Δ ∧
        S.edgeHeightRaw p ≤ 7 * Δ := hp
    have h := hpre ⟨y, hy⟩
    have hΔ0 : 0 < Δ := by linarith only [hΔ1]
    have hyT : y ∈ (actualSlots S).stageCloudEnlarged 1 :=
      actualSlots_stageCloud_subset S hΔ0.le 1 hy
    have hpT := S.stageProj_mem_stageCloudEnlarged_one i hp'.1
      (by linarith only [hp'.2.1, hΔ0]) (by linarith only [hp'.2.2, hΔ0])
    rw [dite_eq_left hyT, dite_eq_left hpT] at hwin
    have hj := (Set.Finite.mem_toFinset _).mp (jref ⟨y, hy⟩).2
    rw [S.edgeStageModel_comp sgnf cf hj]
    exact S.edge_full_marker_point hΔ1 hΛ hΛΔ hV hβ1 hb heg0 heg hε hσ hσε i hp'.1 hp'.2.1
      hp'.2.2 (jref ⟨y, hy⟩) (sgnf _) (cf _) h.1 h.2.1 h.2.2.1 h.2.2.2 (hrpre ⟨y, hyT⟩)
      (hrpre ⟨_, hpT⟩) hwin
      (hTG _ (pre ⟨y, hy⟩) h.1 (by linarith only [h.2.1, hΔ0]) (by linarith only [h.2.2.1, hΔ0]))

open Classical in
theorem stage_table_zero_block (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (hT : 1600 * (1000000 * Δ) ≤ T) (he : e < 1 / 40)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 100 * Δ * S.rho (jref x).1) ∧
      |S.edgeEta (jref x).1 (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1)
    (hrpre : ∀ x, (actualSlots S).stageProj 1 (S.boundaryOriginalMap (rpre x).val) = x.1) :
    ∀ εc σ' : ℝ, 0 < εc → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
      (k : S.ZeroIdx) (p : W.pieceInterior ⊤),
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val) ∈
        (actualSlots S).stageCloud 1 →
      200 * S.zeroRadius k / T < S.rho p →
      ∀ y (hy : y ∈ (actualSlots S).stageCloud 1),
        (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈
            (actualSlots S).stageCloudEnlarged 1
            then rpre ⟨y, hyT⟩ else x₀))) ∩
          ball ((actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val))
            (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 1
                (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 1
              then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
        S.zeroBlockCLM k y = 0 ∧
        ∀ v : ℝ, (fderiv ℝ
            (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.edgeStageModel sgnf cf (jref ⟨y, hy⟩).1)
          (S.edgeEta (jref ⟨y, hy⟩).1 (pre ⟨y, hy⟩)) v) (S.zeroTag k) = 0 := by
  intro εc σ' hε hσε x₀ k p hp hρp y hy hwin
  have h := hpre ⟨y, hy⟩
  have hΔ0 : 0 < Δ := by linarith only [hΔ1]
  have hyT : y ∈ (actualSlots S).stageCloudEnlarged 1 :=
    actualSlots_stageCloud_subset S hΔ0.le 1 hy
  have hpT : (actualSlots S).stageProj 1 (S.boundaryOriginalMap p.val) ∈
      (actualSlots S).stageCloudEnlarged 1 :=
    actualSlots_stageCloud_subset S hΔ0.le 1 hp
  rw [dite_eq_left hyT, dite_eq_left hpT] at hwin
  have hj := (Set.Finite.mem_toFinset _).mp (jref ⟨y, hy⟩).2
  rw [S.edgeStageModel_comp sgnf cf hj]
  exact S.edge_zero_block_point hΔ1 hΛ hΛΔ hV hβ1 hb hT he hε hσε k hp hρp
    (jref ⟨y, hy⟩) (sgnf _) (cf _) h.1 h.2.1 h.2.2.1 h.2.2.2 (hrpre ⟨y, hyT⟩)
    (hrpre ⟨_, hpT⟩) hwin

end BoundarySupply

open Classical in
theorem port_edge_interior_table {Γ sg eg : ℝ} (hΓ : 0 < Γ)
    (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (heg : 0 < eg) (heg1 : eg < 1 / 100) :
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
      σc ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → μ * Δ < eg / (20 * egpGraphConst) / 100 →
      0 < σs → σs ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
      vs < eg / (20 * egpGraphConst) / 100 → 0 < ζ →
      ζ ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
      εr < eg / (20 * egpGraphConst) / (100 * (1000000 * Δ)) → β 2 = β₂ →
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
            (Kint a ∘ Ψ a) (S.edgeEta a x)‖ < eg ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x,
          ‖(S.rho a)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (fun y => DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 1) (S.interiorMapOn y)) x w -
              fderiv ℝ (Kint a ∘ Ψ a) (S.edgeEta a x) (mvfderiv 𝓘(ℝ, E3) (S.edgeEta a) x
                w)‖ ≤
            eg * Real.sqrt ((S.rho a)⁻¹ ^ 2 * S.completion.metric.inner x w w)) ∧
      (∀ x, (actualSlots S).stageProj 1 (S.boundaryOriginalMap (rpre x).val) = x.1) ∧
      (∀ x, ref x ∈ S.stageCentres 1 ∧ (dist (pre x) (ref x) < 100 * Δ * S.rho (ref x) ∧
        |S.edgeEta (ref x) (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ) ∧
        dist (pre x) (ref x) < boundaryStageDomain Δ 1 * S.rho (ref x) ∧
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 1),
        ∀ y ∈ (actualSlots S).stageCloudEnlarged 1,
          ‖augIntProjCLM (y - x)‖ ≤ sg * S.rho (ref ⟨x, hx⟩) / Γ →
          ∃ q : W.pieceInterior ⊤, (dist q (ref ⟨x, hx⟩) < 100 * Δ * S.rho (ref ⟨x, hx⟩) ∧
            |S.edgeEta (ref ⟨x, hx⟩) q| ≤ 8 * Δ ∧ S.edgeHeightRaw q ≤ 8 * Δ) ∧
            dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 1 * S.rho (ref ⟨x, hx⟩) ∧
            (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) = y) ∧
      (∀ x (hx : x ∈ (actualSlots S).stageCloud 1), ∀ u : ℝ,
        ‖u - S.edgeEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)‖ ≤ 2 * sg / Γ →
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
        ∀ L' : ℝ, 0 ≤ L' → L' * sg ≤ 1 / 5 →
        ∀ x ∈ (actualSlots S).stageCloudEnlarged 1,
        ∀ y ∈ (actualSlots S).stageCloudEnlarged 1,
          dist y x ≤ L' * max (sg * S.rho (sel y)) (sg * S.rho (sel x)) →
          sg * S.rho (sel x) / (5 / 3) ≤ sg * S.rho (sel y) ∧
            sg * S.rho (sel y) ≤ 5 / 3 * (sg * S.rho (sel x))) ∧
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
            (S.edgeEta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.zeroTag k) = 0) := by
  have hR : sg / Γ < 1 / 100 := by
    rw [div_lt_iff₀ hΓ]
    linarith only [hsgΓ, hΓ]
  have h2sg : 2 * sg / Γ ≤ 1 / 100 := by
    rw [div_le_iff₀ hΓ]
    linarith only [hsgΓ, hΓ]
  intro β₂ hβ₂ hβ₂1 Δ hΔ
  have hΔ1 : 1 ≤ Δ := by linarith only [hΔ]
  refine (edge_row_supply hΔ1 hβ₂ hβ₂1 heg heg1).elim fun Lc h1 => h1.elim fun η₀ h2 =>
    ⟨Lc, η₀, h2.1, h2.2.1, ?_⟩
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM S
    hΛ hμ hτ hΛΔ' he hT hTz hb hs hβ1η hLmax hσc hμΔ hσs0 hσs hvs hζ0 hζθ hζL hεr _ hΔ0 hΔΛ hV hβ1
    hb0 _ _
  have h6 : (10 : ℝ) ^ 6 = 1000000 := by norm_num
  have h5 : (10 : ℝ) ^ 5 = 100000 := by norm_num
  rw [h6, h5] at hΛΔ'
  choose sgnf cf hsgn hsm hbd hTG using fun i : S.EdgeIdx =>
    h2.2.2 S hb hs hβ1η hLmax hΛ hΛΔ' hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr i
  choose jref pre hpre using fun x : (actualSlots S).stageCloud 1 =>
    S.exists_core_of_mem_stageCloud_one x.2
  have hrp : ∀ x : (actualSlots S).stageCloudEnlarged 1, ∃ r : W.pieceInterior ⊤,
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap r.val) = x.1 := by
    intro x
    obtain ⟨r, -, hr⟩ := x.2
    exact ⟨r, hr⟩
  choose rpre hrpre using hrp
  exact ⟨S.edgeStageModel sgnf cf, fun _ => ContinuousLinearMap.id ℝ _,
    S.edgeStageOwn, rpre, pre, fun x => (jref x).1,
    S.edgeTable_M sgnf cf (fun i => ⟨hsm i, hbd i⟩),
    S.edgeStageOwn_norm_le_one_and_left_inverse sgnf cf hΔ0, S.edgeTable_Q sgnf cf,
    S.edgeStageModel_value_derivative_close sgnf cf hTG, hrpre, S.edgeStage_selection_mem_and_bounds jref pre hΛ hΔ0 hμ hτ hΔΛ hpre,
    S.exists_edgeStage_preimage_of_close jref pre hΛ hΔ1 hμ hτ hΔΛ hR hpre,
    S.edgeTable jref pre hΔ1 h2sg hpre,
    S.edgeStage_preimage_bounds_and_eta_eq jref pre hΛ hΔ0 hμ hτ hΔΛ hpre,
    S.edgeStage_scale_ratio_bounds hsg.le hΔ1 hΛ hΛΔ' hV hβ1 hb0,
    S.stage_table_small_marker_kernel sgnf cf jref pre hΔ1 hΛ hΛΔ' hV hβ1 hb0 hpre,
    S.stage_table_small_block sgnf cf hΔ0 hΛ hΛΔ',
    S.stage_table_full_marker sgnf cf jref pre rpre hΔ1 hΛ hΛΔ' hV hβ1 hb0 heg.le heg1
      (fun i x h1 h2 h3 => (hTG i x h1 h2 h3).1) hpre hrpre,
    S.stage_table_zero_block sgnf cf jref pre rpre hΔ1 hΛ hΛΔ' hV hβ1 hb0 hT he hpre hrpre⟩

theorem port_edge_cloud_scale :
    ∀ Δ : ℝ, 1200 ≤ Δ →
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
      0 < Δ → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 → 0 < b → e ≤ 1 / 10 →
      S.SeparatedCollarZero →
      ∀ x ∈ (actualSlots S).stageCloudEnlarged 1, ∀ q₁ q₂ : W.pieceInterior ⊤,
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap q₁.val) = x →
        (actualSlots S).stageProj 1 (S.boundaryOriginalMap q₂.val) = x →
        S.rho q₁ ≤ 5 / 3 * S.rho q₂ := by
  intro Δ hΔ K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM
    S hΛ _ _ hΛΔ' _ _ _ _ _ hV hβ1 hb _ _ x hx q₁ q₂ h1 h2
  have h6 : (10 : ℝ) ^ 6 = 1000000 := by norm_num
  have h5 : (10 : ℝ) ^ 5 = 100000 := by norm_num
  rw [h6, h5] at hΛΔ'
  have hp : (actualSlots S).stageProj 1 (S.boundaryOriginalMap q₂.val) ∈
      (actualSlots S).stageCloudEnlarged 1 := by
    rw [h2]
    exact hx
  have hq : (actualSlots S).stageProj 1 (S.boundaryOriginalMap q₁.val) ∈
      (actualSlots S).stageCloudEnlarged 1 := by
    rw [h1]
    exact hx
  have hd : dist ((actualSlots S).stageProj 1 (S.boundaryOriginalMap q₁.val))
      ((actualSlots S).stageProj 1 (S.boundaryOriginalMap q₂.val)) ≤
      0 * max (0 * S.rho q₁.val) (0 * S.rho q₂.val) := by
    rw [h1, h2, dist_self, zero_mul]
  exact (S.edge_scale_ratio hΛ (by linarith only [hΔ]) hΛΔ' hV hβ1 hb le_rfl le_rfl
    (by norm_num) hp hq hd).2

end DifferentialGeometry.Geometry.Collapse
