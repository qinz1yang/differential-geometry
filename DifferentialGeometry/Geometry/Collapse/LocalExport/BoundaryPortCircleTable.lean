module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortCircleTableA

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
  θ W g δn n B oM) (Acf : S.CircleIdx → S.IntTag → ℝ² →L[ℝ] ℝ²)
  (ccf : S.CircleIdx → S.IntTag → ℝ²)
  (A1f : S.CircleIdx → S.IntTag → ℝ² →L[ℝ] ℝ)
  (c1f : S.CircleIdx → S.IntTag → ℝ) (Bτf : S.CircleIdx → ℝ² →L[ℝ] ℝ)
  (cτf : S.CircleIdx → ℝ)
  (jref : (actualSlots S).stageCloud 0 → S.CircleIdx)
  (pre : (actualSlots S).stageCloud 0 → W.pieceInterior ⊤)
  (rpre : (actualSlots S).stageCloudEnlarged 0 → W.pieceInterior ⊤)

open Classical in
theorem circleStage_full_marker (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) {eg : ℝ} (heg0 : 0 ≤ eg) (heg : eg < 1 / 100)
    (hTG : ∀ i : S.CircleIdx, ∀ x : W.pieceInterior ⊤,
      (letI := inducedMetricSpace S.completion.metric
       dist x i.1 < 200 * S.rho i.1) → ‖S.circleEta i.1 x‖ ≤ 8 →
      ‖(S.rho i.1)⁻¹ • S.interiorMapOn x -
          S.circleModelOf i (Acf i) (ccf i) (A1f i) (c1f i) (Bτf i) (cτf i)
            (S.circleEta i.1 x)‖ < eg)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 200 * S.rho (jref x).1) ∧
      ‖S.circleEta (jref x).1 (pre x)‖ ≤ 7 ∧
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap (pre x).val) = x.1)
    (hrpre : ∀ x, (actualSlots S).stageProj 0 (S.boundaryOriginalMap (rpre x).val) = x.1) :
    ∀ εc σ' : ℝ, 0 < εc → 0 ≤ σ' → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
      (m : S.MarkerIdx), S.markerStage m = 0 → ∀ p ∈ S.markerCore7 m,
      ∀ y (hy : y ∈ (actualSlots S).stageCloud 0),
        (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈
            (actualSlots S).stageCloudEnlarged 0
            then rpre ⟨y, hyT⟩ else x₀))) ∩
          ball ((actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val))
            (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 0
                (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 0
              then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
        S.markerCLM m y = S.rho (S.markerCentre m) ∧
        ∀ v : ℝ², ((fderiv ℝ
            (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.circleStageModel Acf ccf A1f c1f Bτf cτf (jref ⟨y, hy⟩).1)
          (S.circleEta (jref ⟨y, hy⟩).1 (pre ⟨y, hy⟩)) v) (S.markerTag m)).snd = 0 := by
  intro εc σ' hε hσ hσε x₀ m hm p hp y hy hwin
  have hmc : ∃ i : S.CircleIdx, m = .inl i := by
    rcases m with i | i | i
    · exact ⟨i, rfl⟩
    · exact absurd hm (by simp [BoundarySupplyCore.markerStage])
    · exact absurd hm (by simp [BoundarySupplyCore.markerStage])
  obtain ⟨i, hm_eq⟩ := hmc
  rw [hm_eq] at hp ⊢
  obtain ⟨hpd, hpη⟩ := hp
  have h := hpre ⟨y, hy⟩
  have hΔ0 : 0 < Δ := by linarith only [hΔ1]
  have hyT : y ∈ (actualSlots S).stageCloudEnlarged 0 :=
    actualSlots_stageCloud_subset S hΔ0.le 0 hy
  have hpT := S.stageProj_mem_stageCloudEnlarged_zero i hpd
    (by linarith only [hpη])
  rw [dite_eq_left hyT, dite_eq_left hpT] at hwin
  have hj := (Set.Finite.mem_toFinset _).mp (jref ⟨y, hy⟩).2
  rw [S.circleStageModel_comp Acf ccf A1f c1f Bτf cτf hj]
  rw [show (⟨(jref ⟨y, hy⟩).1,
      (Set.Finite.mem_toFinset _).mpr hj⟩ : S.CircleIdx) = jref ⟨y, hy⟩ from Subtype.ext rfl]
  exact S.circle_full_marker_point (jref ⟨y, hy⟩) (Acf (jref ⟨y, hy⟩))
    (ccf (jref ⟨y, hy⟩)) (A1f (jref ⟨y, hy⟩)) (c1f (jref ⟨y, hy⟩))
    (Bτf (jref ⟨y, hy⟩)) (cτf (jref ⟨y, hy⟩)) hΔ1 hΛ hΛΔ hV hβ1 hb heg0 heg hε hσ hσε i
    hpd hpη h.1 h.2.1 h.2.2 (hrpre ⟨y, hyT⟩) (hrpre ⟨_, hpT⟩) hwin
    (hTG (jref ⟨y, hy⟩) (pre ⟨y, hy⟩) h.1 (by linarith only [h.2.1]))

open Classical in
theorem circleStage_zero_block (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (hT : 1600 * (1000000 * Δ) ≤ T) (he : e < 1 / 40)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 200 * S.rho (jref x).1) ∧
      ‖S.circleEta (jref x).1 (pre x)‖ ≤ 7 ∧
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap (pre x).val) = x.1)
    (hrpre : ∀ x, (actualSlots S).stageProj 0 (S.boundaryOriginalMap (rpre x).val) = x.1) :
    ∀ εc σ' : ℝ, 0 < εc → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
      (k : S.ZeroIdx) (p : W.pieceInterior ⊤),
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val) ∈
        (actualSlots S).stageCloud 0 →
      200 * S.zeroRadius k / T < S.rho p →
      ∀ y (hy : y ∈ (actualSlots S).stageCloud 0),
        (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈
            (actualSlots S).stageCloudEnlarged 0
            then rpre ⟨y, hyT⟩ else x₀))) ∩
          ball ((actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val))
            (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 0
                (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 0
              then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
        S.zeroBlockCLM k y = 0 ∧
        ∀ v : ℝ², (fderiv ℝ
            (⇑(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
            S.circleStageModel Acf ccf A1f c1f Bτf cτf (jref ⟨y, hy⟩).1)
          (S.circleEta (jref ⟨y, hy⟩).1 (pre ⟨y, hy⟩)) v) (S.zeroTag k) = 0 := by
  intro εc σ' hε hσε x₀ k p hp hρp y hy hwin
  have h := hpre ⟨y, hy⟩
  have hΔ0 : 0 < Δ := by linarith only [hΔ1]
  have hyT : y ∈ (actualSlots S).stageCloudEnlarged 0 :=
    actualSlots_stageCloud_subset S hΔ0.le 0 hy
  have hpT : (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val) ∈
      (actualSlots S).stageCloudEnlarged 0 :=
    actualSlots_stageCloud_subset S hΔ0.le 0 hp
  rw [dite_eq_left hyT, dite_eq_left hpT] at hwin
  have hj := (Set.Finite.mem_toFinset _).mp (jref ⟨y, hy⟩).2
  rw [S.circleStageModel_comp Acf ccf A1f c1f Bτf cτf hj]
  exact S.circle_zero_block_point (jref ⟨y, hy⟩) (Acf _) (ccf _) (A1f _) (c1f _) (Bτf _)
    (cτf _) hΔ1 hΛ hΛΔ hV hβ1 hb hT he hε hσε k hp hρp h.1 h.2.1 h.2.2 (hrpre ⟨y, hyT⟩)
    (hrpre ⟨_, hpT⟩) hwin

end BoundarySupply

private theorem circleTable_choose_six_BPC
    {ι α₁ α₂ α₃ α₄ α₅ α₆ : Type*}
    {P : ι → α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → Prop}
    (h : ∀ i, ∃ a₁ a₂ a₃ a₄ a₅ a₆, P i a₁ a₂ a₃ a₄ a₅ a₆) :
    ∃ (f₁ : ι → α₁) (f₂ : ι → α₂) (f₃ : ι → α₃)
      (f₄ : ι → α₄) (f₅ : ι → α₅) (f₆ : ι → α₆),
      ∀ i, P i (f₁ i) (f₂ i) (f₃ i) (f₄ i) (f₅ i) (f₆ i) := by
  classical
  choose f₁ f₂ f₃ f₄ f₅ f₆ hf using h
  exact ⟨f₁, f₂, f₃, f₄, f₅, f₆, hf⟩

open Classical in
theorem port_circle_interior_table {ν Γ sg eg : ℝ} (hΓ : 0 < Γ)
    (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (heg : 0 < eg) (heg1 : eg < 1 / 100) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ ηc θt : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧
    0 < ηc ∧ 0 < θt ∧ θt < 1 ∧ ∀ Δ : ℝ, 1200 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
      {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
      {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
      {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
      {B : NearlyCuspidalBoundary W g K δn} {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤)
          3}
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
              fderiv ℝ (Kint a ∘ Ψ a) (S.circleEta a x) (mvfderiv 𝓘(ℝ, E3) (S.circleEta a)
                  x w)‖ ≤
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
        (dist q (ref ⟨x, hx⟩) < 200 * S.rho (ref ⟨x, hx⟩) ∧ ‖S.circleEta (ref ⟨x, hx⟩) q‖ ≤ 8)
            ∧ dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 0 * S.rho (ref ⟨x, hx⟩) ∧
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
        ((fderiv ℝ (Kint a ∘ Ψ a) u v) S.scaleTag).snd = 0) := by
  have hR : sg / Γ < 1 / 100 := by
    rw [div_lt_iff₀ hΓ]
    linarith only [hsgΓ, hΓ]
  have hR0 : 0 ≤ sg / Γ := div_nonneg hsg.le hΓ.le
  have h2sg : 2 * sg / Γ ≤ 1 := by
    rw [div_le_iff₀ hΓ]
    linarith only [hsgΓ, hΓ]
  have hrs := circle_row_supply heg heg1 hν hν1
  obtain ⟨σ, hσ, hσ1, η₂, γ₀, ηc, θt, hη₂, hγ₀, hηc, hθt, hθt1, hrow⟩ := hrs
  refine ⟨σ, hσ, hσ1, η₂, γ₀, ηc, θt, hη₂, hγ₀, hηc, hθt, hθt1, fun Δ hΔ => ?_⟩
  have hrΔ := hrow Δ hΔ
  obtain ⟨η₁, hη₁, hrowΔ⟩ := hrΔ
  refine ⟨η₁, hη₁, ?_⟩
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM S
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
    h26 h27 h28 h29 h30 h31 _ _ hV hβ1 hb _ _
  have e6 : (10 : ℝ) ^ 6 = 1000000 := by norm_num
  have e5 : (10 : ℝ) ^ 5 = 100000 := by norm_num
  rw [e6, e5] at h4
  have hΔ1 : 1 ≤ Δ := by linarith only [hΔ]
  obtain ⟨Acf, ccf, A1f, c1f, Bτf, cτf, hdata⟩ :=
    circleTable_choose_six_BPC (fun a : S.CircleIdx =>
      hrowΔ S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
        h24 h25 h26 h27 h28 h29 h30 h31 a)
  have hprops := fun i => (hdata i).1
  have hTG := fun i => (hdata i).2.1
  have hscl := fun i => (hdata i).2.2
  choose jref pre hpre using fun x : (actualSlots S).stageCloud 0 =>
    S.exists_core_of_mem_stageCloud_zero x.2
  have hrp : ∀ x : (actualSlots S).stageCloudEnlarged 0, ∃ r : W.pieceInterior ⊤,
      (actualSlots S).stageProj 0 (S.boundaryOriginalMap r.val) = x.1 := by
    intro x
    obtain ⟨r, -, hr⟩ := x.2
    exact ⟨r, hr⟩
  choose rpre hrpre using hrp
  exact ⟨S.circleStageModel Acf ccf A1f c1f Bτf cτf, fun _ => ContinuousLinearMap.id ℝ _,
    S.circleStageOwn, rpre, pre, fun x => (jref x).1,
    S.circleTable_M Acf ccf A1f c1f Bτf cτf (fun i => ⟨(hprops i).1, (hprops i).2.2⟩),
    S.circleStageOwn_spec Acf ccf A1f c1f Bτf cτf (fun i => (hprops i).2.1),
    S.circleTable_Q Acf ccf A1f c1f Bτf cτf,
    S.circleStageModel_value_derivative_comparison Acf ccf A1f c1f Bτf cτf hTG, hrpre,
    S.circleStage_preimage_selection jref pre hpre,
    S.circleStage_localization jref pre hR0 hR hpre,
    S.circleTable jref pre h2sg hpre,
    S.circleStage_preimage_core jref pre hpre,
    S.circleStage_small_marker_derivative_eq_zero Acf ccf A1f c1f Bτf cτf jref pre h1 h4 hΔ1 hpre,
    S.circleStageModel_marker_eq_zero_of_small_radius Acf ccf A1f c1f Bτf cτf,
    S.circleStage_full_marker Acf ccf A1f c1f Bτf cτf jref pre rpre hΔ1 h1 h4 hV hβ1 hb heg.le heg1
      (fun i x h1 h2 => (hTG i x h1 h2).1) hpre hrpre,
    S.circleStage_zero_block Acf ccf A1f c1f Bτf cτf jref pre rpre hΔ1 h1 h4 hV hβ1 hb h7 h6 hpre hrpre,
    S.circleStageModel_scale_derivative_eq_zero Acf ccf A1f c1f Bτf cτf hscl⟩

end DifferentialGeometry.Geometry.Collapse
