import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageSubmersion
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortCircleRow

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

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM)

def circleModelOf (a : S.CircleIdx) (Ac : S.IntTag → ℝ² →L[ℝ] ℝ²)
    (cc : S.IntTag → ℝ²) (A1 : S.IntTag → ℝ² →L[ℝ] ℝ) (c1 : S.IntTag → ℝ)
    (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) : ℝ² → BlockSpace (fun _ : S.IntTag => ℝ²) :=
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1 Bτ cτ

variable (a : S.CircleIdx) (Ac : S.IntTag → ℝ² →L[ℝ] ℝ²) (cc : S.IntTag → ℝ²)
  (A1 : S.IntTag → ℝ² →L[ℝ] ℝ) (c1 : S.IntTag → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ)

theorem circleModelOf_eq :
    S.circleModelOf a Ac cc A1 c1 Bτ cτ =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       letI := S.family.instMetricN
       letI := S.family.instChartedN
       letI := S.family.instMetricC
       tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1 Bτ cτ) :=
  rfl

theorem circleModelOf_marker (m : S.MarkerIdx)
    (hm : S.rho (S.markerCentre m) ≤ S.rho a.1 / 2) (u : ℝ²) :
    S.circleModelOf a Ac cc A1 c1 Bτ cτ u (S.markerTag m) = 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have h := tcpPrunedModel_marker S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1 Bτ
    cτ m (by rcases m with j | j | j <;> exact hm) u
  rcases m with j | j | j <;> exact h

theorem circleModel_props_of_cgp
    (h : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      ContDiff ℝ ∞ (tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1 Bτ
          cτ) ∧
        (∀ u, tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1 Bτ cτ u
          (.inl a) = WithLp.toLp 2 (u, 1)) ∧
        ∀ u, ‖fderiv ℝ (tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1
            Bτ cτ) u‖ ≤ tcpGraphConst ∧
          ‖fderiv ℝ (fderiv ℝ (tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac
            cc A1 c1 Bτ cτ)) u‖ ≤ tcpGraphConst) :
    ContDiff ℝ ∞ (S.circleModelOf a Ac cc A1 c1 Bτ cτ) ∧
      (∀ u, S.circleModelOf a Ac cc A1 c1 Bτ cτ u (.inl a) = WithLp.toLp 2 (u, 1)) ∧
      ∀ u, ‖fderiv ℝ (S.circleModelOf a Ac cc A1 c1 Bτ cτ) u‖ ≤ tcpGraphConst ∧
        ‖fderiv ℝ (fderiv ℝ (S.circleModelOf a Ac cc A1 c1 Bτ cτ)) u‖ ≤ tcpGraphConst := by
  rw [S.circleModelOf_eq]
  exact h

theorem circleValue_of_cgp {x : W.pieceInterior ⊤} {eg : ℝ}
    (h : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      ‖(S.rho a.1)⁻¹ • globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero x -
        tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1 Bτ cτ
          (circleCoord S.family.toLocalChartFamilyWithEdgeFamilyOn a.1 ((Set.Finite.mem_toFinset _).mp a.2)
            x)‖ < eg) :
    ‖(S.rho a.1)⁻¹ • S.interiorMapOn x -
      S.circleModelOf a Ac cc A1 c1 Bτ cτ (S.circleEta a.1 x)‖ < eg := by
  letI := inducedMetricSpace S.completion.metric
  letI := S.completion.complete
  letI := S.family.instMetricN
  letI := S.family.instChartedN
  letI := S.family.instMetricC
  have h : ‖(S.rho a.1)⁻¹ • S.interiorMapOn x -
      S.circleModelOf a Ac cc A1 c1 Bτ cτ (S.circleEta a.1 x)‖ < eg := by
    convert h using 1
    rw [S.interiorMapOn_eq_cgpGlobalMap, S.circleEta_eq_cgpCircleCoord a, S.circleModelOf_eq]
  exact h

theorem circleDeriv_of_cgp {x : W.pieceInterior ⊤} {eg : ℝ}
    (h : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(S.rho a.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero) x w -
          fderiv ℝ (tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1 Bτ
            cτ) (circleCoord S.family.toLocalChartFamilyWithEdgeFamilyOn a.1
              ((Set.Finite.mem_toFinset _).mp a.2) x)
            (mvfderiv 𝓘(ℝ, E3) (circleCoord S.family.toLocalChartFamilyWithEdgeFamilyOn a.1
              ((Set.Finite.mem_toFinset _).mp a.2)) x w)‖ ≤
          eg * Real.sqrt ((S.rho a.1)⁻¹ ^ 2 * S.completion.metric.inner x w w)) :
    ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      ‖(S.rho a.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) S.interiorMapOn x w -
          fderiv ℝ (S.circleModelOf a Ac cc A1 c1 Bτ cτ) (S.circleEta a.1 x)
            (mvfderiv 𝓘(ℝ, E3) (S.circleEta a.1) x w)‖ ≤
        eg * Real.sqrt ((S.rho a.1)⁻¹ ^ 2 * S.completion.metric.inner x w w) := by
  rw [S.circleEta_eq_cgpCircleCoord a, S.interiorMapOn_eq_cgpGlobalMap,
    S.circleModelOf_eq]
  exact h

theorem circle_value_and_derivative_of_stageGraphComparison {eg : ℝ}
    (h : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      stageGraphComparison S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn eg
        (tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1 Bτ cτ)
        (circleCoord S.family.toLocalChartFamilyWithEdgeFamilyOn a.1 ((Set.Finite.mem_toFinset _).mp a.2))
        a.1) :
    ∀ x : W.pieceInterior ⊤, (letI := inducedMetricSpace S.completion.metric
        dist x a.1 < 200 * S.rho a.1) → ‖S.circleEta a.1 x‖ ≤ 8 →
      ‖(S.rho a.1)⁻¹ • S.interiorMapOn x -
          S.circleModelOf a Ac cc A1 c1 Bτ cτ (S.circleEta a.1 x)‖ < eg ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(S.rho a.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) S.interiorMapOn x w -
            fderiv ℝ (S.circleModelOf a Ac cc A1 c1 Bτ cτ) (S.circleEta a.1 x)
              (mvfderiv 𝓘(ℝ, E3) (S.circleEta a.1) x w)‖ ≤
          eg * Real.sqrt ((S.rho a.1)⁻¹ ^ 2 * S.completion.metric.inner x w w) := by
  intro x hx h8
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have h8' : ‖circleCoord S.family.toLocalChartFamilyWithEdgeFamilyOn a.1
      ((Set.Finite.mem_toFinset _).mp a.2) x‖ ≤ 8 := by
    rw [← S.circleEta_eq_cgpCircleCoord a]
    exact h8
  have h' := h x hx h8'
  exact ⟨S.circleValue_of_cgp a Ac cc A1 c1 Bτ cτ h'.1,
    S.circleDeriv_of_cgp a Ac cc A1 c1 Bτ cτ h'.2⟩

theorem circleScale_of_cgp
    (h : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      ∀ u v, blockMarkerCLM (scaleBlockTag S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero)
        (fderiv ℝ (tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1 Bτ
          cτ) u v) = 0) :
    ∀ u v : ℝ², ((fderiv ℝ (S.circleModelOf a Ac cc A1 c1 Bτ cτ) u v) S.scaleTag).snd =
      0 := by
  intro u v
  rw [S.circleModelOf_eq]
  exact h u v

end BoundarySupply

theorem circle_row_cgp {eg ν : ℝ} (heg : 0 < eg) (heg1 : eg < 1 / 100) (hν : 0 < ν)
    (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ ηc θt : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧ 0 < ηc ∧ 0 < θt ∧
    θt < 1 ∧ ∀ Δ : ℝ, 1200 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
      {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
      {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
      {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
      {B : NearlyCuspidalBoundary W g K δn}
      {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
      (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
        θ W g δn n B oM),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θt ^ 2 / 1000 → μ * Δ ≤ θt / 100 →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ → βc ≤ ηc →
      b ≤ η₁ → β 1 ≤ η₁ → 0 < σs → σs ≤ θt ^ 2 / 1000 → vs ≤ θt / 100 → 0 < ζ →
      ζ ≤ θt ^ 2 / 1000 → εr ≤ θt / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
      1000 * tcpGraphConst * Δ * Λ < eg →
      letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      ∀ a : S.CircleIdx,
        ∃ (Ac : BlockTag S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero → ℝ² →L[ℝ] ℝ²)
          (cc : BlockTag S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero → ℝ²)
          (A1 : BlockTag S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero → ℝ² →L[ℝ] ℝ)
          (c1 : BlockTag S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero → ℝ) (Bτ : ℝ² →L[ℝ] ℝ)
          (cτ : ℝ),
          (ContDiff ℝ ∞ (tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1
              Bτ cτ) ∧
            (∀ u, tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1 Bτ cτ
              u (.inl a) = WithLp.toLp 2 (u, 1)) ∧
            ∀ u, ‖fderiv ℝ (tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc
                A1 c1 Bτ cτ) u‖ ≤ tcpGraphConst ∧
              ‖fderiv ℝ (fderiv ℝ (tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1
                Ac cc A1 c1 Bτ cτ)) u‖ ≤ tcpGraphConst) ∧
          stageGraphComparison S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn eg
            (tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1 Bτ cτ)
            (circleCoord S.family.toLocalChartFamilyWithEdgeFamilyOn a.1
              ((Set.Finite.mem_toFinset _).mp a.2)) a.1 ∧
          ∀ u v, blockMarkerCLM (scaleBlockTag S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero)
            (fderiv ℝ (tcpPrunedModel S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero a.1 Ac cc A1 c1
              Bτ cτ) u v) = 0 := by
  refine (exists_blockModelGraph_approximation_parameters heg heg1 hν hν1).elim fun σ hσ => ?_
  refine ⟨σ, hσ.1, hσ.2.1, ?_⟩
  refine hσ.2.2.elim fun η₂ hη₂ => ?_
  refine hη₂.elim fun γ₀ hγ₀ => ?_
  refine hγ₀.elim fun ηc hηc => ?_
  refine hηc.elim fun θt hθt => ?_
  refine ⟨η₂, γ₀, ηc, θt, hθt.1, hθt.2.1, hθt.2.2.1,
    hθt.2.2.2.1, hθt.2.2.2.2.1, fun Δ hΔ => ?_⟩
  refine (hθt.2.2.2.2.2 Δ hΔ).elim fun η₁ hη₁ => ?_
  refine ⟨η₁, hη₁.1, ?_⟩
  have hrowΔ := @hη₁.2
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM S
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
    h26 h27 h28 h29 h30 h31 a
  have hΔ1 : 1 ≤ Δ := by linarith only [hΔ]
  have h := @hrowΔ (W.pieceInterior ⊤) (inducedMetricSpace S.completion.metric) _ _
    S.completion.complete _ S.completion.metric (inducedMetricSpace_hmetric S.completion.metric)
    (fun x => S.rho x) (fun x => S.rho_pos x) Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    vs ζ Λz _ _ _ _ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 a.1
    ((Set.Finite.mem_toFinset _).mp a.2)
  refine h.elim fun Ac h2' => h2'.elim fun cc h3' => h3'.elim fun A1 h4' => h4'.elim fun c1 h5' =>
    h5'.elim fun Bτ h6' => h6'.elim fun cτ h7' => ?_
  have hp := @pruned_point (W.pieceInterior ⊤) (inducedMetricSpace S.completion.metric)
    _ _ S.completion.complete _ S.completion.metric (inducedMetricSpace_hmetric S.completion.metric)
    (fun x => S.rho x) (fun x => S.rho_pos x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    vs ζ Λz _ _ _ _ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn) hΔ1 h1 h4 _ a Ac cc A1 c1 Bτ cτ h7'.1 h7'.2
  exact ⟨Ac, cc, A1, c1, Bτ, cτ, ⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2.1, hp.2.2.2.2.2⟩

theorem circle_row_supply {eg ν : ℝ} (heg : 0 < eg) (heg1 : eg < 1 / 100) (hν : 0 < ν)
    (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ ηc θt : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧ 0 < ηc ∧ 0 < θt ∧
    θt < 1 ∧ ∀ Δ : ℝ, 1200 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
      {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
      {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
      {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
      {B : NearlyCuspidalBoundary W g K δn}
      {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
      (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
        θ W g δn n B oM),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θt ^ 2 / 1000 → μ * Δ ≤ θt / 100 →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ → βc ≤ ηc →
      b ≤ η₁ → β 1 ≤ η₁ → 0 < σs → σs ≤ θt ^ 2 / 1000 → vs ≤ θt / 100 → 0 < ζ →
      ζ ≤ θt ^ 2 / 1000 → εr ≤ θt / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
      1000 * tcpGraphConst * Δ * Λ < eg →
      ∀ a : S.CircleIdx, ∃ (Ac : S.IntTag → ℝ² →L[ℝ] ℝ²) (cc : S.IntTag → ℝ²)
        (A1 : S.IntTag → ℝ² →L[ℝ] ℝ) (c1 : S.IntTag → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ),
        (ContDiff ℝ ∞ (S.circleModelOf a Ac cc A1 c1 Bτ cτ) ∧
          (∀ u, S.circleModelOf a Ac cc A1 c1 Bτ cτ u (.inl a) = WithLp.toLp 2 (u, 1)) ∧
          ∀ u, ‖fderiv ℝ (S.circleModelOf a Ac cc A1 c1 Bτ cτ) u‖ ≤ tcpGraphConst ∧
            ‖fderiv ℝ (fderiv ℝ (S.circleModelOf a Ac cc A1 c1 Bτ cτ)) u‖ ≤ tcpGraphConst) ∧
        (∀ x : W.pieceInterior ⊤, (letI := inducedMetricSpace S.completion.metric
            dist x a.1 < 200 * S.rho a.1) → ‖S.circleEta a.1 x‖ ≤ 8 →
          ‖(S.rho a.1)⁻¹ • S.interiorMapOn x -
              S.circleModelOf a Ac cc A1 c1 Bτ cτ (S.circleEta a.1 x)‖ < eg ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) x,
            ‖(S.rho a.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) S.interiorMapOn x w -
                fderiv ℝ (S.circleModelOf a Ac cc A1 c1 Bτ cτ) (S.circleEta a.1 x)
                  (mvfderiv 𝓘(ℝ, E3) (S.circleEta a.1) x w)‖ ≤
              eg * Real.sqrt ((S.rho a.1)⁻¹ ^ 2 * S.completion.metric.inner x w w)) ∧
        ∀ u v : ℝ², ((fderiv ℝ (S.circleModelOf a Ac cc A1 c1 Bτ cτ) u v)
          S.scaleTag).snd = 0 := by
  refine (circle_row_cgp heg heg1 hν hν1).elim fun σ hσ => ?_
  refine ⟨σ, hσ.1, hσ.2.1, ?_⟩
  refine hσ.2.2.elim fun η₂ hη₂ => ?_
  refine hη₂.elim fun γ₀ hγ₀ => ?_
  refine hγ₀.elim fun ηc hηc => ?_
  refine hηc.elim fun θt hθt => ?_
  refine ⟨η₂, γ₀, ηc, θt, hθt.1, hθt.2.1, hθt.2.2.1,
    hθt.2.2.2.1, hθt.2.2.2.2.1, fun Δ hΔ => ?_⟩
  refine (hθt.2.2.2.2.2 Δ hΔ).elim fun η₁ hη₁ => ?_
  refine ⟨η₁, hη₁.1, ?_⟩
  have hrowΔ := @hη₁.2
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM S
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
    h26 h27 h28 h29 h30 h31 a
  have h := hrowΔ S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
    h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 a
  exact h.elim fun Ac h7' => h7'.elim fun cc h8' => h8'.elim fun A1 h9' => h9'.elim fun c1 h10' =>
    h10'.elim fun Bτ h11' => h11'.elim fun cτ h12' =>
      ⟨Ac, cc, A1, c1, Bτ, cτ, S.circleModel_props_of_cgp a Ac cc A1 c1 Bτ cτ h12'.1,
        S.circle_value_and_derivative_of_stageGraphComparison a Ac cc A1 c1 Bτ cτ h12'.2.1,
        S.circleScale_of_cgp a Ac cc A1 c1 Bτ cτ h12'.2.2⟩

end DifferentialGeometry.Geometry.Collapse
