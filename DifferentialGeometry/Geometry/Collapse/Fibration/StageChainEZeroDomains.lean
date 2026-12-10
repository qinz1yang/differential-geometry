module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyZeroSublevelFace
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainE
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainZeroBlock
public import DifferentialGeometry.Geometry.Collapse.Fibration.StagePlaneZeroBlock
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroDomainIsotopy

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem StageChain.slot_zero_hx {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (st : Fin 3)
    (i : P.zero.finite_centres.toFinset)
    (hZB : ∀ st : Fin 3, ∀ p : X, 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp
        i.2)).radius / T < ρ p →
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st → ∀ y ∈ gafCloud P.toLocalChartFamily
              P.zero st,
      (closedBall y (80 * (Ξ st)⁻¹ * (S st * ρ (C.sel st y))) ∩
        ball ((gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p)) (8 * (Ξ st)⁻¹ * (S st * ρ (C.sel st ((gafStageQ
                P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap P.toLocalChartFamily
                    P.zero p)))))).Nonempty →
      C.plane st y ≤ LinearMap.ker ((blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
          P.zero => ℝ²) (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero)) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ))) {p
            : X} (hp : 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ
                p)
    (hx : (gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap
        P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st) {z : DifferentialGeometry.Geometry.Metric.BlockSpace
            (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hz : z ∈ ball ((gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap
        P.toLocalChartFamily P.zero p)) (S st * ρ (C.sel st ((gafStageQ P.toLocalChartFamily P.zero
            st).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero p))))) :
    (C.slot st).map z (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0 := by
  have hcontrib : ∀ y ∈ gafCloud P.toLocalChartFamily P.zero st,
      (closedBall y (80 * (Ξ st)⁻¹ * (S st * ρ (C.sel st y))) ∩
        ball ((gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p)) (8 * (Ξ st)⁻¹ * (S st * ρ (C.sel st ((gafStageQ
                P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap P.toLocalChartFamily
                    P.zero p)))))).Nonempty →
      (LinearMap.ker ((blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero)) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² ×
            ℝ)))ᗮ.starProjection y = 0 ∧
      C.plane st y ≤ (LinearMap.ker ((blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
          P.zero => ℝ²) (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero)) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)))ᗮᗮ
            := fun y hy hwy =>
    Submodule.starProjection_orthogonal_ker_eq_zero_and_le_of_le _ _ (C.contributor_zero st i hp rfl hx hy hwy) (hZB st p hp hx y
        hy hwy)
  have hloc' := ((C.slot st).bounds _ hx _ hz).2.2.2 _ 0 hcontrib
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, blockProjCLM_apply] at hloc'
  exact hloc'

theorem StageChain.stage_step_hx {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (st : Fin 3)
    (i : P.zero.finite_centres.toFinset)
    (hZB : ∀ st : Fin 3, ∀ p : X, 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp
        i.2)).radius / T < ρ p →
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st → ∀ y ∈ gafCloud P.toLocalChartFamily
              P.zero st,
      (closedBall y (80 * (Ξ st)⁻¹ * (S st * ρ (C.sel st y))) ∩
        ball ((gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p)) (8 * (Ξ st)⁻¹ * (S st * ρ (C.sel st ((gafStageQ
                P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap P.toLocalChartFamily
                    P.zero p)))))).Nonempty →
      C.plane st y ≤ LinearMap.ker ((blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
          P.zero => ℝ²) (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero)) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ))) {p
            : X} (hp : 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ
                p) (ψ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ) (w :
                    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hw : w (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0)
    (hloc : ψ w ≠ 0 → (gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap
        P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st ∧
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection w ∈ ball ((gafStageQ
          P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero
              p))
        (S st * ρ (C.sel st ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero p))))) :
    adjustmentMap (gafStageQ P.toLocalChartFamily P.zero st)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero st).starProjection ((C.slot st).map y)) ψ w
          (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0 := by
  rw [adjustmentMap_apply]
  by_cases hψ : ψ w = 0
  · rw [hψ, zero_smul, add_zero]
    exact hw
  obtain ⟨hx, hz⟩ := hloc hψ
  have ha := C.slot_zero_hx st i hZB hp hx hz
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, gafStageQ_starProjection_zeroTag P st i,
    gafStageQ_starProjection_zeroTag P st i, ha, hw, sub_zero, smul_zero, add_zero]

theorem StageChain.zeroBlock_eq_zero_of_large_scale {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (i : P.zero.finite_centres.toFinset)
    (hZB : ∀ st : Fin 3, ∀ p : X, 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp
        i.2)).radius / T < ρ p →
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st → ∀ y ∈ gafCloud P.toLocalChartFamily
              P.zero st,
      (closedBall y (80 * (Ξ st)⁻¹ * (S st * ρ (C.sel st y))) ∩
        ball ((gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p)) (8 * (Ξ st)⁻¹ * (S st * ρ (C.sel st ((gafStageQ
                P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap P.toLocalChartFamily
                    P.zero p)))))).Nonempty →
      C.plane st y ≤ LinearMap.ker ((blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
          P.zero => ℝ²) (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero)) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ))) {p
            : X} (hp : 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ
                p) :
    C.g₁ p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0 ∧ C.g₂ p (.inr
        (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0 ∧ C.E p (.inr (.inr (.inr
            (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0 := by
  obtain ⟨-, hΔ, -, -, -, -, he, hT, -, -, -, -, hεr⟩ := C.std
  have hT0 : 0 < T := by linarith only [hT, hΔ]
  have h0 : cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex
      P.toLocalChartFamily P.zero) = 0 :=
    original_zero_block_of_large_scale P.toLocalChartAtlasWithResidual hT0 (by linarith only [he])
      (by linarith only [hεr.1]) i hp
  have tube := C.stage_input_mem_tube p
  have h1 : C.g₁ p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0 := by
    rw [(C.stage_formula 0 p).2.2.2.1, C.Ψ_eq.1]
    exact C.stage_step_hx 0 i hZB hp _ _ h0 fun hψ => tube.1 (subset_tsupport _ hψ)
  have h2 : C.g₂ p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0 := by
    rw [(C.stage_formula 0 p).2.2.2.2.1, C.Ψ_eq.2.1]
    exact C.stage_step_hx 1 i hZB hp _ _ h1 fun hψ => tube.2.1 (subset_tsupport _ hψ)
  have h3 : C.E p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0 := by
    rw [(C.stage_formula 0 p).2.2.2.2.2, C.Ψ_eq.2.2]
    exact C.stage_step_hx 2 i hZB hp _ _ h2 fun hψ => tube.2.2 (subset_tsupport _ hψ)
  exact ⟨h1, h2, h3⟩

theorem StageChain.zeroBlock_close_to_global_of_large_scale {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (i : P.zero.finite_centres.toFinset)
    (hZB : ∀ st : Fin 3, ∀ p : X, 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp
        i.2)).radius / T < ρ p →
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st → ∀ y ∈ gafCloud P.toLocalChartFamily
              P.zero st,
      (closedBall y (80 * (Ξ st)⁻¹ * (S st * ρ (C.sel st y))) ∩
        ball ((gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p)) (8 * (Ξ st)⁻¹ * (S st * ρ (C.sel st ((gafStageQ
                P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap P.toLocalChartFamily
                    P.zero p)))))).Nonempty →
      C.plane st y ≤ LinearMap.ker ((blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
          P.zero => ℝ²) (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero)) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ))) (p
            : X) :
    ‖C.g₁ p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) - cgpGlobalMap
        P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily
            P.zero)‖ < 200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp
                i.2)).radius ∧
    ‖C.g₂ p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) - cgpGlobalMap
        P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily
            P.zero)‖ < 200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp
                i.2)).radius ∧
    ‖C.E p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) - cgpGlobalMap
        P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily
            P.zero)‖ < 200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp
                i.2)).radius ∧
    ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p) (C.E p),
      ‖z (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) - cgpGlobalMap
          P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily
              P.zero)‖ < 200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp
                  i.2)).radius := by
  obtain ⟨-, hΔ, -, -, -, -, he, hT, -, -, -, -, hεr⟩ := C.std
  obtain ⟨hnum, hv₁, -, -, -, -, hv₂, -, -, -, -, hv₃, -, -⟩ := C.numbers
  obtain ⟨hΞ₀, hS₀, -, -⟩ := hnum 0
  obtain ⟨hΞ₁, hS₁, -, -⟩ := hnum 1
  obtain ⟨hΞ₂, hS₂, -, -⟩ := hnum 2
  have hT0 : 0 < T := by linarith only [hT, hΔ]
  have hR := (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius_pos
  have hc0 : 0 < c 0 := lt_of_le_of_lt (by positivity) hv₁
  have hc1 : c 0 < c 1 := by
    have : 0 ≤ 5 / 3 * Ξ 1 * S 1 + (1 + Ξ 1) * c 0 := by positivity
    linarith only [this, hv₂]
  have hc2 : c 1 < c 2 := by
    have : 0 ≤ 5 / 3 * Ξ 2 * S 2 + (1 + Ξ 2) * c 1 := by
      have : 0 ≤ c 1 := by linarith only [hc0, hc1]
      positivity
    linarith only [this, hv₃]
  have hδ : 0 < 200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius := by
    have : 0 < c 2 := by linarith only [hc0, hc1, hc2]
    positivity
  obtain ⟨-, -, -, k4, k5, k6, -⟩ := C.core_analytic
  have hbound : ∀ (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (cf : ℝ),
      cf ≤ c 2 →
      (∀ q, ‖f q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ < cf * ρ q) →
      (200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ p → f p (.inr
          (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0) →
      ‖f p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) - cgpGlobalMap
          P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily
              P.zero)‖ < 200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp
                  i.2)).radius := by
    intro f cf hcf herr hZI
    by_cases hp : 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ p
    · have h0 : cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex
        P.toLocalChartFamily P.zero) = 0 :=
        original_zero_block_of_large_scale P.toLocalChartAtlasWithResidual hT0 (by linarith only [he])
          (by linarith only [hεr.1]) i hp
      rw [hZI hp, h0, sub_zero, norm_zero]
      exact hδ
    · replace hp := not_lt.mp hp
      have h1 : ‖f p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) -
          cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex
              P.toLocalChartFamily P.zero)‖ ≤ ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ :=
                  by
        rw [← PiLp.sub_apply]
        exact PiLp.norm_apply_le _ _
      have h2 := herr p
      have hcf0 : 0 ≤ cf :=
        nonneg_of_mul_nonneg_right
          (((norm_nonneg _).trans h2.le).trans_eq (mul_comm cf (ρ p))) (hρ p)
      have h3 : cf * ρ p ≤ c 2 * (200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp
          i.2)).radius / T) :=
        mul_le_mul hcf hp (hρ p).le (hcf0.trans hcf)
      have h4 : c 2 * (200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T) =
          200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius := by ring
      exact (h1.trans_lt h2).trans_le (h3.trans_eq h4)
  have hZI := fun hp => C.zeroBlock_eq_zero_of_large_scale i hZB (p := p) hp
  have hE := hbound C.E (c 2) le_rfl k6 fun hp => (hZI hp).2.2
  refine ⟨hbound C.g₁ (c 0) (by linarith only [hc1, hc2]) k4 fun hp => (hZI hp).1,
    hbound C.g₂ (c 1) hc2.le k5 fun hp => (hZI hp).2.1, hE, fun z hz => ?_⟩
  obtain ⟨a', b', ha', hb', hab, rfl⟩ := hz
  have hsub : (a' • cgpGlobalMap P.toLocalChartFamily P.zero p + b' • C.E p) (.inr (.inr (.inr
      (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) - cgpGlobalMap P.toLocalChartFamily P.zero p
          (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) =
      b' • (C.E p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) - cgpGlobalMap
          P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily
              P.zero)) := by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_sub,
      show a' = 1 - b' by linarith only [hab], sub_smul, one_smul]
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb']
  have hb1 : b' ≤ 1 := by linarith only [ha', hab]
  calc b' * ‖C.E p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) -
      cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex
          P.toLocalChartFamily P.zero)‖ ≤ ‖C.E p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex
              P.toLocalChartFamily P.zero) - cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr
                  (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hb1
    _ < 200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius := hE

theorem StageChainWithPlanes.zeroBlock_plane_le_ker_of_large_scale {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (i : P.zero.finite_centres.toFinset) :
    ∀ st : Fin 3, ∀ p : X, 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T
        < ρ p →
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st → ∀ y ∈ gafCloud P.toLocalChartFamily
              P.zero st,
      (closedBall y (80 * (Ξ st)⁻¹ * (S st * ρ (C.toChain.sel st y))) ∩
        ball ((gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p)) (8 * (Ξ st)⁻¹ * (S st * ρ (C.toChain.sel st ((gafStageQ
                P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap P.toLocalChartFamily
                    P.zero p)))))).Nonempty →
      C.toChain.plane st y ≤ LinearMap.ker ((blockProjCLM (V := fun _ : GlobalBlockIndex
          P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex
              P.toLocalChartFamily P.zero)) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -, he, hT, -, -, -, -, hεr⟩ := C.toChain.std
  obtain ⟨hnum, -⟩ := C.toChain.numbers
  have hT0 : 0 < T := by linarith only [hT, hΔ]
  intro st
  rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) st with rfl | rfl | rfl
  · intro p hp hx y hy hw
    rw [C.sel_eq.1] at hw
    rw [C.plane_eq.1]
    exact (C.planes₀.zero_block hΔ hΛ hLΛ hT0 (by linarith only [he]) (by linarith only [hεr.1])
      (hnum 0).1 (C.rough.sigma_le 0).le C.x₀ i
      (gafStageQ_starProjection_globalMap P.toLocalChartFamily P.zero 0 p).symm hx hp hy hw).2
  · intro p hp hx y hy hw
    rw [C.sel_eq.2.1] at hw
    rw [C.plane_eq.2.1]
    exact (C.planes₁.zero_block hΔ hΛ hLΛ hT0 (by linarith only [he]) (by linarith only [hεr.1])
      (hnum 1).1 (C.rough.sigma_le 1).le C.x₀ i
      (gafStageQ_starProjection_globalMap P.toLocalChartFamily P.zero 1 p).symm hx hp hy hw).2
  · intro p hp hx y hy hw
    rw [C.sel_eq.2.2] at hw
    rw [C.plane_eq.2.2]
    exact (C.planes₂.zero_block hΔ hΛ hLΛ hT0 (by linarith only [he]) (by linarith only [hεr.1])
      (hnum 2).1 (C.rough.sigma_le 2).le C.x₀ i
      (gafStageQ_starProjection_globalMap P.toLocalChartFamily P.zero 2 p).symm hx hp hy hw).2

theorem StageChainWithPlanes.zeroBlock_stageOutput_eq_zero_of_chain {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (i : P.zero.finite_centres.toFinset) {p : X}
    (hp : 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ p) :
    C.toChain.g₁ p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0 ∧
        C.toChain.g₂ p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0 ∧
            C.toChain.E p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0 :=
  StageChain.zeroBlock_eq_zero_of_large_scale (P := P) C.toChain i (C.zeroBlock_plane_le_ker_of_large_scale i) hp

theorem StageChainWithPlanes.zeroBlock_stageOutput_close_of_chain {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (i : P.zero.finite_centres.toFinset) (p : X) :
    ‖C.toChain.g₁ p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) -
        cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex
            P.toLocalChartFamily P.zero)‖ < 200 * c 2 / T * (P.zero.zero i.1
                ((Set.Finite.mem_toFinset _).mp i.2)).radius ∧
    ‖C.toChain.g₂ p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) -
        cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex
            P.toLocalChartFamily P.zero)‖ < 200 * c 2 / T * (P.zero.zero i.1
                ((Set.Finite.mem_toFinset _).mp i.2)).radius ∧
    ‖C.toChain.E p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) -
        cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex
            P.toLocalChartFamily P.zero)‖ < 200 * c 2 / T * (P.zero.zero i.1
                ((Set.Finite.mem_toFinset _).mp i.2)).radius ∧
    ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p) (C.toChain.E p),
      ‖z (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) - cgpGlobalMap
          P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily
              P.zero)‖ < 200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp
                  i.2)).radius :=
  StageChain.zeroBlock_close_to_global_of_large_scale (P := P) C.toChain i (C.zeroBlock_plane_le_ker_of_large_scale i) p

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem StageChainWithPlanes.inputs
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ Ĉ.E ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (cgpGlobalMap P.toLocalChartFamily P.zero) ∧
    200 * c 2 / T < 1 / 1000 ∧
    (∀ (k : P.zero.finite_centres.toFinset) p, ‖Ĉ.E p (.inr (.inr (.inr (.inl k)))) -
        cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl k))))‖ <
      200 * c 2 / T * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ∧
    (∃ Hd : ℝ, Hd < 1 / 100 ∧ ∀ p (W : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) Ĉ.E p W -
        mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p W‖ ≤
        Hd * Real.sqrt (g.inner p W W)) ∧
    e < 1 / 40 := by
  have hstd := Ĉ.toChain.conditions.std
  have hnum := Ĉ.toChain.conditions.numbers
  obtain ⟨-, hΔ, -, -, -, -, he, hT, -⟩ := hstd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc2, -⟩ := hnum
  obtain ⟨Hd, hHd, hder⟩ := Ĉ.toChain.stage_derivative_lt.2.2
  have hT0 : 0 < T := by nlinarith
  refine ⟨Ĉ.toChain.stage_smooth.2.2, Ĉ.toChain.globalMap_smooth, ?_,
    fun k p => (Ĉ.zeroBlock_stageOutput_close_of_chain k p).2.2.1, ⟨Hd, by linarith, hder⟩, he⟩
  rw [div_lt_iff₀ hT0]
  nlinarith

theorem StageChainWithPlanes.zeroDomain_isCompact_and_defined
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2)
    (k : P.zero.finite_centres.toFinset) :
    IsCompact (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
    (∃ Ψ : X ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ X,
      Ψ '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E ∧
      Ψ '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z = 2 / 5} =
        zspFace P.toLocalChartFamily P.zero k Ĉ.E) ∧
    frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) =
      zspFace P.toLocalChartFamily P.zero k Ĉ.E ∧
    closedBall (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
        ((381 / 1000 - e) * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ⊆
      interior (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
    zspDomain P.toLocalChartFamily P.zero k Ĉ.E ⊆
      ball (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
        ((402 / 1000 + e) * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ∧
    (∀ z ∈ zspFace P.toLocalChartFamily P.zero k Ĉ.E,
      |(P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z - 2 / 5| < 1 / 500) ∧
    ∃ O : Set X, IsOpen O ∧ zspFace P.toLocalChartFamily P.zero k Ĉ.E ⊆ O ∧
      (∀ z ∈ O, 99 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius <
          (Ĉ.E z (.inr (.inr (.inr (.inl k))))).snd ∧
        ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
          (fun y => ((Ĉ.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (Ĉ.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) z ∧
        (z ∈ zspDomain P.toLocalChartFamily P.zero k Ĉ.E ↔
          ((Ĉ.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
            (Ĉ.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 ≤ 0)) ∧
      ∀ z ∈ zspFace P.toLocalChartFamily P.zero k Ĉ.E, mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
        (fun y => ((Ĉ.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (Ĉ.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) z ≠ 0 := by
  obtain ⟨hf, hF, hδ₀, hZE, ⟨Hd, hHd, hder⟩, he⟩ := Ĉ.inputs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := exists_zero_domain_diffeomorphism P.toLocalChartFamily P.zero k Ĉ.E hf hF
    hδ₀ (hZE k) hHd hder hεr he
  exact ⟨h1, h2, h3, h4, h5, h6, zsp_defining P.toLocalChartFamily P.zero k Ĉ.E hf hF hδ₀
    (hZE k) hHd hder hεr he⟩

theorem StageChainWithPlanes.zeroDomain_radius_bounds
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2) (he : e ≤ 1 / 1000)
    (k : P.zero.finite_centres.toFinset) :
    closedBall (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
        (38 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ⊆
      interior (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
    zspDomain P.toLocalChartFamily P.zero k Ĉ.E ⊆
      ball (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
        (42 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) := by
  have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨-, -, -, h4, h5, -⟩ := Ĉ.zeroDomain_isCompact_and_defined hεr k
  exact ⟨(_root_.Metric.closedBall_subset_closedBall (by nlinarith)).trans h4,
    h5.trans (_root_.Metric.ball_subset_ball (by nlinarith))⟩

theorem StageChainWithPlanes.disjoint
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2)
    {k k' : P.zero.finite_centres.toFinset} (hkk : k ≠ k') :
    Disjoint (zspDomain P.toLocalChartFamily P.zero k Ĉ.E)
      (zspDomain P.toLocalChartFamily P.zero k' Ĉ.E) := by
  have hstd := Ĉ.toChain.conditions.std
  obtain ⟨-, -, -, -, -, -, he, -⟩ := hstd
  have hsub : ∀ j : P.zero.finite_centres.toFinset,
      zspDomain P.toLocalChartFamily P.zero j Ĉ.E ⊆
        ball j.1 (P.zero.zero j.1 ((Set.Finite.mem_toFinset _).mp j.2)).radius := fun j => by
    have hR := (P.zero.zero j.1 ((Set.Finite.mem_toFinset _).mp j.2)).radius_pos
    obtain ⟨-, -, -, -, h5, -⟩ := Ĉ.zeroDomain_isCompact_and_defined hεr j
    intro z hz
    have h6 := h5 hz
    rw [mem_ball] at h6 ⊢
    rw [P.zero.zero_center j.1 ((Set.Finite.mem_toFinset _).mp j.2)] at h6
    nlinarith
  have hne : k.1 ≠ k'.1 := fun h => hkk (Subtype.ext h)
  exact (P.zero.disjoint k.1 _ k'.1 _ hne).mono (hsub k) (hsub k')

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem StageChainWithPlanes.zeroDomain_types
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hεr : εr < 1 / 2) (k : P.zero.finite_centres.toFinset) :
    (CompactModelSublevel oM (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
        {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
      PointSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
        {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
      CircleSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
        {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
      ProjectiveSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
        {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
      KleinSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
        {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5}) ∧
    Nonempty (zspDomain P.toLocalChartFamily P.zero k Ĉ.E ≃ₜ
      {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5}) ∧
    ((zspFace P.toLocalChartFamily P.zero k Ĉ.E = ∅ ∧
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E = univ) ∨
      Nonempty (zspFace P.toLocalChartFamily P.zero k Ĉ.E ≃ₜ Metric.sphere (0 : E3) 1) ∨
      Nonempty (zspFace P.toLocalChartFamily P.zero k Ĉ.E ≃ₜ
        (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))) ∧
    ((zspFace P.toLocalChartFamily P.zero k Ĉ.E).Nonempty →
      IsCompact (zspFace P.toLocalChartFamily P.zero k Ĉ.E) ∧
      IsConnected (zspFace P.toLocalChartFamily P.zero k Ĉ.E)) := by
  have hk := (Set.Finite.mem_toFinset _).mp k.2
  have ha : (2 / 5 : ℝ) ∈ Icc (1 / 5 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨-, ⟨Ψ, hΨ1, hΨ2⟩, -⟩ := Ĉ.zeroDomain_isCompact_and_defined hεr k
  have hface : ∀ s : Set X, Nonempty (s ≃ₜ Ψ '' s) := fun s => ⟨Ψ.toHomeomorph.image s⟩
  refine ⟨P.zero_sublevel_types k.1 hk (2 / 5) ha, ?_, ?_, fun hne => ?_⟩
  · obtain ⟨h⟩ := hface {x | (P.zero.zero k.1 hk).radial x ≤ 2 / 5}
    exact ⟨((Homeomorph.setCongr hΨ1).symm.trans h.symm)⟩
  · obtain ⟨h⟩ := hface {x | (P.zero.zero k.1 hk).radial x = 2 / 5}
    have h' := (Homeomorph.setCongr hΨ2).symm.trans h.symm
    rcases P.zero_face_type hk ha with ⟨hu, he⟩ | ⟨⟨e1⟩⟩ | ⟨⟨e1⟩⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rw [← hΨ2, he, image_empty]
      · rw [← hΨ1, hu]
        exact image_univ_of_surjective (f := (Ψ : X → X)) Ψ.surjective
    · exact Or.inr (Or.inl ⟨h'.trans e1⟩)
    · exact Or.inr (Or.inr ⟨h'.trans e1⟩)
  · have hne' : {x | (P.zero.zero k.1 hk).radial x = 2 / 5}.Nonempty := by
      rw [← hΨ2] at hne
      exact hne.of_image
    obtain ⟨hc, hcon, -⟩ := P.zero_face_connected hk ha hne'
    rw [← hΨ2]
    exact ⟨hc.image Ψ.continuous, hcon.image _ Ψ.continuous.continuousOn⟩

theorem StageChainWithPlanes.zeroDomain_row
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hεr : εr < 1 / 2) :
    (∀ k : P.zero.finite_centres.toFinset,
      IsCompact (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
      (∃ Ψ : X ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ X,
        Ψ '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
          zspDomain P.toLocalChartFamily P.zero k Ĉ.E ∧
        Ψ '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z = 2 / 5} =
          zspFace P.toLocalChartFamily P.zero k Ĉ.E) ∧
      frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) =
        zspFace P.toLocalChartFamily P.zero k Ĉ.E ∧
      closedBall (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
          ((381 / 1000 - e) * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ⊆
        interior (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
      zspDomain P.toLocalChartFamily P.zero k Ĉ.E ⊆
        ball (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
          ((402 / 1000 + e) * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ∧
      (∃ O : Set X, IsOpen O ∧ zspFace P.toLocalChartFamily P.zero k Ĉ.E ⊆ O ∧
        (∀ z ∈ O, 99 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius <
            (Ĉ.E z (.inr (.inr (.inr (.inl k))))).snd ∧
          ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
            (fun y => ((Ĉ.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
              (Ĉ.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) z ∧
          (z ∈ zspDomain P.toLocalChartFamily P.zero k Ĉ.E ↔
            ((Ĉ.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
              (Ĉ.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 ≤ 0)) ∧
        ∀ z ∈ zspFace P.toLocalChartFamily P.zero k Ĉ.E, mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
          (fun y => ((Ĉ.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
            (Ĉ.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) z ≠ 0) ∧
      (CompactModelSublevel oM (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
          {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
        PointSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
          {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
        CircleSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
          {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
        ProjectiveSoulCoreSublevel
          (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
          {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
        KleinSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
          {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5}) ∧
      Nonempty (zspDomain P.toLocalChartFamily P.zero k Ĉ.E ≃ₜ
        {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5}) ∧
      ((zspFace P.toLocalChartFamily P.zero k Ĉ.E = ∅ ∧
          zspDomain P.toLocalChartFamily P.zero k Ĉ.E = univ) ∨
        Nonempty (zspFace P.toLocalChartFamily P.zero k Ĉ.E ≃ₜ Metric.sphere (0 : E3) 1) ∨
        Nonempty (zspFace P.toLocalChartFamily P.zero k Ĉ.E ≃ₜ
          (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))) ∧
      ((zspFace P.toLocalChartFamily P.zero k Ĉ.E).Nonempty →
        IsCompact (zspFace P.toLocalChartFamily P.zero k Ĉ.E) ∧
        IsConnected (zspFace P.toLocalChartFamily P.zero k Ĉ.E))) ∧
    (∀ k k' : P.zero.finite_centres.toFinset, k ≠ k' →
      Disjoint (zspDomain P.toLocalChartFamily P.zero k Ĉ.E)
        (zspDomain P.toLocalChartFamily P.zero k' Ĉ.E)) ∧
    (e ≤ 1 / 1000 → ∀ k : P.zero.finite_centres.toFinset,
      closedBall (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
          (38 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ⊆
        interior (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
      zspDomain P.toLocalChartFamily P.zero k Ĉ.E ⊆
        ball (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
          (42 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)) := by
  refine ⟨fun k => ?_, fun k k' hkk => Ĉ.disjoint hεr hkk,
    fun he k => Ĉ.zeroDomain_radius_bounds hεr he k⟩
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := Ĉ.zeroDomain_isCompact_and_defined hεr k
  exact ⟨h1, h2, h3, h4, h5, h7, Ĉ.zeroDomain_types hεr k⟩

theorem removed_region
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hεr : εr < 1 / 2) :
    IsCompact (⋃ k : P.zero.finite_centres.toFinset,
      zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
    IsCompact ((⋃ k : P.zero.finite_centres.toFinset,
      interior (zspDomain P.toLocalChartFamily P.zero k Ĉ.E))ᶜ) ∧
    (∀ k : P.zero.finite_centres.toFinset,
      closedBall (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
          ((381 / 1000 - e) * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ⊆
        interior (⋃ k : P.zero.finite_centres.toFinset,
          zspDomain P.toLocalChartFamily P.zero k Ĉ.E)) ∧
    ∀ k k' : P.zero.finite_centres.toFinset, k ≠ k' →
      Disjoint (zspFace P.toLocalChartFamily P.zero k Ĉ.E)
        (zspFace P.toLocalChartFamily P.zero k' Ĉ.E) := by
  obtain ⟨hrow, hdisj, -⟩ := Ĉ.zeroDomain_row hεr
  refine ⟨isCompact_iUnion fun k => (hrow k).1,
    (isOpen_iUnion fun k => isOpen_interior).isClosed_compl.isCompact, fun k => ?_,
    fun k k' hkk => ?_⟩
  · exact (hrow k).2.2.2.1.trans (interior_mono (subset_iUnion (fun k =>
      zspDomain P.toLocalChartFamily P.zero k Ĉ.E) k))
  · rw [← (hrow k).2.2.1, ← (hrow k').2.2.1]
    exact (hdisj k k' hkk).mono ((hrow k).1.isClosed.frontier_subset)
      ((hrow k').1.isClosed.frontier_subset)

end Final

end DifferentialGeometry.Geometry.Collapse
