module

public import DifferentialGeometry.Geometry.Fibration.StageChainE
public import DifferentialGeometry.Geometry.Fibration.StageChainZeroBlock
public import DifferentialGeometry.Geometry.Fibration.StagePlaneZeroBlock

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local instance instMetricNC14_GAF8Z {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_GAF8Z {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_GAF8Z {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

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
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ))) {p
            : X} (hp : 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ
                p)
    (hx : (gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap
        P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st) {z : BlockSpace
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
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² ×
            ℝ)))ᗮ.starProjection y = 0 ∧
      C.plane st y ≤ (LinearMap.ker ((blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
          P.zero => ℝ²) (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero)) :
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)))ᗮᗮ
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
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ))) {p
            : X} (hp : 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ
                p) (ψ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ) (w :
                    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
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
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ))) {p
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
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ))) (p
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
  have hbound : ∀ (f : X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (cf : ℝ),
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
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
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

end DifferentialGeometry.Geometry.Collapse
