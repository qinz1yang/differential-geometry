module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StagePlaneData
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroBlockIsolation
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections

@[expose] public section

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

section

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricNZA
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNZA
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCZA
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem original_zero_block_of_large_scale
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hT : 0 < T) (he : e < 1 / 10) (hεr : 0 ≤ 1 + εr) (i : P.zero.finite_centres.toFinset)
    {p : X} (hρp : 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ p) :
    cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i)))) = 0 := by
  have hr := (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius_pos
  refine original_zero_block P hT he hεr i (lt_of_le_of_lt ?_ hρp)
  rw [div_le_div_iff_of_pos_right hT]
  linarith

theorem original_zero_marker
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hT : 0 < T) (he : e < 1 / 10) (hεr : 0 ≤ 1 + εr) (i : P.zero.finite_centres.toFinset)
    {p : X} (hρp : 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ p) :
    (cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))).snd = 0 := by
  rw [original_zero_block_of_large_scale P hT he hεr i hρp]
  rfl

end

theorem gafStage_zeroTag_mem {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (st : Fin 3)
    (i : P.zero.finite_centres.toFinset) : (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex
        P.toLocalChartFamily P.zero) ∈ gafStageTags P.toLocalChartFamily P.zero st := by
  have h1 : (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) ∈ gafStageTags
      P.toLocalChartFamily P.zero 1 := by
    change (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) ∈ cgpEdgeProjectionTags
        P.toLocalChartFamily P.zero
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have h2 : (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) ∈ gafStageTags
      P.toLocalChartFamily P.zero 2 := by
    change (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) ∈ cgpSlimProjectionTags
        P.toLocalChartFamily P.zero
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  fin_cases st
  · exact Finset.mem_univ _
  · exact h1
  · exact h2

theorem gafStageQ_starProjection_zeroTag {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (st : Fin 3)
    (i : P.zero.finite_centres.toFinset) (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily
        P.zero => ℝ²)) :
    (gafStageQ P.toLocalChartFamily P.zero st).starProjection z (.inr (.inr (.inr (.inl i))) :
        GlobalBlockIndex P.toLocalChartFamily P.zero) = z (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex
            P.toLocalChartFamily P.zero) := by
  classical
  rw [gafStageQ_starProjection, DifferentialGeometry.Geometry.Metric.blockRestrict_apply]
  simp only [gafStage_zeroTag_mem P st i, ↓reduceIte]

theorem StageChain.contributor_zero {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (st : Fin 3)
    (i : P.zero.finite_centres.toFinset) {p : X} (hp : 200 * (P.zero.zero i.1
        ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ p) {x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex
            P.toLocalChartFamily P.zero => ℝ²)}
    (hxp : (gafStageQ P.toLocalChartFamily P.zero st).starProjection (cgpGlobalMap
        P.toLocalChartFamily P.zero p) = x)
    (hx : x ∈ gafCloud P.toLocalChartFamily P.zero st) {y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex
        P.toLocalChartFamily P.zero => ℝ²)} (hy : y ∈ gafCloud P.toLocalChartFamily P.zero st)
    (hw : (closedBall y (80 * (Ξ st)⁻¹ * (S st * ρ (C.sel st y))) ∩
        ball x (8 * (Ξ st)⁻¹ * (S st * ρ (C.sel st x)))).Nonempty) :
    y (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0 := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, -, he, hT, -, -, -, -, hεr⟩ := C.std
  obtain ⟨hnum, -⟩ := C.numbers
  obtain ⟨hΞ, hS, hmo, -⟩ := hnum st
  have hT0 : 0 < T := by linarith only [hT, hΔ]
  have hΔ0 : 0 ≤ Δ := by linarith only [hΔ]
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by
    have h' : Λ * (1000000 * Δ) = 1000000 * Δ * Λ := by ring
    linarith only [h', hLΛ]
  have hin := stage_inputs P.toLocalChartAtlas hΛ hΔ hμ hτ (by linarith only [he]) hLΛ
      st
    (C.sel st) (C.hsel st) hΞ hS hmo
  have hyE := gafCloud_subset_enlarged P.toLocalChartFamily P.zero hΔ0 st hy
  have hxE := gafCloud_subset_enlarged P.toLocalChartFamily P.zero hΔ0 st hx
  obtain ⟨z, hz1, hz2⟩ := hw
  have hA : 0 < (Ξ st)⁻¹ := inv_pos.mpr hΞ
  have hry : 0 < S st * ρ (C.sel st y) := mul_pos hS (hρ _)
  have hd1 : dist z y ≤ 80 * (Ξ st)⁻¹ * (S st * ρ (C.sel st y)) := mem_closedBall.mp hz1
  have hd2 : dist z x < 8 * (Ξ st)⁻¹ * (S st * ρ (C.sel st x)) := mem_ball.mp hz2
  have hm1 := le_max_left (S st * ρ (C.sel st y)) (S st * ρ (C.sel st x))
  have hm2 := le_max_right (S st * ρ (C.sel st y)) (S st * ρ (C.sel st x))
  have e1 : 80 * (Ξ st)⁻¹ * (S st * ρ (C.sel st y)) ≤
      80 * (Ξ st)⁻¹ * max (S st * ρ (C.sel st y)) (S st * ρ (C.sel st x)) :=
    mul_le_mul_of_nonneg_left hm1 (mul_nonneg (by norm_num) hA.le)
  have e2 : 8 * (Ξ st)⁻¹ * (S st * ρ (C.sel st x)) ≤
      8 * (Ξ st)⁻¹ * max (S st * ρ (C.sel st y)) (S st * ρ (C.sel st x)) :=
    mul_le_mul_of_nonneg_left hm2 (mul_nonneg (by norm_num) hA.le)
  have hAM : 0 ≤ (Ξ st)⁻¹ * max (S st * ρ (C.sel st y)) (S st * ρ (C.sel st x)) :=
    mul_nonneg hA.le (hry.le.trans hm1)
  have e3 : 80 * (Ξ st)⁻¹ * max (S st * ρ (C.sel st y)) (S st * ρ (C.sel st x)) +
      8 * (Ξ st)⁻¹ * max (S st * ρ (C.sel st y)) (S st * ρ (C.sel st x)) ≤
      128 * (Ξ st)⁻¹ * max (S st * ρ (C.sel st y)) (S st * ρ (C.sel st x)) := by
    have q1 : 80 * (Ξ st)⁻¹ * max (S st * ρ (C.sel st y)) (S st * ρ (C.sel st x)) +
        8 * (Ξ st)⁻¹ * max (S st * ρ (C.sel st y)) (S st * ρ (C.sel st x)) =
        88 * ((Ξ st)⁻¹ * max (S st * ρ (C.sel st y)) (S st * ρ (C.sel st x))) := by ring
    have q2 : 128 * (Ξ st)⁻¹ * max (S st * ρ (C.sel st y)) (S st * ρ (C.sel st x)) =
        128 * ((Ξ st)⁻¹ * max (S st * ρ (C.sel st y)) (S st * ρ (C.sel st x))) := by ring
    rw [q1, q2]
    linarith only [hAM]
  have hdyx : dist y x ≤
      128 * (Ξ st)⁻¹ * max (S st * ρ (C.sel st y)) (S st * ρ (C.sel st x)) := by
    have htri := dist_triangle_left y x z
    linarith only [htri, hd1, hd2, e1, e2, e3]
  have hrat := (hin.2.2.2 x hxE y hyE hdyx).1
  have hpre := (gafCloud_preimage_ratio_two P.toLocalChartFamily P.zero hΔ hΛ hsmall st (C.sel
      st)
    (C.hsel st) x hx p hxp).1
  have hρxy : ρ (C.sel st x) * 3 / 5 ≤ ρ (C.sel st y) := by
    refine le_of_mul_le_mul_left ?_ hS
    rw [show S st * (ρ (C.sel st x) * 3 / 5) = S st * ρ (C.sel st x) / (5 / 3) by ring]
    exact hrat
  have hR := (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius_pos
  have hRT : 0 < (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T := div_pos hR hT0
  have key : 20 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ (C.sel st
      y) := by
    have q1 : 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T = 200 *
        ((P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T) := by ring
    have q2 : 20 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T = 20 *
        ((P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T) := by ring
    rw [q1] at hp
    rw [q2]
    linarith only [hp, hpre, hρxy, hRT]
  rw [← C.hsel st y hyE]
  classical
  rw [cgpProjMap, DifferentialGeometry.Geometry.Metric.blockRestrict_apply]
  simp only [gafStage_zeroTag_mem P st i, ↓reduceIte]
  exact original_zero_block P.toLocalChartAtlasWithResidual hT0 (by linarith only [he])
    (by linarith only [hεr.1]) i key

theorem StageChain.slot_zero {X : Type} [MetricSpace X] [ChartedSpace E3 X]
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
      ∀ y ∈ gafCloud P.toLocalChartFamily P.zero st,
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
    Submodule.starProjection_orthogonal_ker_eq_zero_and_le_of_le _ _ (C.contributor_zero st i hp rfl hx hy hwy) (hZB st p hp y hy
        hwy)
  have hloc' := ((C.slot st).bounds _ hx _ hz).2.2.2 _ 0 hcontrib
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, blockProjCLM_apply] at hloc'
  exact hloc'

theorem StageChain.stage_step {X : Type} [MetricSpace X] [ChartedSpace E3 X]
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
      ∀ y ∈ gafCloud P.toLocalChartFamily P.zero st,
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
  have ha := C.slot_zero st i hZB hp hx hz
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, gafStageQ_starProjection_zeroTag P st i,
    gafStageQ_starProjection_zeroTag P st i, ha, hw, sub_zero, smul_zero, add_zero]

theorem StageChain.zeroBlock_eq_zero {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (i : P.zero.finite_centres.toFinset)
    (hZB : ∀ st : Fin 3, ∀ p : X, 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp
        i.2)).radius / T < ρ p →
      ∀ y ∈ gafCloud P.toLocalChartFamily P.zero st,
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
    exact C.stage_step 0 i hZB hp _ _ h0 fun hψ => tube.1 (subset_tsupport _ hψ)
  have h2 : C.g₂ p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0 := by
    rw [(C.stage_formula 0 p).2.2.2.2.1, C.Ψ_eq.2.1]
    exact C.stage_step 1 i hZB hp _ _ h1 fun hψ => tube.2.1 (subset_tsupport _ hψ)
  have h3 : C.E p (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0 := by
    rw [(C.stage_formula 0 p).2.2.2.2.2, C.Ψ_eq.2.2]
    exact C.stage_step 2 i hZB hp _ _ h2 fun hψ => tube.2.2 (subset_tsupport _ hψ)
  exact ⟨h1, h2, h3⟩

private theorem zsp01_stage_constants_GAF8z
    {Ξ₀ Ξ₁ Ξ₂ S₀ S₁ S₂ c₀ c₁ c₂ : ℝ}
    (hΞ₀ : 0 < Ξ₀) (hΞ₁ : 0 < Ξ₁) (hΞ₂ : 0 < Ξ₂)
    (hS₀ : 0 < S₀) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    (hv₁ : 5 / 3 * Ξ₀ * S₀ < c₀)
    (hv₂ : c₀ + (5 / 3 * Ξ₁ * S₁ + (1 + Ξ₁) * c₀) < c₁)
    (hv₃ : c₁ + (5 / 3 * Ξ₂ * S₂ + (1 + Ξ₂) * c₁) < c₂) :
    0 < c₀ ∧ c₀ < c₁ ∧ c₁ < c₂ := by
  have hc₀ : 0 < c₀ := (mul_pos (mul_pos (by norm_num) hΞ₀) hS₀).trans hv₁
  have hc₁ : c₀ < c₁ :=
    (le_add_of_nonneg_right (by positivity)).trans_lt hv₂
  have hc₁pos : 0 < c₁ := hc₀.trans hc₁
  have hc₂ : c₁ < c₂ :=
    (le_add_of_nonneg_right (by positivity)).trans_lt hv₃
  exact ⟨hc₀, hc₁, hc₂⟩

private theorem zsp01_displacement_estimate_GAF8z
    {B : Type*} [NormedAddCommGroup B] {u v : B} {n r cf cmax : ℝ}
    (R T : ℝ) (hr : 0 < r) (hδ : 0 < 200 * cmax / T * R)
    (hcf : cf ≤ cmax) (hcoord : ‖u - v‖ ≤ n) (hn : 0 ≤ n)
    (herr : n < cf * r) (hZI : 200 * R / T < r → u = 0 ∧ v = 0) :
    ‖u - v‖ < 200 * cmax / T * R := by
  by_cases hp : 200 * R / T < r
  · obtain ⟨hu, hv⟩ := hZI hp
    rw [hu, hv, sub_zero, norm_zero]
    exact hδ
  · have hrle : r ≤ 200 * R / T := not_lt.mp hp
    have hcf0 : 0 ≤ cf :=
      nonneg_of_mul_nonneg_right ((hn.trans herr.le).trans_eq (mul_comm cf r)) hr
    have hmul : cf * r ≤ cmax * (200 * R / T) :=
      mul_le_mul hcf hrle hr.le (hcf0.trans hcf)
    have heq : cmax * (200 * R / T) = 200 * cmax / T * R := by ring
    exact (hcoord.trans_lt herr).trans_le (hmul.trans_eq heq)

private theorem zsp01_segment_estimate_GAF8z
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (u v : B) {d a b : ℝ} (hv : ‖v - u‖ < d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • u + b • v - u‖ < d := by
  have hsub : a • u + b • v - u = b • (v - u) := by
    rw [smul_sub, show a = 1 - b by linarith only [hab], sub_smul, one_smul]
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  have hb1 : b ≤ 1 := by linarith only [ha, hab]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb1).trans_lt hv

theorem StageChain.zeroBlock_error_lt {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (i : P.zero.finite_centres.toFinset)
    (hZB : ∀ st : Fin 3, ∀ p : X, 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp
        i.2)).radius / T < ρ p →
      ∀ y ∈ gafCloud P.toLocalChartFamily P.zero st,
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
  obtain ⟨k4, k5, k6⟩ := C.stage_error_lt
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
  have hZI := fun hp => C.zeroBlock_eq_zero i hZB (p := p) hp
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

end DifferentialGeometry.Geometry.Collapse
