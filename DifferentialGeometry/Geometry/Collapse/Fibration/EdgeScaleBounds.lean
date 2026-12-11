module

public import DifferentialGeometry.Analysis.Calculus.Manifold.WeightedBlendBounds
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Collapse.Fibration.AdjustedScaleInputs
public import DifferentialGeometry.Geometry.Collapse.Fibration.AdjustedScaleStageOne
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainRow

@[expose] public section

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis.Calculus.Cutoff
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

section

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricNASB
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNASB
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCASB
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem abs_mvfderiv_scale_le
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (x : X) (v : TangentSpace 𝓘(ℝ, E3) x) :
    |mvfderiv 𝓘(ℝ, E3) ρ x v| ≤ Λ * Real.sqrt (g.inner x v v) :=
  DifferentialGeometry.Geometry.Metric.Splitting.abs_mvfderiv_le_of_lipschitzWith_riemannianEDistOf g hmetric hΛ P.lipschitz_scale
    ((P.contMDiff_scale x).mdifferentiableAt (by simp)) v

theorem blend_scale_derivative_bound
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    {z : X → ℝ} {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    let χ : X → ℝ := fun p => markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1)
      (gafCircleVector P) (gafCircleMarker P) (cgpGlobalMap P.toLocalChartFamily P.zero p)
    (∀ p ∈ tsupport χ, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) z p ∧ |z p - ρ p| ≤ K₁ * Λ * ρ p ∧
        ∀ v : TangentSpace 𝓘(ℝ, E3) p,
          |mvfderiv 𝓘(ℝ, E3) z p v| ≤ K₂ * Λ * Real.sqrt (g.inner p v v)) →
      ∀ p, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => (1 - χ y) * ρ y + χ y * z y) p ∧
        |(1 - χ p) * ρ p + χ p * z p - ρ p| ≤ K₁ * Λ * ρ p ∧
        ∀ v : TangentSpace 𝓘(ℝ, E3) p,
          |mvfderiv 𝓘(ℝ, E3) (fun y => (1 - χ y) * ρ y + χ y * z y) p v| ≤
            (1 + K₂ + K₁ * (gafCutoffConstant * gafDerivativeBound)) * Λ *
              Real.sqrt (g.inner p v v) := by
  intro χ hz
  obtain ⟨hχs, hχ01, -, -, hχd⟩ := source_cutoff_derivative_bound P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc
    hγc hεr
  have hK₃ : 0 ≤ gafCutoffConstant * gafDerivativeBound :=
    mul_nonneg gafCutoffConstant_nonneg (le_trans zero_le_one one_le_gafDerivativeBound)
  refine Calculus.adjustedScale_slow_mfd (fun x v => Real.sqrt (g.inner x v v)) hΛ hK₁
    (add_nonneg hK₂ (mul_nonneg hK₁ hK₃))
    (fun x => (P.contMDiff_scale x).mdifferentiableAt (by simp)) hρ
    (abs_mvfderiv_scale_le P hΛ) (fun x => hχ01 x) fun x hx => ?_
  obtain ⟨hzd, hzv, hz'⟩ := hz x hx
  exact ⟨hzd, (hχs x).mdifferentiableAt (by simp), hzv, hz', hχd x⟩

end

section

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

attribute [local instance] LocalChartAtlas.instMetricN

local instance instCharted
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetric
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem blend_scale_derivative_bound_numerical
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    {Nb cw S : ℝ} (hN : 0 ≤ Nb) (hc : 0 ≤ cw) (hS : 0 < S) {z : X → ℝ} :
    let χ : X → ℝ := fun p => markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1)
      (gafCircleVector P.toLocalChartAtlas) (gafCircleMarker P.toLocalChartAtlas)
      (cgpGlobalMap P.toLocalChartFamily P.zero p)
    let Cρ : ℝ := 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + Nb * cw / S)
    (∀ p ∈ tsupport χ, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) z p ∧
        |z p - ρ p| ≤ 80 / 3 * Λ * ρ p ∧
        ∀ v : TangentSpace 𝓘(ℝ, E3) p, |mvfderiv 𝓘(ℝ, E3) z p v| ≤
          80 * Nb * cw * gafDerivativeBound / (3 * S) * Λ * Real.sqrt (g.inner p v v)) →
      ∀ p, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => (1 - χ y) * ρ y + χ y * z y) p ∧
        |(1 - χ p) * ρ p + χ p * z p - ρ p| ≤ Cρ * Λ * ρ p ∧
        (∀ v : TangentSpace 𝓘(ℝ, E3) p,
          |mvfderiv 𝓘(ℝ, E3) (fun y => (1 - χ y) * ρ y + χ y * z y) p v| ≤
            Cρ * Λ * Real.sqrt (g.inner p v v)) ∧
        (Cρ * Λ < 1 → 0 < (1 - χ p) * ρ p + χ p * z p) := by
  intro χ Cρ hz p
  have hL0 : 0 ≤ gafDerivativeBound := le_trans zero_le_one one_le_gafDerivativeBound
  have hK₂ : 0 ≤ 80 * Nb * cw * gafDerivativeBound / (3 * S) := by positivity
  obtain ⟨hC1, hC2⟩ := EdgeDisk.adjustedScale_constant_le hL0 gafCutoffConstant_nonneg hN hc hS
  obtain ⟨hd, hv, hD⟩ := blend_scale_derivative_bound P.toLocalChartAtlas hΛ hΔ hμ hτ hLΛ hLmax he hT hσs
    hσs1 hσc hγc hεr (by norm_num : (0 : ℝ) ≤ 80 / 3) hK₂ hz p
  have hρp := hρ p
  have hval : |(1 - χ p) * ρ p + χ p * z p - ρ p| ≤ Cρ * Λ * ρ p := by
    refine hv.trans ?_
    have hΛρ : 0 ≤ Λ * ρ p := mul_nonneg hΛ hρp.le
    have h := mul_le_mul_of_nonneg_right hC1 hΛρ
    calc 80 / 3 * Λ * ρ p = 80 / 3 * (Λ * ρ p) := by ring
      _ ≤ Cρ * (Λ * ρ p) := h
      _ = Cρ * Λ * ρ p := by ring
  refine ⟨hd, hval, fun v => ?_, fun hCΛ => Calculus.adjustedScale_pos hρp ?_ hCΛ⟩
  · refine (hD v).trans ?_
    have hn : 0 ≤ Λ * Real.sqrt (g.inner p v v) := mul_nonneg hΛ (Real.sqrt_nonneg _)
    have h := mul_le_mul_of_nonneg_right hC2 hn
    calc (1 + 80 * Nb * cw * gafDerivativeBound / (3 * S) +
          80 / 3 * (gafCutoffConstant * gafDerivativeBound)) * Λ * Real.sqrt (g.inner p v v)
        = (1 + 80 * Nb * cw * gafDerivativeBound / (3 * S) +
          80 / 3 * (gafCutoffConstant * gafDerivativeBound)) *
            (Λ * Real.sqrt (g.inner p v v)) := by ring
      _ ≤ Cρ * (Λ * Real.sqrt (g.inner p v v)) := h
      _ = Cρ * Λ * Real.sqrt (g.inner p v v) := by ring
  · exact hval

end

section

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN LocalChartAtlas.instMetricC

theorem stage_one_blend_step
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    {εc sg cw : ℝ} (hεc : 0 < εc) (hsg : 0 < sg) (hsgε : sg ≤ εc / 10000) (hcw : 0 ≤ cw)
    (sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel x) = x)
    (plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hscale : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      plane x ≤ LinearMap.ker ((blockMarkerCLM (cgpScaleTag P.toLocalChartFamily P.zero) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (a : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hda : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ z ∈ ball x (sg * ρ (sel x)),
      DifferentiableAt ℝ a z)
    (hmean : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ z ∈ ball x (sg * ρ (sel x)),
      ∀ ℓ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ,
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 0,
          (closedBall i (80 * εc⁻¹ * (sg * ρ (sel i))) ∩
            ball x (8 * εc⁻¹ * (sg * ρ (sel x)))).Nonempty →
          plane i ≤ LinearMap.ker
            (ℓ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)) →
        ∀ R₀ β : ℝ,
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 0,
          (closedBall i (80 * εc⁻¹ * (sg * ρ (sel i))) ∩
            ball x (8 * εc⁻¹ * (sg * ρ (sel x)))).Nonempty → |ℓ i - R₀| ≤ β) →
        |ℓ (a z) - R₀| ≤ β ∧ ‖ℓ.comp (fderiv ℝ a z)‖ ≤ 2 * cw * β / (sg * ρ (sel x))) :
    let χ : X → ℝ := fun p => markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1)
      (gafCircleVector P.toLocalChartAtlas) (gafCircleMarker P.toLocalChartAtlas)
      (cgpGlobalMap P.toLocalChartFamily P.zero p)
    let zρ : X → ℝ := fun p =>
      blockMarkerCLM (cgpScaleTag P.toLocalChartFamily P.zero)
        (a (cgpGlobalMap P.toLocalChartFamily P.zero p))
    let Cρ : ℝ := 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw / sg)
    ∀ p, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => (1 - χ y) * ρ y + χ y * zρ y) p ∧
      |(1 - χ p) * ρ p + χ p * zρ p - ρ p| ≤ Cρ * Λ * ρ p ∧
      (∀ v : TangentSpace 𝓘(ℝ, E3) p,
        |mvfderiv 𝓘(ℝ, E3) (fun y => (1 - χ y) * ρ y + χ y * zρ y) p v| ≤
          Cρ * Λ * Real.sqrt (g.inner p v v)) ∧
      (Cρ * Λ < 1 → 0 < (1 - χ p) * ρ p + χ p * zρ p) := by
  intro χ zρ Cρ
  have hz := stage_one_zrho_step P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr
    hεc hsg hsgε hcw sel hsel plane hscale a hda hmean
  exact blend_scale_derivative_bound_numerical P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr zero_le_one hcw hsg
    (fun p hp => ⟨(hz p hp).1, (hz p hp).2.1, fun v => by rw [mul_one]; exact (hz p hp).2.2 v⟩)

end

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem StageChain.scale_bounds {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (hcw : 0 ≤ cw 0)
    (hSΞ : S 0 ≤ Ξ 0 / 10000) :
    100 ≤ 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) ∧
    ∀ p, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) C.scale p ∧
      |C.scale p - ρ p| ≤ 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0)
          * Λ * ρ p ∧
      (∀ v : TangentSpace 𝓘(ℝ, E3) p, |mvfderiv 𝓘(ℝ, E3) C.scale p v| ≤
        100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ *
          Real.sqrt (g.inner p v v)) ∧
      0 < C.scale p := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, hLmax, he, hT, hσs, hσs1, hσc, hγc, hεr⟩ := C.conditions.std
  obtain ⟨hnum, -⟩ := C.conditions.numbers
  have hS0 : 0 < S 0 := (hnum 0).2.1
  have key := stage_one_blend_step P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr
    (hnum 0).1 hS0 hSΞ hcw (C.sel 0) (C.conditions.hsel 0) (C.plane 0) C.conditions.test0.2.2.2.1 (C.slot 0).map
    (fun x hx z hz => ((C.slot 0).bounds x hx z hz).2.1) (C.slot 0).mean
  have hfun : C.scale = fun y =>
      (1 - markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1)
        (gafCircleVector P.toLocalChartAtlas) (gafCircleMarker P.toLocalChartAtlas)
        (cgpGlobalMap P.toLocalChartFamily P.zero y)) * ρ y +
      markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1)
        (gafCircleVector P.toLocalChartAtlas) (gafCircleMarker P.toLocalChartAtlas)
        (cgpGlobalMap P.toLocalChartFamily P.zero y) *
      blockMarkerCLM (cgpScaleTag P.toLocalChartFamily P.zero) ((C.slot 0).map (cgpGlobalMap
          P.toLocalChartFamily P.zero y)) :=
    funext fun y => (C.scale_eq_first_blend y).2
  have hC1 : 1 ≤ gafDerivativeBound + 1 := by linarith only [one_le_gafDerivativeBound]
  have hC2 : 1 ≤ 1 + gafCutoffConstant + 1 * cw 0 / S 0 := by
    have h' : 0 ≤ 1 * cw 0 / S 0 := div_nonneg (by linarith only [hcw]) hS0.le
    linarith only [h', gafCutoffConstant_nonneg]
  have hprod := mul_le_mul hC1 hC2 zero_le_one (by linarith only [hC1])
  refine ⟨by nlinarith only [hprod], fun p => ⟨?_, ?_, fun v => ?_, (C.scale_pos p).2⟩⟩
  · rw [hfun]
    exact (key p).1
  · rw [hfun]
    exact (key p).2.1
  · rw [hfun]
    exact (key p).2.2.1 v

theorem scale_bounds_row (Kj : ℕ) {ν β₂ cadj : ℝ} (hν : 0 < ν) (hν1 : ν < 1) (hβ₂ : 0 < β₂)
    (hβ₂1 : β₂ < 1 / 1000000) (hcadj : 0 < cadj) :
    ∃ (θ : Fin 3 → ℝ) (Ξ : Fin 3 → ℝ → ℝ) (c Γ S eg cw : Fin 3 → ℝ),
      (∀ j, 0 < θ j ∧ 0 < Γ j ∧ Γ j < θ j ∧ 0 < Ξ j (Γ j) ∧
        smoothingModulusAt (gafStageDim j) Kj (5 / 3) (Ξ j) (Γ j) ∧ 0 < S j ∧
        S j < Ξ j (Γ j) / 10000 ∧ 0 < eg j ∧ eg j < Γ j * S j / 100 ∧ 0 < c j ∧ 0 ≤ cw j) ∧
      c 0 ≤ c 1 ∧ c 1 ≤ c 2 ∧ c 2 < cadj ∧
      ∃ σ η₂ γ₀ ηc θt : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ 0 < η₂ ∧ 0 < γ₀ ∧ γ₀ ≤ 1 ∧ 0 < ηc ∧
        0 < θt ∧ θt < 1 ∧
      ∀ Δ : ℝ, 1200 ≤ Δ → ∃ η₁ Lc₁ η₀₁ θs Lc₂ η₀₂ : ℝ, 0 < η₁ ∧ 0 < Lc₁ ∧ 0 < η₀₁ ∧
        0 < θs ∧ θs < 1 ∧ 0 < Lc₂ ∧ 0 < η₀₂ ∧
      ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
        {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
        {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
        {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
        4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θt ^ 2 / 1000 → μ * Δ ≤ θt / 100 → 3 * ν ≤ β 3 → β 3 < 1 →
        3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ → βc ≤ ηc → b ≤ η₁ → β 1 ≤ η₁ → 0 < σs →
        σs ≤ θt ^ 2 / 1000 → vs ≤ θt / 100 → 0 < ζ → ζ ≤ θt ^ 2 / 1000 → εr ≤ θt / 100 →
        20 * Λz ≤ T → σ⁻¹ ≤ Lmax → 1000 * tcpGraphConst * Δ * Λ < eg 0 → b ≤ η₀₁ →
        s < 1 / 1000000 → β 1 ≤ η₀₁ → Lc₁ ≤ Lmax →
        σc ≤ (eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg 1 / (20 * egpGraphConst) / 100 →
        σs ≤ (eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → vs < eg 1 / (20 * egpGraphConst) / 100 →
        ζ ≤ (eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg 1 / (20 * egpGraphConst) / (100 * (1000000 * Δ)) → β 2 = β₂ → β 1 ≤ η₀₂ →
        Lc₂ ≤ Lmax → σs < θs ^ 2 / 10 ^ 6 → vs < θs / 100 → ζ < θs ^ 2 / 10 ^ 6 →
        ζ < 1 / (100 * (1000000 * Δ)) → εr < θs / (100 * (1000000 * Δ)) → 0 ≤ εr →
        ∀ sel : Fin 3 → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
        (∀ st, ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
          cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st) (sel
              st x) = x) →
        ∃ C : StageChain P.toLocalChartAtlas Kj (fun j => Ξ j (Γ j)) Γ S eg c cw,
          C.sel = sel ∧
          100 ≤ 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) ∧
          ∀ p, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) C.scale p ∧
            |C.scale p - ρ p| ≤ 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0
                / S 0) * Λ * ρ p ∧
            (∀ v : TangentSpace 𝓘(ℝ, E3) p, |mvfderiv 𝓘(ℝ, E3) C.scale p v| ≤
              100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ *
                Real.sqrt (g.inner p v v)) ∧
            0 < C.scale p := by
  obtain ⟨θ, Ξ, c, Γ, S, eg, cw, hj, hc01, hc12, hc2, σ, η₂, γ₀, ηc, θt, hσ, hσ1, hη₂, hγ₀, hγ₀1,
    hηc, hθt, hθt1, hrow⟩ := chain_row Kj hν hν1 hβ₂ hβ₂1 hcadj
  refine ⟨θ, Ξ, c, Γ, S, eg, cw, hj, hc01, hc12, hc2, σ, η₂, γ₀, ηc, θt, hσ, hσ1, hη₂, hγ₀, hγ₀1,
    hηc, hθt, hθt1, fun Δ hΔ => ?_⟩
  obtain ⟨η₁, Lc₁, η₀₁, θs, Lc₂, η₀₂, k1, k2, k3, k4, k5, k6, k7, hrow'⟩ := hrow Δ hΔ
  refine ⟨η₁, Lc₁, η₀₁, θs, Lc₂, η₀₂, k1, k2, k3, k4, k5, k6, k7, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
        f27 f28 f29 f30 f31
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
    m1 m2 m3 m4 m5 m6 m7 m8 hεr0 sel hsel
  obtain ⟨C, hC⟩ := hrow' P f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
    f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30 f31
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
    m1 m2 m3 m4 m5 m6 m7 m8 hεr0 sel hsel
  obtain ⟨-, -, -, -, -, -, hSΞ, -, -, -, hcw⟩ := hj 0
  exact ⟨C, hC, C.scale_bounds hcw hSΞ.le⟩


end DifferentialGeometry.Geometry.Collapse
