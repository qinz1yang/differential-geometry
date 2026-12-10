module

public import DifferentialGeometry.Analysis.InnerProductSpace.ProjectionPerturbation
public import DifferentialGeometry.Geometry.Collapse.Fibration.AdjustmentChoiceApplications
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageSmooth
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageStepApplications
public import DifferentialGeometry.Geometry.Metric.CloudManifold
public import DifferentialGeometry.Geometry.Metric.CloudManifoldTangent

public section

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

section

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners ℝ E' G} {M : Type*} [TopologicalSpace M] [ChartedSpace G M]

end Generic

section Model

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

theorem perturbed_projection_estimate (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4)
    (st : Fin 3) (sel : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged L Z st, cgpProjMap L Z (gafStageTags L Z st) (sel x) = x)
    {Kj : ℕ} {εa cw sg : ℝ} (hsg : 0 < sg)
    (plane : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)))
    (O : CloudManifold (gafStageDim st) Kj εa cw (gafCloud L Z st) (gafCloudEnlarged L Z st)
      (fun x => sg * ρ (sel x)) plane)
    (ψ : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → ℝ) (hψI : ∀ y, ψ y ∈ Icc (0 : ℝ) 1)
    (f : X → BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) {E bc L₀ H₀ ν : ℝ}
    (hE0 : 0 ≤ E) (hE : E ≤ 3 * sg / 10) (hbc : 0 ≤ bc) (hL₀ : 0 ≤ L₀) (hH₀ : 0 ≤ H₀)
    (hν : 0 ≤ ν) (p : X)
    (hloc : f p ∈ tsupport ψ →
      (gafStageQ L Z st).starProjection (cgpGlobalMap L Z p) ∈ gafCloud L Z st)
    (hprior : ‖f p - cgpGlobalMap L Z p‖ ≤ E * ρ p)
    (hf : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) f p)
    (hψd : f p ∈ tsupport ψ → DifferentiableAt ℝ ψ (f p) ∧ ‖fderiv ℝ ψ (f p)‖ ≤ bc / ρ p)
    (Nw : TangentSpace 𝓘(ℝ, E3) p → ℝ) (hN : ∀ w, 0 ≤ Nw w)
    (hfirst : ∀ w, ‖mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p w‖ ≤ L₀ * Nw w)
    (hnormal : (gafStageQ L Z st).starProjection (cgpGlobalMap L Z p) ∈ gafCloud L Z st → ∀ w,
      ‖(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) -
          (plane ((gafStageQ L Z st).starProjection (cgpGlobalMap L Z p))).starProjection)
        ((gafStageQ L Z st).starProjection (mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p w))‖ ≤
        ν * Nw w)
    (hpriorD : ∀ w, ‖mvfderiv 𝓘(ℝ, E3) f p w - mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p w‖ ≤
      H₀ * Nw w) :
    ‖adjustmentMap (gafStageQ L Z st) O.ambient ψ (f p) - cgpGlobalMap L Z p‖ ≤
        (E + (5 / 3 * εa * sg + (1 + εa) * E)) * ρ p ∧
      (∀ w, ‖mvfderiv 𝓘(ℝ, E3) (adjustmentMap (gafStageQ L Z st) O.ambient ψ ∘ f) p w -
          mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p w‖ ≤
        ((5 / 3 * εa * sg + (1 + εa) * E) * bc * (L₀ + H₀) + εa * (L₀ + H₀) + ν + 2 * H₀) *
          Nw w) ∧
      (ψ (f p) = 1 → ∀ (μ : ℝ) (V : Submodule ℝ (TangentSpace 𝓘(ℝ, E3) p)),
        Module.finrank ℝ V = gafStageDim st → (∀ v ∈ V, v ≠ 0 → 0 < Nw v) →
        (∀ v ∈ V, μ * Nw v ≤
          ‖(plane ((gafStageQ L Z st).starProjection (cgpGlobalMap L Z p))).starProjection
            ((gafStageQ L Z st).starProjection (mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p v))‖) →
        εa * (L₀ + H₀) + H₀ < μ →
        ∃ hy : (gafStageQ L Z st).starProjection (f p) ∈
            cloudDomain (gafCloud L Z st) (fun x => sg * ρ (sel x)),
          let _ := O.cs
          LinearMap.range (mvfderiv 𝓘(ℝ, E3)
              (fun q => O.ambient ((gafStageQ L Z st).starProjection (f q))) p).toLinearMap =
            DifferentialGeometry.Geometry.Normal.actualZeroSetTangentSpace (gafStageDim st) O.zeroSet
              (O.p ⟨(gafStageQ L Z st).starProjection (f p), hy⟩) ∧
          Module.finrank ℝ (DifferentialGeometry.Geometry.Normal.actualZeroSetTangentSpace (gafStageDim st) O.zeroSet
            (O.p ⟨(gafStageQ L Z st).starProjection (f p), hy⟩)) = gafStageDim st) := by
  have hεa := O.eps_pos
  have hpst : ∀ x ∈ gafCloud L Z st, ∀ z ∈ ball x (sg * ρ (sel x)),
      ‖O.ambient z - (x + (plane x).starProjection (z - x))‖ ≤ εa * (sg * ρ (sel x)) :=
    fun x hx z hz => (O.ambient_value_deriv hx hz).1
  have hpd : ∀ x ∈ gafCloud L Z st, ∀ z ∈ ball x (sg * ρ (sel x)),
      DifferentiableAt ℝ O.ambient z ∧ ‖fderiv ℝ O.ambient z - (plane x).starProjection‖ ≤ εa :=
    fun x hx z hz => (O.ambient_value_deriv hx hz).2
  refine ⟨gafStage_step_value L Z hΔ hΛ hsmall st sel hsel plane O.ambient ψ hψI hεa.le hsg
      hE0 hE hpst f p hloc hprior,
    (gafStage_step_deriv L Z hΔ hΛ hsmall st sel hsel plane O.ambient ψ hψI hεa.le hsg hE0
      hE hbc hL₀ hH₀ hν hpst hpd f p hloc hprior hf hψd Nw hN hfirst hnormal hpriorD).2, ?_⟩
  intro h1 μ' Vs hV hVpos hVlow hgap
  have hsupp : f p ∈ tsupport ψ :=
    subset_tsupport _ (by rw [Function.mem_support, h1]; exact one_ne_zero)
  exact CloudManifold.range_eq_tangent_space_of_bounded_below (gafStageQ L Z st) sel ρ O (cgpGlobalMap L Z) f hsg hE (hρ p)
    (hloc hsupp) (gafCloud_preimage_ratio_two L Z hΔ hΛ hsmall st sel hsel) hprior hf Nw
    hfirst hpriorD Vs hV hVpos hVlow hgap

theorem unperturbed_value (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (st : Fin 3)
    (sel : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged L Z st, cgpProjMap L Z (gafStageTags L Z st) (sel x) = x)
    {Kj : ℕ} {εa cw sg : ℝ} (hsg : 0 < sg)
    (plane : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)))
    (O : CloudManifold (gafStageDim st) Kj εa cw (gafCloud L Z st) (gafCloudEnlarged L Z st)
      (fun x => sg * ρ (sel x)) plane)
    (ψ : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → ℝ) (hψI : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) (p : X)
    (hloc : cgpGlobalMap L Z p ∈ tsupport ψ →
      (gafStageQ L Z st).starProjection (cgpGlobalMap L Z p) ∈ gafCloud L Z st) :
    ‖adjustmentMap (gafStageQ L Z st) O.ambient ψ (cgpGlobalMap L Z p) - cgpGlobalMap L Z p‖ ≤
      5 / 3 * εa * sg * ρ p := by
  have hεa := O.eps_pos
  have h := gafStage_step_value L Z hΔ hΛ hsmall st sel hsel plane O.ambient ψ hψI hεa.le hsg
    le_rfl (by positivity) (fun x hx z hz => (O.ambient_value_deriv hx hz).1)
    (cgpGlobalMap L Z) p hloc (by simp)
  have heq : (0 + (5 / 3 * εa * sg + (1 + εa) * 0)) * ρ p = 5 / 3 * εa * sg * ρ p := by ring
  rwa [heq] at h

end Model

end

section

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

theorem adjustment_error_budget
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : σs ∈ Icc (0 : ℝ) 1)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    (st : Fin 3) (sel : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
        (sel x) = x)
    {Kj : ℕ} {εa cw sg : ℝ} (hsg : 0 < sg)
    (plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (O : CloudManifold (gafStageDim st) Kj εa cw (gafCloud P.toLocalChartFamily P.zero st)
      (gafCloudEnlarged P.toLocalChartFamily P.zero st) (fun x => sg * ρ (sel x)) plane)
    (ψ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ)
    (hψI : ∀ y, ψ y ∈ Icc (0 : ℝ) 1)
    (f : X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    {c μr bc ν E H₀ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hμr : 0 < μr) (hbc : 0 ≤ bc) (hν : 0 ≤ ν)
    (hνc : ν ≤ c / 16)
    (hεα : εa ≤ min (c / (16 * (1 + bc) * (1 + gafDerivativeBound)))
      (μr / (8 * (1 + gafDerivativeBound))))
    (hsg2 : sg ≤ 1 / 2) (hE0 : 0 ≤ E) (hH₀ : 0 ≤ H₀)
    (hEt : E ≤ min (3 * sg / 10) (min (min (c / (16 * (1 + bc) * (1 + gafDerivativeBound)))
      (μr / (8 * (1 + gafDerivativeBound)))) 1))
    (hHt : H₀ ≤ min (3 * sg / 10) (min (min (c / (16 * (1 + bc) * (1 + gafDerivativeBound)))
      (μr / (8 * (1 + gafDerivativeBound)))) 1))
    (p : X)
    (hloc : f p ∈ tsupport ψ →
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection
        (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st)
    (hprior : ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ E * ρ p)
    (hf : MDifferentiableAt 𝓘(ℝ, E3)
      𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) f p)
    (hψd : f p ∈ tsupport ψ → DifferentiableAt ℝ ψ (f p) ∧ ‖fderiv ℝ ψ (f p)‖ ≤ bc / ρ p)
    (hnormal : (gafStageQ P.toLocalChartFamily P.zero st).starProjection
        (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st →
      ∀ w, ‖(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero =>
          ℝ²)) - (plane ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero p))).starProjection)
        ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
          (mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w))‖ ≤
        ν * Real.sqrt (g.inner p w w))
    (hpriorD : ∀ w, ‖mvfderiv 𝓘(ℝ, E3) f p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        H₀ * Real.sqrt (g.inner p w w)) :
    ‖adjustmentMap (gafStageQ P.toLocalChartFamily P.zero st) O.ambient ψ (f p) -
        cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ 3 * c / 16 * ρ p ∧
      (∀ w, ‖mvfderiv 𝓘(ℝ, E3) (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero st)
          O.ambient ψ ∘ f) p w - mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        3 * c / 8 * Real.sqrt (g.inner p w w)) ∧
      3 * c / 16 < c ∧ 3 * c / 8 < c ∧
      εa * (gafDerivativeBound + H₀) + H₀ < μr ∧
      (ψ (f p) = 1 → ∀ V : Submodule ℝ (TangentSpace 𝓘(ℝ, E3) p),
        Module.finrank ℝ V = gafStageDim st → (∀ v ∈ V, v ≠ 0 → 0 < Real.sqrt (g.inner p v v)) →
        (∀ v ∈ V, μr * Real.sqrt (g.inner p v v) ≤
          ‖(plane ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero p))).starProjection
            ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
              (mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p v))‖) →
        ∃ hy : (gafStageQ P.toLocalChartFamily P.zero st).starProjection (f p) ∈
            cloudDomain (gafCloud P.toLocalChartFamily P.zero st) (fun x => sg * ρ (sel x)),
          let _ := O.cs
          LinearMap.range (mvfderiv 𝓘(ℝ, E3)
              (fun q => O.ambient ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
                (f q))) p).toLinearMap =
            DifferentialGeometry.Geometry.Normal.actualZeroSetTangentSpace (gafStageDim st) O.zeroSet
              (O.p ⟨(gafStageQ P.toLocalChartFamily P.zero st).starProjection (f p), hy⟩) ∧
          Module.finrank ℝ (DifferentialGeometry.Geometry.Normal.actualZeroSetTangentSpace (gafStageDim st) O.zeroSet
            (O.p ⟨(gafStageQ P.toLocalChartFamily P.zero st).starProjection (f p), hy⟩)) =
            gafStageDim st) := by
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith
  have hL := zero_le_one.trans one_le_gafDerivativeBound
  have hder := derivative_bound P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσc hγc hεr
  have hεa := O.eps_pos
  have hEα : E ≤ min (c / (16 * (1 + bc) * (1 + gafDerivativeBound)))
      (μr / (8 * (1 + gafDerivativeBound))) :=
    hEt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hHα : H₀ ≤ min (c / (16 * (1 + bc) * (1 + gafDerivativeBound)))
      (μr / (8 * (1 + gafDerivativeBound))) :=
    hHt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hE : E ≤ 3 * sg / 10 := hEt.trans (min_le_left _ _)
  obtain ⟨hαpos, hval, hrank⟩ := adjustment_threshold_pos_and_bounds hc hμr hbc hL
  have hbud := adjustment_errors_le_of_budget hc hc1 hμr hαpos.le hbc hL hεa.le hE0 hH₀
    (O.eps_le) hεα hsg2 hEα hHα hνc hval hrank
  dsimp only at hbud
  obtain ⟨hb1, hb2, hb3⟩ := hbud
  have h17 := perturbed_projection_estimate P.toLocalChartFamily P.zero hΔ hΛ hsmall st sel hsel hsg plane O ψ hψI
    f hE0 hE hbc hL hH₀ hν p hloc hprior hf hψd (fun w => Real.sqrt (g.inner p w w))
    (fun w => Real.sqrt_nonneg _) (fun w => hder.2 p w) hnormal hpriorD
  obtain ⟨h1, h2, h3⟩ := h17
  have hρp := hρ p
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right hb1 hρp.le), fun w => (h2 w).trans
    (mul_le_mul_of_nonneg_right hb2 (Real.sqrt_nonneg _)), by linarith, by linarith, hb3,
    fun hpl V hV hVpos hVlow => h3 hpl μr V hV hVpos hVlow hb3⟩

theorem three_stage_adjustment_order (Ξ : Fin 3 → ℝ → ℝ) (hΞpos : ∀ j Γ, 0 < Γ → 0 < Ξ j Γ)
    (hΞ : ∀ j, Tendsto (Ξ j) (𝓝[>] 0) (𝓝 0)) :
    ∃ c Γ S : Fin 3 → ℝ,
      (c 1 ≤ min (3 * S 2 / 10) (min (min (c 2 / (16 * (1 + gafCutoffConstant) *
          (1 + gafDerivativeBound))) ((1 / 2) / (8 * (1 + gafDerivativeBound)))) 1) ∧
        c 1 ≤ 4 * gafKappa / 5) ∧
      (c 0 ≤ min (3 * S 1 / 10) (min (min (c 1 / (16 * (1 + gafCutoffConstant) *
          (1 + gafDerivativeBound))) ((1 / 2) / (8 * (1 + gafDerivativeBound)))) 1) ∧
        c 0 ≤ 4 * gafKappa / 5) ∧
      ∀ j, 0 < c j ∧ c j ≤ 1 ∧ 0 < Γ j ∧ Γ j ≤ c j / 16 ∧ Ξ j (Γ j) ≤ 1 / 10 ∧
        Ξ j (Γ j) ≤ min (c j / (16 * (1 + gafCutoffConstant) * (1 + gafDerivativeBound)))
          ((1 / 2) / (8 * (1 + gafDerivativeBound))) ∧
        0 < S j ∧ S j ≤ 1 / 2 ∧ S j ≤ Ξ j (Γ j) / 640 := by
  obtain ⟨c, Γ, S, e, h⟩ := Analysis.exists_three_stage_adjustment_choice Ξ hΞpos hΞ (fun _ => 1)
    one_pos gafCutoffConstant_nonneg gafKappa_pos (zero_le_one.trans one_le_gafDerivativeBound)
    le_rfl (fun _ => one_pos)
  obtain ⟨-, ⟨-, hc1t, hc1k, -, -⟩, ⟨-, hc0t, hc0k, -, -⟩, hstage⟩ := h
  refine ⟨c, Γ, S, ⟨hc1t, hc1k⟩, ⟨hc0t, hc0k⟩, fun j => ?_⟩
  obtain ⟨⟨hcj, hcj1, hΓj, hΓc, hΞ1, hΞα, -, hSj, hSj2, hSΞ, -⟩, -⟩ := hstage j
  have hΞj := hΞpos j (Γ j) hΓj
  exact ⟨hcj, hcj1, hΓj, hΓc, hΞ1.le, hΞα.le, hSj, hSj2.le, by linarith⟩

end

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

theorem adjustmentMap_approx_identity
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : σs ∈ Icc (0 : ℝ) 1)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    (st : Fin 3) (sel : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
        (sel x) = x)
    {Kj : ℕ} {εa cw sg : ℝ} (hsg : 0 < sg)
    (plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (O : CloudManifold (gafStageDim st) Kj εa cw (gafCloud P.toLocalChartFamily P.zero st)
      (gafCloudEnlarged P.toLocalChartFamily P.zero st) (fun x => sg * ρ (sel x)) plane)
    (ψ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ)
    (hψI : ∀ y, ψ y ∈ Icc (0 : ℝ) 1)
    {c μr bc ν : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hμr : 0 < μr) (hbc : 0 ≤ bc) (hν : 0 ≤ ν)
    (hνc : ν ≤ c / 16)
    (hεα : εa ≤ min (c / (16 * (1 + bc) * (1 + gafDerivativeBound)))
      (μr / (8 * (1 + gafDerivativeBound))))
    (hsg2 : sg ≤ 1 / 2) (p : X)
    (hloc : cgpGlobalMap P.toLocalChartFamily P.zero p ∈ tsupport ψ →
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection
        (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st)
    (hψd : cgpGlobalMap P.toLocalChartFamily P.zero p ∈ tsupport ψ →
      DifferentiableAt ℝ ψ (cgpGlobalMap P.toLocalChartFamily P.zero p) ∧
        ‖fderiv ℝ ψ (cgpGlobalMap P.toLocalChartFamily P.zero p)‖ ≤ bc / ρ p)
    (hnormal : (gafStageQ P.toLocalChartFamily P.zero st).starProjection
        (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st →
      ∀ w, ‖(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero =>
          ℝ²)) - (plane ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero p))).starProjection)
        ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
          (mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w))‖ ≤
        ν * Real.sqrt (g.inner p w w)) :
    ‖adjustmentMap (gafStageQ P.toLocalChartFamily P.zero st) O.ambient ψ
        (cgpGlobalMap P.toLocalChartFamily P.zero p) -
        cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ 3 * c / 16 * ρ p ∧
      ∀ w, ‖mvfderiv 𝓘(ℝ, E3) (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero st)
          O.ambient ψ ∘ cgpGlobalMap P.toLocalChartFamily P.zero) p w -
          mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        3 * c / 8 * Real.sqrt (g.inner p w w) := by
  have hder := derivative_bound P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσc hγc hεr
  have ht0 : (0 : ℝ) ≤ min (3 * sg / 10) (min (min (c / (16 * (1 + bc) *
      (1 + gafDerivativeBound))) (μr / (8 * (1 + gafDerivativeBound)))) 1) := by
    have hL := zero_le_one.trans one_le_gafDerivativeBound
    refine le_min (by positivity) (le_min (le_min (by positivity) (by positivity)) zero_le_one)
  have h := adjustment_error_budget P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσc hγc hεr st sel hsel hsg plane O ψ
    hψI (cgpGlobalMap P.toLocalChartFamily P.zero) hc hc1 hμr hbc hν hνc hεα hsg2 le_rfl le_rfl
    ht0 ht0 p hloc (by simp) ((hder.1 p).mdifferentiableAt (by simp)) hψd hnormal (fun w => by simp)
  exact ⟨h.1, h.2.1⟩

end DifferentialGeometry.Geometry.Collapse
