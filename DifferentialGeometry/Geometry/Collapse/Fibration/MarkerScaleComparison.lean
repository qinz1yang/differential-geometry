module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.Fibration.MarkerKernelLocality
public import DifferentialGeometry.Geometry.Collapse.Fibration.SupportScaleComparison

public section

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem marker_scale_comparison {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz oM)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) :
    (∀ a : RetainedMarkerIndex P.toLocalChartFamily,
      ∀ q ∈ closedBall (cgpMarkerCentre P.toLocalChartFamily a)
        (cgpMarkerDomain P.toLocalChartFamily a * ρ (cgpMarkerCentre P.toLocalChartFamily a)),
      3 * ρ (cgpMarkerCentre P.toLocalChartFamily a) / 4 ≤ ρ q ∧
        ρ q ≤ 5 * ρ (cgpMarkerCentre P.toLocalChartFamily a) / 4) ∧
    (∀ st, ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st, ∀ q q' : X,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st) q = x →
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st) q' =
        x →
      3 / 5 * ρ q ≤ ρ q' ∧ ρ q' ≤ 5 / 3 * ρ q) := by
  have h := support_scale_comparison P.toLocalChartAtlas hΔ hΛ hsmall hσs hσs1
  exact ⟨h.1, h.2.2.2.2.2.1⟩

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem marker_scale_and_radius_attainment (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∀ a p, 0 < cgpMarker P.toLocalChartFamily P.zero a
        (cgpGlobalMap P.toLocalChartFamily P.zero p) →
      3 * ρ (cgpMarkerCentre P.toLocalChartFamily a) / 4 ≤ ρ p ∧
        ρ p ≤ 5 * ρ (cgpMarkerCentre P.toLocalChartFamily a) / 4) ∧
    (∀ st, ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
      ∃ a : RetainedMarkerIndex P.toLocalChartFamily,
        blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) x =
          ρ (cgpMarkerCentre P.toLocalChartFamily a)) := by
  obtain ⟨hΛ, hΔ, -, -, -, -, -, -, hσs, hσs1, -⟩ := C.std
  have h := support_scale_comparison P hΔ hΛ C.small hσs hσs1
  exact ⟨h.2.2.1, h.2.2.2.2.1⟩

open Classical in
theorem stage (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3)
    (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st)
      (gafCloud P.toLocalChartFamily P.zero st) (gafCloudEnlarged P.toLocalChartFamily P.zero st)
      (fun x => S st * ρ (C.sel st x)) (C.plane st))
    (hO : C.slot st = .active O) (Tg : Finset (GlobalBlockIndex P.toLocalChartFamily P.zero))
    {x : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hx : x ∈ gafCloud P.toLocalChartFamily P.zero st)
    (hZL : ∀ i ∈ O.I, (closedBall i (80 * (Ξ st)⁻¹ * (S st * ρ (C.sel st i))) ∩
        ball x (8 * (Ξ st)⁻¹ * (S st * ρ (C.sel st x)))).Nonempty →
      blockRestrict Tg i = 0 ∧ C.plane st i ≤ LinearMap.ker
        ((blockRestrict (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) Tg :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ]
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ]
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hz : (gafStageQ P.toLocalChartFamily P.zero st).starProjection z ∈
      ball x (S st * ρ (C.sel st x))) (hTz : blockRestrict Tg z = 0) :
    blockRestrict Tg (![C.Ψ₁, C.Ψ₂, C.Ψ₃] st z) = 0 := by
  have h := (marker_locality C st O hO Tg hx hZL).2.2.2
  have hstage : ∀ j : Fin 3, (![C.Ψ₁, C.Ψ₂, C.Ψ₃] j) =
      adjustmentMap (gafStageQ P.toLocalChartFamily P.zero j)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero j).starProjection
          ((C.slot j).map y))
        (![markerLocalitySourceCutoff edgeTransition (fun i => ρ i.1)
          (gafCircleVector P) (gafCircleMarker P),
          gafStageTwoCutoff P.toLocalChartFamily P.zero,
          gafStageThreeCutoff P.toLocalChartFamily P.zero] j) := by
    intro j
    fin_cases j
    · exact C.Ψ_eq.1
    · exact C.Ψ_eq.2.1
    · exact C.Ψ_eq.2.2
  rw [hstage st]
  exact h _ z hz hTz

end StageChain

end DifferentialGeometry.Geometry.Collapse
