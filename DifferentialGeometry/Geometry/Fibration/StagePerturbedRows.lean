module

public import DifferentialGeometry.Geometry.Fibration.StageSmooth
public import DifferentialGeometry.Geometry.Fibration.StageStepApplications
public import DifferentialGeometry.Geometry.Metric.CloudManifold
public import DifferentialGeometry.Geometry.Metric.CloudManifoldTangent
public import DifferentialGeometry.Analysis.InnerProductSpace.ProjectionPerturbation
import all Mathlib.Geometry.Manifold.Submersion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners ℝ E' G} {M : Type*} [TopologicalSpace M] [ChartedSpace G M]

end Generic

section Model

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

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
            actualZeroSetTangentSpace (gafStageDim st) O.zeroSet
              (O.p ⟨(gafStageQ L Z st).starProjection (f p), hy⟩) ∧
          Module.finrank ℝ (actualZeroSetTangentSpace (gafStageDim st) O.zeroSet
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

end DifferentialGeometry.Geometry.Collapse
