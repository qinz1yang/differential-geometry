module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeHeightFactors
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageCutoffs
public import DifferentialGeometry.Geometry.Collapse.Fibration.LocalCollarGeometry

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis.Calculus.Cutoff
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
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem cgpGlobalMap_edgeTag_fst_norm_bounds
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (hΔ : 0 < Δ) (i : P.edge.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball i.1 (100 * Δ * ρ i.1)) (hη : |P.edge.coord i.1 p| < 8 * Δ) {d : ℝ}
    (hd : 0 ≤ d) (hdP : 2 * cgpProfileBound * d < 1) (hζ : 1 - d < P.edge.cutoff i.1 p)
    (ht : 3 / 10 * Δ ≤ cgpHeight P.toLocalChartFamily p) :
    ‖(cgpGlobalMap P.toLocalChartFamily P.zero p (cgpEdgeTag P.toLocalChartFamily P.zero)).fst‖ =
        ρ p * cgpHeight P.toLocalChartFamily p *
          ((1 - cfsRamp edgeTransition 8 9 (cgpHeight P.toLocalChartFamily p / Δ)) *
            cfsRamp edgeTransition (1 / 2) 1 (cgpEdgeSum P.toLocalChartFamily p)) ∧
      (1 - (1 + 2 * cgpProfileBound) * d) * (ρ p * cgpHeight P.toLocalChartFamily p) ≤
        ‖(cgpGlobalMap P.toLocalChartFamily P.zero p
          (cgpEdgeTag P.toLocalChartFamily P.zero)).fst‖ ∧
      ‖(cgpGlobalMap P.toLocalChartFamily P.zero p (cgpEdgeTag P.toLocalChartFamily P.zero)).fst‖ ≤
        ρ p * cgpHeight P.toLocalChartFamily p := by
  obtain ⟨-, -, hEZ, hmk⟩ := edgeMarker_lower_bound_of_cutoff P.toLocalChartFamily hΔ i hp hη hd hdP hζ
  have hnorm := norm_cgpGlobalMap_edgeCoord P.toLocalChartFamily P.zero p
  rw [hmk ht] at hnorm
  have hρt : 0 ≤ ρ p * cgpHeight P.toLocalChartFamily p :=
    mul_nonneg (hρ p).le (cgpHeight_nonneg P.toLocalChartFamily p)
  have hz := cgpEdgeMarker_mem_Icc P.toLocalChartFamily p
  rw [hmk ht] at hz
  refine ⟨hnorm, ?_, ?_⟩
  · rw [hnorm]
    calc (1 - (1 + 2 * cgpProfileBound) * d) * (ρ p * cgpHeight P.toLocalChartFamily p)
        ≤ ((1 - cfsRamp edgeTransition 8 9 (cgpHeight P.toLocalChartFamily p / Δ)) *
            cfsRamp edgeTransition (1 / 2) 1 (cgpEdgeSum P.toLocalChartFamily p)) *
            (ρ p * cgpHeight P.toLocalChartFamily p) :=
          mul_le_mul_of_nonneg_right hEZ.le hρt
      _ = _ := by ring
  · rw [hnorm]
    calc ρ p * cgpHeight P.toLocalChartFamily p *
          ((1 - cfsRamp edgeTransition 8 9 (cgpHeight P.toLocalChartFamily p / Δ)) *
            cfsRamp edgeTransition (1 / 2) 1 (cgpEdgeSum P.toLocalChartFamily p))
        ≤ ρ p * cgpHeight P.toLocalChartFamily p * 1 := mul_le_mul_of_nonneg_left hz.2 hρt
      _ = _ := by ring

end

section

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem stage_shift
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (f₁ f₂ : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hpert₁ : ∀ p, ‖f₁ p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ 4 * gafKappa / 5 * ρ p)
    (hZM₁ : ∀ (j : P.edge.finite_centres.toFinset) p, P.edge.cutoff j.1 p = 0 →
      |gafEdgeMarker P.toLocalChartFamily P.zero j (f₁ p)| ≤ ρ j.1 / 32)
    (hpert₂ : ∀ p, ‖f₂ p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ 4 * gafKappa / 5 * ρ p)
    (hZM₂ : ∀ (j : P.slim.finite_centres.toFinset) p, P.slim.cutoff j.1 p = 0 →
      |gafSlimMarker P.toLocalChartFamily P.zero j (f₂ p)| ≤ ρ j.1 / 32) (p : X) :
    |gafStageTwoCutoff P.toLocalChartFamily P.zero (f₁ p) -
        gafStageTwoCutoff P.toLocalChartFamily P.zero (cgpGlobalMap P.toLocalChartFamily P.zero p)|
        ≤ gafCutoffConstant * (4 * gafKappa / 5) ∧
      |gafStageThreeCutoff P.toLocalChartFamily P.zero (f₂ p) -
        gafStageThreeCutoff P.toLocalChartFamily P.zero
          (cgpGlobalMap P.toLocalChartFamily P.zero p)| ≤ gafCutoffConstant * (4 * gafKappa / 5) := by
  obtain ⟨-, h2, h3⟩ := markerCutoff_locality_and_perturbation_stability P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1
  obtain ⟨hU, k1, -, -, -, -, k5⟩ := h2 f₁ hpert₁ hZM₁
  obtain ⟨l1, -, -, -, l5⟩ := h3 f₂ hpert₂ hZM₂
  have hC : 0 ≤ gafCutoffConstant := by unfold gafCutoffConstant; positivity
  have hρp := hρ p
  have key : ∀ (ψ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ)
      (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ ψ
        ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • z)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ ψ
        ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • z)‖ ≤ gafCutoffConstant / ρ p) →
      ‖z - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ 4 * gafKappa / 5 * ρ p →
      |ψ z - ψ (cgpGlobalMap P.toLocalChartFamily P.zero p)| ≤
        gafCutoffConstant * (4 * gafKappa / 5) := by
    intro ψ z hd hb hz
    have h : ‖ψ z - ψ (cgpGlobalMap P.toLocalChartFamily P.zero p)‖ ≤
        gafCutoffConstant / ρ p * ‖z - cgpGlobalMap P.toLocalChartFamily P.zero p‖ := by
      refine (convex_segment (cgpGlobalMap P.toLocalChartFamily P.zero p) z).norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ) ?_ ?_ (left_mem_segment ℝ _ z) (right_mem_segment ℝ _ z)
      · intro x hx
        rw [segment_eq_image] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        exact hd t ht
      · intro x hx
        rw [segment_eq_image] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        exact hb t ht
    rw [Real.norm_eq_abs] at h
    calc |ψ z - ψ (cgpGlobalMap P.toLocalChartFamily P.zero p)|
        ≤ gafCutoffConstant / ρ p * ‖z - cgpGlobalMap P.toLocalChartFamily P.zero p‖ := h
      _ ≤ gafCutoffConstant / ρ p * (4 * gafKappa / 5 * ρ p) :=
          mul_le_mul_of_nonneg_left hz (div_nonneg hC hρp.le)
      _ = gafCutoffConstant * (4 * gafKappa / 5) := by field_simp
  refine ⟨key _ _ (fun t ht => ?_) (fun t ht => (k5 p t ht).2) (hpert₁ p),
    key _ _ (fun t _ => (l1.differentiable (by simp)) _) (fun t ht => l5 p t ht) (hpert₂ p)⟩
  exact (k1.contDiffAt (hU.mem_nhds (k5 p t ht).1)).differentiableAt (by simp)

end

end DifferentialGeometry.Geometry.Collapse
