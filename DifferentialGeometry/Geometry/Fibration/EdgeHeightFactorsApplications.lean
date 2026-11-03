module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Fibration.EdgeHeightFactors

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

local instance instMetricNC14EH_GAFS
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14EH_GAFS
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14EH_GAFS
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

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

end DifferentialGeometry.Geometry.Collapse
