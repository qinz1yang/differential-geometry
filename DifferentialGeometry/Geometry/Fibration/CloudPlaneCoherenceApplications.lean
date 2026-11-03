module

public import DifferentialGeometry.Geometry.Fibration.CloudPlaneCoherence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem smallness_of_ds {bb δc : ℝ} (hbb : 1 ≤ bb) (hδ : 0 < δc)
    (hds : δc ≤ min (1 / (8 * (5 / 3)))
      (min (1 / (4 * (128 * bb * (5 / 3) + 3))) (1 / (8 * (5 / 3 + 1))))) :
    δc < min (1 / (4 * (5 / 3)))
      (min (1 / (2 * (128 * bb * (5 / 3) + 3))) (1 / (4 * (5 / 3 + 1)))) := by
  have h1 := hds.trans (min_le_left _ _)
  have h2 := (hds.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h3 := (hds.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hpos : 0 < 128 * bb * (5 / 3) + 3 := by positivity
  refine lt_min (h1.trans_lt (by norm_num)) (lt_min (h2.trans_lt ?_) (h3.trans_lt (by norm_num)))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricN'
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN'
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC'
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem first_cloud_normal_coherence
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    {bb sg δc : ℝ} (hbb : 1 ≤ bb) (hsg : 0 < sg) (hbsg : 128 * bb * sg ≤ 1 / 5)
    (plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hdim : ∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero ''
        circleCloudSet P.toLocalChartFamily P.zero 7,
      Module.finrank ℝ (plane x) = 2)
    (hδ : 0 < δc) (hds : δc ≤ min (1 / (8 * (5 / 3)))
      (min (1 / (4 * (128 * bb * (5 / 3) + 3))) (1 / (8 * (5 / 3 + 1)))))
    (hcloud : ∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero ''
        circleCloudSet P.toLocalChartFamily P.zero 7,
      hausdorffEDist (cgpGlobalMap P.toLocalChartFamily P.zero ''
          circleCloudSet P.toLocalChartFamily P.zero 8 ∩
          ball x (scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / δc))
        ((AffineSubspace.mk' x (plane x) :
            Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
          ball x (scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x / δc)) ≤
        ENNReal.ofReal (δc * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x)) :
    ∀ x ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
      ∀ y ∈ cgpGlobalMap P.toLocalChartFamily P.zero '' circleCloudSet P.toLocalChartFamily P.zero 7,
      dist y x ≤ 128 * bb * max (scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x)
        (scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg y) →
      ‖(plane x)ᗮ.starProjection (y - x)‖ ≤
          δc * scaleRadius (cgpScaleTag P.toLocalChartFamily P.zero) sg x ∧
        ‖(plane x)ᗮ.starProjection - (plane y)ᗮ.starProjection‖ ≤ 16 * δc := by
  intro x hx y hy hd
  have h := first_cloud P.toLocalChartFamily P.zero (L' := 128 * bb) (by linarith) hsg
    hbsg plane hdim hδ (smallness_of_ds hbb hδ hds) hcloud x hx y hy hd
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  ring

end DifferentialGeometry.Geometry.Collapse
