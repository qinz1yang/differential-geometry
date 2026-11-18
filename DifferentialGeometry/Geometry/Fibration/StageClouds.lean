module

public import DifferentialGeometry.Geometry.Fibration.CloudLargeCover
public import DifferentialGeometry.Geometry.Fibration.FirstGraphModel
public import DifferentialGeometry.Geometry.Fibration.FullMarkerContributors
public import DifferentialGeometry.Geometry.Fibration.SlimGraphModel
public import DifferentialGeometry.Topology.Compactness.UniformPositivity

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

def gafGraphConst : Fin 3 → ℝ := ![tcpGraphConst, egpGraphConst, sgpGraphBound]

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

section Defs

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

def gafStageTags : Fin 3 → Finset (GlobalBlockIndex L Z) := ![Finset.univ, cgpEdgeProjectionTags L Z, cgpSlimProjectionTags L Z]

def gafStageCore : Fin 3 → Set X := ![circleCloudSet L Z 7, edgeCloudSet L 7, slimCloudSet L 7]

def gafStageEnlargement : Fin 3 → Set X := ![circleCloudSet L Z 8, edgeCloudSet L 8, slimCloudSet L 8]

def gafCloud (st : Fin 3) : Set (BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) :=
  cgpProjMap L Z (gafStageTags L Z st) '' gafStageCore L Z st

def gafCloudEnlarged (st : Fin 3) : Set (BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) :=
  cgpProjMap L Z (gafStageTags L Z st) '' gafStageEnlargement L Z st

theorem gafCloud_subset_enlarged (hΔ : 0 ≤ Δ) (st : Fin 3) :
    gafCloud L Z st ⊆ gafCloudEnlarged L Z st := by
  refine image_mono ?_
  fin_cases st
  · exact circleCloudSet_mono L Z (by norm_num)
  · exact edgeCloudSet_mono L hΔ (by norm_num)
  · exact slimCloudSet_mono L hΔ (by norm_num)

end Defs

theorem gafCloud_mcb
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (st : Fin 3)
    (sel : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged L Z st, cgpProjMap L Z (gafStageTags L Z st) (sel x) = x)
    {sg L' : ℝ} (hsg : 0 ≤ sg) (hL' : 0 ≤ L') (hLsg : L' * sg ≤ 1 / 5) :
    ∀ x ∈ gafCloudEnlarged L Z st, ∀ y ∈ gafCloudEnlarged L Z st,
      dist y x ≤ L' * max (sg * ρ (sel y)) (sg * ρ (sel x)) →
      sg * ρ (sel x) / (5 / 3) ≤ sg * ρ (sel y) ∧ sg * ρ (sel y) ≤ (5 / 3) * (sg * ρ (sel x)) := by
  fin_cases st
  · intro x hx y hy hd
    have huniv := cgpProjMap_univ L Z
    have hx' : cgpGlobalMap L Z (sel x) = x := by
      rw [← huniv]
      exact hsel x hx
    have hy' : cgpGlobalMap L Z (sel y) = y := by
      rw [← huniv]
      exact hsel y hy
    obtain ⟨hr, -, hmc⟩ := first_cloud_scale L Z hsg hLsg
    have hrx : scaleRadius (cgpScaleTag L Z) sg x = sg * ρ (sel x) := by
      rw [← hr, hx']
    have hry : scaleRadius (cgpScaleTag L Z) sg y = sg * ρ (sel y) := by
      rw [← hr, hy']
    have h := hmc x ⟨sel x, hx'⟩ y ⟨sel y, hy'⟩ (by rw [hrx, hry]; exact hd)
    rwa [hrx, hry] at h
  · exact edge_cloud_mcb L Z hΔ hΛ hsmall sel hsel hsg hL' hLsg
  · exact slim_cloud_mcb L Z hΔ hΛ hsmall sel hsel hsg hL' hLsg

variable {Lmax τ γ : ℝ}

local instance instMetricNSC
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNSC
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCSC
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem stage_inputs
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (he : e ≤ 1 / 8)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (st : Fin 3)
    (sel : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
        (sel x) = x)
    {εa sg : ℝ} (hεa : 0 < εa) (hsg : 0 < sg) (hmo : 128 * εa⁻¹ * sg ≤ 1 / 5) :
    gafCloud P.toLocalChartFamily P.zero st ⊆ gafCloudEnlarged P.toLocalChartFamily P.zero st ∧
      TotallyBounded (gafCloud P.toLocalChartFamily P.zero st) ∧
      (∃ rmin R : ℝ, 0 < rmin ∧ (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
          rmin ≤ sg * ρ (sel x)) ∧
        (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st, sg * ρ (sel x) ≤ R)) ∧
      ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
        ∀ y ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
        dist y x ≤ 128 * εa⁻¹ * max (sg * ρ (sel y)) (sg * ρ (sel x)) →
        sg * ρ (sel x) / (5 / 3) ≤ sg * ρ (sel y) ∧
          sg * ρ (sel y) ≤ (5 / 3) * (sg * ρ (sel x)) := by
  have hΔ0 : 0 < Δ := by linarith
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by nlinarith
  obtain ⟨-, hc⟩ := continuous_cgpGlobalMap_and_cgpProjMap P hΛ hΔ0 hμ hτ hΔΛ he
    (gafStageTags P.toLocalChartFamily P.zero st)
  obtain ⟨m, M, hm, hmM⟩ := DifferentialGeometry.Topology.Continuous.exists_pos_bounds_of_continuous ρ P.contMDiff_scale.continuous hρ
  have hL' : 0 ≤ 128 * εa⁻¹ := by positivity
  refine ⟨gafCloud_subset_enlarged P.toLocalChartFamily P.zero hΔ0.le st,
    (isCompact_range hc).totallyBounded.subset (image_subset_range _ _),
    ⟨sg * m, sg * M, mul_pos hsg hm, fun x _ => mul_le_mul_of_nonneg_left (hmM _).1 hsg.le,
      fun x _ => mul_le_mul_of_nonneg_left (hmM _).2 hsg.le⟩,
    gafCloud_mcb P.toLocalChartFamily P.zero hΔ hΛ hsmall st sel hsel hsg.le hL' hmo⟩

end DifferentialGeometry.Geometry.Collapse
