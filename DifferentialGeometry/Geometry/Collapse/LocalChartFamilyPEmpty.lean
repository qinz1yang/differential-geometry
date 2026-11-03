module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

local instance metricSpacePEmptyForLocalChartFamilies : MetricSpace PEmpty.{1} :=
  (MetricSpace.induced (PEmpty.elim : PEmpty.{1} → ℝ) (fun x => x.elim)
    inferInstance).replaceTopology (by ext s; simp only [Set.eq_empty_of_isEmpty s, isOpen_empty])

local instance chartedSpacePEmptyForLocalChartFamilies : ChartedSpace E3 PEmpty.{1} :=
  ChartedSpace.empty E3 PEmpty.{1}

local instance metricElim (a : PEmpty.{1}) : MetricSpace (a.elim : Type) := a.elim

local instance chartedElim (a : PEmpty.{1}) : ChartedSpace E3 (a.elim : Type) := a.elim

def metricPEmpty : SmoothRiemannianMetric 𝓘(ℝ, E3) PEmpty.{1} where
  inner x := x.elim
  symm x := x.elim
  pos x := x.elim
  isVonNBounded x := x.elim
  contMDiff x := x.elim

theorem nonempty_localChartFamilyWithZeroCurvatureAndEdgeSections_pempty
    (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) :
    Nonempty (LocalChartFamilyWithZeroCurvatureAndEdgeSections PEmpty.{1} metricPEmpty (fun a => a.elim) (fun a => a.elim)
      (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz) := by
  refine ⟨{
    toLocalChartFamilyE := ?_
    circleAdapted := ?_
    N := fun a => a.elim
    C := fun a => a.elim
    instMetricN := metricElim
    instChartedN := chartedElim
    instMetricC := metricElim
    o := fun a => a.elim
    zero :=
      { centres := ∅
        finite_centres := finite_empty
        zero := fun c => c.elim
        zero_center := fun c => c.elim
        radius_mem := fun c => c.elim
        disjoint := fun c => c.elim
        meets_stratum := fun c => c.elim
        covers_stratum := fun c => c.elim
        one_end := fun c => c.elim }
    edgeDisk := ?_
    circle_residual := ?_
    zero_local_comparison := ?_
    slim_value := ?_
    zero_shell_split := ?_
    zero_adapted := ?_
    zero_curvature := ?_
    edge_section := ?_ }⟩
  all_goals repeat' (first
    | (intros; exact (‹PEmpty.{1}›).elim)
    | exact (∅ : Set PEmpty.{1})
    | exact Set.finite_empty
    | (intro x; exact x.elim)
    | constructor)

theorem nonempty_localChartFamilyWithSlimApproximationAndZeroShellSplitting_pempty
    (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) :
    Nonempty (LocalChartAtlasWithSlimValueAndZeroShell PEmpty.{1} metricPEmpty (fun a => a.elim) (fun a => a.elim)
      (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz) :=
  (nonempty_localChartFamilyWithZeroCurvatureAndEdgeSections_pempty Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    vs ζ Λz).map LocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlasWithSlimValueAndZeroShell

theorem nonempty_localChartFamilyWithSlimApproximation_pempty
    (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ) :
    Nonempty (LocalChartAtlasWithSlimValue PEmpty.{1} metricPEmpty (fun a => a.elim) (fun a => a.elim)
      (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs) :=
  (nonempty_localChartFamilyWithSlimApproximationAndZeroShellSplitting_pempty Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    vs 0 0).map LocalChartAtlasWithSlimValueAndZeroShell.toLocalChartAtlasWithSlimValue

theorem nonempty_localChartFamilyWithZeroShellSplitting_pempty
    (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ) :
    Nonempty (LocalChartAtlasWithZeroShell PEmpty.{1} metricPEmpty (fun a => a.elim) (fun a => a.elim)
      (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz) :=
  (nonempty_localChartFamilyWithSlimApproximationAndZeroShellSplitting_pempty Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    0 ζ Λz).map LocalChartAtlasWithSlimValueAndZeroShell.toLocalChartAtlasWithZeroShell

theorem nonempty_localChartFamilyWithScaleComparison_pempty
    (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ) :
    Nonempty (LocalChartAtlasWithResidual PEmpty.{1} metricPEmpty (fun a => a.elim) (fun a => a.elim)
      (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V) :=
  (nonempty_localChartFamilyWithSlimApproximation_pempty Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    0).map LocalChartAtlasWithSlimValue.toLocalChartAtlasWithResidual

end DifferentialGeometry.Geometry.Collapse
