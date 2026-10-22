import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14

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

local instance metricSpacePEmpty_FAM : MetricSpace PEmpty.{1} :=
  (MetricSpace.induced (PEmpty.elim : PEmpty.{1} → ℝ) (fun x => x.elim)
    inferInstance).replaceTopology (by ext s; simp only [Set.eq_empty_of_isEmpty s, isOpen_empty])

local instance chartedSpacePEmpty_FAM : ChartedSpace E3 PEmpty.{1} :=
  ChartedSpace.empty E3 PEmpty.{1}

local instance metricElim_FAM (a : PEmpty.{1}) : MetricSpace (a.elim : Type) := a.elim

local instance chartedElim_FAM (a : PEmpty.{1}) : ChartedSpace E3 (a.elim : Type) := a.elim

def metricPEmpty_FAM : SmoothRiemannianMetric 𝓘(ℝ, E3) PEmpty.{1} where
  inner x := x.elim
  symm x := x.elim
  pos x := x.elim
  isVonNBounded x := x.elim
  contMDiff x := x.elim

theorem nonempty_localChartPacketsC14_pempty_FAM
    (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) :
    Nonempty (LocalChartPacketsC14 PEmpty.{1} metricPEmpty_FAM (fun a => a.elim) (fun a => a.elim)
      (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz) := by
  refine ⟨{
    toLocalChartFamilyE := ?_
    circleAdapted := ?_
    N := fun a => a.elim
    C := fun a => a.elim
    instMetricN := metricElim_FAM
    instChartedN := chartedElim_FAM
    instMetricC := metricElim_FAM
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

theorem nonempty_localChartPacketsRVZ_pempty_FAM
    (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) :
    Nonempty (LocalChartPacketsRVZ PEmpty.{1} metricPEmpty_FAM (fun a => a.elim) (fun a => a.elim)
      (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz) :=
  (nonempty_localChartPacketsC14_pempty_FAM Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    vs ζ Λz).map LocalChartPacketsC14.toLocalChartPacketsRVZ

theorem nonempty_localChartPacketsRV_pempty_FAM
    (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ) :
    Nonempty (LocalChartPacketsRV PEmpty.{1} metricPEmpty_FAM (fun a => a.elim) (fun a => a.elim)
      (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs) :=
  (nonempty_localChartPacketsRVZ_pempty_FAM Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    vs 0 0).map LocalChartPacketsRVZ.toLocalChartPacketsRV

theorem nonempty_localChartPacketsZ_pempty_FAM
    (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ) :
    Nonempty (LocalChartPacketsZ PEmpty.{1} metricPEmpty_FAM (fun a => a.elim) (fun a => a.elim)
      (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz) :=
  (nonempty_localChartPacketsRVZ_pempty_FAM Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    0 ζ Λz).map LocalChartPacketsRVZ.toLocalChartPacketsZ

theorem nonempty_localChartPacketsR_pempty_FAM
    (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ) :
    Nonempty (LocalChartPacketsR PEmpty.{1} metricPEmpty_FAM (fun a => a.elim) (fun a => a.elim)
      (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V) :=
  (nonempty_localChartPacketsRV_pempty_FAM Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    0).map LocalChartPacketsRV.toLocalChartPacketsR

end DifferentialGeometry.Geometry.Collapse
