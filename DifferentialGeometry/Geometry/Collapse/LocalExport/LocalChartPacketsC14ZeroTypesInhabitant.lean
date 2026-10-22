import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsInhabitants
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14ZeroTypes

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

local instance metricSpacePEmpty_FAMZ : MetricSpace PEmpty.{1} :=
  (MetricSpace.induced (PEmpty.elim : PEmpty.{1} → ℝ) (fun x => x.elim)
    inferInstance).replaceTopology (by ext s; simp only [Set.eq_empty_of_isEmpty s, isOpen_empty])

local instance chartedSpacePEmpty_FAMZ : ChartedSpace E3 PEmpty.{1} :=
  ChartedSpace.empty E3 PEmpty.{1}

def manifoldOrientationPEmpty_FAMZ : ManifoldOrientation 𝓘(ℝ, E3) PEmpty.{1} 3 where
  dimension_eq := finrank_euclideanSpace_fin
  orientation x := x.elim
  locally_constant p := p.elim

theorem nonempty_localChartPacketsC14Z_pempty_FAMZ
    (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) PEmpty.{1} 3) :
    Nonempty (LocalChartPacketsC14Z PEmpty.{1} metricPEmpty_FAM (fun a => a.elim)
      (fun a => a.elim) (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz oM) := by
  obtain ⟨P⟩ := nonempty_localChartPacketsC14_pempty_FAM Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax
    τ γ δ εr e T V vs ζ Λz
  exact ⟨{ toLocalChartPacketsC14 := P
           weak_edge_density := fun p => p.elim
           zero_sublevel_types := fun c => c.elim }⟩

theorem nonempty_localChartPacketsC14D_pempty_FAMZ
    (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) :
    Nonempty (LocalChartPacketsC14D PEmpty.{1} metricPEmpty_FAM (fun a => a.elim)
      (fun a => a.elim) (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz) :=
  (nonempty_localChartPacketsC14Z_pempty_FAMZ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz manifoldOrientationPEmpty_FAMZ).map LocalChartPacketsC14Z.toLocalChartPacketsC14D

end DifferentialGeometry.Geometry.Collapse
