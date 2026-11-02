import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCaps
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlots
import DifferentialGeometry.Geometry.Fibration.StageChain
import DifferentialGeometry.Geometry.Fibration.EdgePlaneApproximation
import DifferentialGeometry.Geometry.Fibration.StageFirstScale
import DifferentialGeometry.Geometry.Fibration.StageNearApplications
import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete
import DifferentialGeometry.Geometry.Fibration.EdgeScaleBounds
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainInstance

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_gafSelection {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] [Nonempty X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V) :
    ∃ sel : Fin 3 → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
      ∀ st, ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
        cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
          (sel st x) = x := by
  classical
  refine ⟨fun st x => if h : x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st then
    Classical.choose h else Classical.arbitrary X, fun st x hx => ?_⟩
  simp only [hx, ↓reduceDIte]
  exact (Classical.choose_spec hx).2

end DifferentialGeometry.Geometry.Collapse
