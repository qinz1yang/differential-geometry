import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurvivorChartMetric
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph

noncomputable section

open Set Filter Manifold
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

theorem paramGramMatrix_eq_of_regularCrossing
    {φ : ThreeSpace → E.incoming.terminalRegularOpen} {ψ : ThreeSpace → Q.Carrier}
    {x : ThreeSpace} (hφ : MDifferentiableAt 𝓘(ℝ, ThreeSpace) ThreeModel φ x)
    (hcross : ∀ᶠ y in 𝓝 x, E.RegularCrossing (φ y).val (ψ y)) :
    paramGramMatrix E.outputMetric ψ x = paramGramMatrix E.terminal.metric φ x := by
  obtain ⟨F, _, hx, _, _, hFcross, hmetric⟩ :=
    (hcross.self_of_nhds).exists_survivor_partialDiffeomorph E
  have hstay : ∀ᶠ y in 𝓝 x, φ y ∈ F.source :=
    hφ.continuousAt.preimage_mem_nhds (F.open_source.mem_nhds hx)
  have heq : ψ =ᶠ[𝓝 x]
      (F : E.incoming.terminalRegularOpen → Q.Carrier) ∘ φ := by
    filter_upwards [hcross, hstay] with y hy hys
    exact E.regularCrossing_right_unique hy (hFcross _ hys)
  ext i j
  exact DifferentialGeometry.mfderiv_inner_eq_of_eventually_isometry
    E.terminal.metric E.outputMetric F hmetric hφ hx heq _ _

theorem paramDensity_eq_of_regularCrossing
    {φ : ThreeSpace → E.incoming.terminalRegularOpen} {ψ : ThreeSpace → Q.Carrier}
    {x : ThreeSpace} (hφ : MDifferentiableAt 𝓘(ℝ, ThreeSpace) ThreeModel φ x)
    (hcross : ∀ᶠ y in 𝓝 x, E.RegularCrossing (φ y).val (ψ y)) :
    paramDensity E.outputMetric ψ x = paramDensity E.terminal.metric φ x := by
  rw [paramDensity_apply, paramDensity_apply, E.paramGramMatrix_eq_of_regularCrossing hφ hcross]

end DifferentialGeometry.RicciFlow.Surgery.Topology.MetricCutCapEvent
