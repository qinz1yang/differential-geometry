import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspExteriorConvexityIms03Port
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem PersistentCuspExterior.exists_eventual_sublevel
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
    (C : PersistentHyperbolicCores F K) (E : PersistentCuspExterior C) (tmin : ℝ) :
    ∃ T : ℝ, E.start ≤ T ∧ ∀ (t : ℝ), T ≤ t →
      ∃ ρ : (postStage F.observation t).Carrier → ℝ,
        ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ρ ∧ E.region t = {x | ρ x ≤ 0} := by
  obtain ⟨_, _, T, hstart, _, _, h⟩ :=
    LongTime.PersistentCuspExterior.exists_eventual_convex_profiles C E tmin
  refine ⟨T, hstart, fun t ht => ?_⟩
  obtain ⟨ρ, hρ, hreg, _⟩ := h t ht
  exact ⟨ρ, hρ, hreg⟩

end DifferentialGeometry.RicciFlow.LongTime
