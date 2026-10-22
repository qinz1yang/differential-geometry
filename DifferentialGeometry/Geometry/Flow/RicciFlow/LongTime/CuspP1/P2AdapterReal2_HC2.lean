import DifferentialGeometry.Geometry.MinimalSurface.Plateau.HomogeneousRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspExteriorConvexityIms03Port_HC2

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

theorem PersistentCuspExterior.exists_eventual_convex_profiles_P2A_HC2
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
    (C : PersistentHyperbolicCores F K) (E : PersistentCuspExterior C) (tmin : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∃ T : ℝ, ∃ hstart : E.start ≤ T,
      tmin ≤ T ∧ 1 ≤ T ∧ ∀ (t : ℝ) (ht : T ≤ t),
        ∃ ρ : (postStage F.observation t).Carrier → ℝ,
          ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ρ ∧
          E.region t = {x | ρ x ≤ 0} ∧
          IsCompact (closure {x | ρ x < a}) ∧
          (∀ (i : Fin C.count) (j : Fin (E.truncation i).count) (s : Torus),
            ρ (C.map i t (E.after_cores.trans (hstart.trans ht))
              ((E.truncation i).cuspMap j (s, halfZero))) = 0) ∧
          ∀ x, 0 ≤ ρ x → ρ x < a →
            mfderiv (𝓡 3) 𝓘(ℝ) ρ x ≠ 0 ∧
            ∀ V : TangentSpace (𝓡 3) x, V ≠ 0 →
              0 < hessFun (postMetric F.observation t) ρ x V V :=
  PersistentCuspExterior.exists_eventual_convex_profiles C E tmin

theorem PersistentCuspExterior.exists_eventual_sublevel_P2A_HC2
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
    (C : PersistentHyperbolicCores F K) (E : PersistentCuspExterior C) (tmin : ℝ) :
    ∃ T : ℝ, E.start ≤ T ∧ ∀ (t : ℝ), T ≤ t →
      ∃ ρ : (postStage F.observation t).Carrier → ℝ,
        ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ρ ∧ E.region t = {x | ρ x ≤ 0} := by
  obtain ⟨_, _, T, hstart, _, _, h⟩ :=
    PersistentCuspExterior.exists_eventual_convex_profiles_P2A_HC2 C E tmin
  refine ⟨T, hstart, fun t ht => ?_⟩
  obtain ⟨ρ, hρ, hreg, _⟩ := h t ht
  exact ⟨ρ, hρ, hreg⟩

end DifferentialGeometry.RicciFlow.LongTime
