module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.InitialWindowBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness

public section

set_option autoImplicit false
noncomputable section

open Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_uniform_presented_window_ellipticity (R : ℝ) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧
      ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
        {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
        (S : E.PresentedStaticCap fixed D m ε b),
        S.hasCanonicalWindow → ε ≤ 1 / 2 → R < D →
        ∀ x : StaticCap.standardCapWindow D, ‖x.val‖ ≤ R → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
          Λ⁻¹ * ‖v‖ ^ 2 ≤ S.neck.scale * E.outputMetric.inner (S.window x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window x v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window x v) ∧
          S.neck.scale * E.outputMetric.inner (S.window x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window x v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window x v) ≤ Λ * ‖v‖ ^ 2 := by
  obtain ⟨Λ, hΛ, hbound⟩ := StandardCap.exists_uniform_window_ellipticity R
  refine ⟨Λ, hΛ, ?_⟩
  intro P Q a s E fixed D ε m b S hcanonical hε hRD x hx v
  obtain ⟨x₀, δ, k, d, w, _, hmetric, _⟩ := hcanonical
  have h := hbound w hε hRD x hx v
  rw [← w.window_inner x v v, hmetric x v v] at h
  exact h

end DifferentialGeometry.RicciFlow.Surgery.Topology
