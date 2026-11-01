import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BallGradientBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarTimeComparison
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u

private local instance instIsManifoldOneCXSP (P : OrientedThreeStage.{u}) :
    IsManifold ThreeModel 1 P.Carrier :=
  IsManifold.of_le (n := ∞) (by decide)

theorem scalar_le_eight_mul_on_window_ball
    {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
    {Ctime Cgrad : ℝ≥0} {q M v t ℓ : ℝ} (x : P.Carrier)
    (hav : a ≤ v) (hvt : v ≤ t) (hts : t < s)
    (hderiv : ∀ w ∈ Ioo v t, q < G.flow.scalar w x →
      |derivWithin (fun z => G.flow.scalar z x) (Iic w) w| ≤
        Ctime * G.flow.scalar w x ^ 2)
    (hgrad : ∀ w ∈ Ioo v t,
      ∀ z ∈ riemannianBallOf (G.flow.base.metric w) x (2 * ℓ), q < G.flow.scalar w z →
      ∀ ξ : TangentSpace ThreeModel z,
        |scalarDifferential G.flow w z ξ| ≤
          Cgrad * G.flow.scalar w z * Real.sqrt (G.flow.scalar w z) *
            Real.sqrt ((G.flow.base.metric w).inner z ξ ξ))
    (hM : 0 < M) (hqM : q ≤ M) (hscalar : G.flow.scalar t x ≤ M)
    (htime : Ctime * M * (t - v) ≤ 1 / 2) (hℓ : 0 < ℓ)
    (hspace : (Cgrad : ℝ) * ℓ * Real.sqrt (2 * M) ≤ 1 / 4) :
    ∀ w ∈ Ioo v t, ∀ z ∈ riemannianClosedBallOf (G.flow.base.metric w) x ℓ,
      G.flow.scalar w z ≤ 8 * M := by
  have hcenter := G.scalar_le_two_mul_on_window x hav hvt hts hderiv
    hM hqM hscalar htime
  intro w hw z hz
  have hmax : max (G.flow.scalar w x) (2 * M) = 2 * M :=
    max_eq_right (hcenter w ⟨hw.1.le, hw.2.le⟩)
  have hbound := scalar_le_four_mul_max_of_ball_gradient G.flow
    (qcan := 2 * M) (t := w) (x := x) (y := z)
    (fun y hy hR ξ => hgrad w hw y hy (by linarith only [hqM, hM, hR]) ξ)
    hℓ (by rw [hmax]; exact mul_pos two_pos hM) (by simpa only [hmax] using hspace) hz
  rw [hmax] at hbound
  exact hbound.trans (le_of_eq (by ring))

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
