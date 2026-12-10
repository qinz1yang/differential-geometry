module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.SurfaceCarrier
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceCarrier
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingCoordinateRegularity
public import DifferentialGeometry.Topology.Order.Interval

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteSurface


attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

universe u

theorem surfaceFactor_smoothCarrier_of_finite_limit {N W : Type u} [MetricSpace N]
    [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N] [ProperSpace N] [ConnectedSpace N]
    [MetricSpace W] [CompactSpace W] (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((K - 1 : ℕ) : ℕ∞ω) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hRiem : letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) :=
        ⟨G.toRiemannianMetric⟩
      IsRiemannianManifold 𝓘(ℝ, E3) N)
    (hsec : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x), 0 ≤ G.sectionalCurvature x v w)
    {D : ℝ} (hD : ∀ a b : W, dist a b ≤ D) (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    ∃ (S : Type u) (_ : MetricSpace S) (_ : ChartedSpace E2 S) (_ : IsManifold (𝓡 2) ∞ S),
      CompactSpace S ∧ ConnectedSpace S ∧
      Nonempty (S ≃ₜ {x : N // (e x).fst = 0}) ∧
      ∃ κ : ContMDiffRiemannianMetric (𝓡 2) ((K - 2 + 1 : ℕ) : ℕ∞ω) E2
          (TangentSpace (𝓡 2) : S → Type _),
        (∀ (x : S) (v w : TangentSpace (𝓡 2) x), 0 ≤ κ.sectionalCurvature x v w) ∧
        (Nonempty (ManifoldOrientation (𝓡 2) S 2) →
          Nonempty (S ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : E3) 1) ∨
            (Nonempty (S ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) ∧
              ∀ (x : S) (v w : TangentSpace (𝓡 2) x), κ.sectionalCurvature x v w = 0)) := by
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) := ⟨G.toRiemannianMetric⟩
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) N := hRiem
  obtain ⟨S, mS, cS, iS, hc, hconn, φ, -, -, κ, -, hκ, hor⟩ :=
    Perelman.Collapse.FiniteSurface.surfaceFactor_smoothCarrier (Collapse.finiteMetricReindex K hK G) (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK)
      (Collapse.finiteMetricReindex_enorm K hK G) (fun x v w => hsec x v w) hD e
  exact ⟨S, mS, cS, iS, hc, hconn, ⟨φ⟩, κ, hκ, hor⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteSurface
