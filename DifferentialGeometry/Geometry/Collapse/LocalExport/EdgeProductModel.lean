module

public import DifferentialGeometry.Geometry.Collapse.EdgeRowSequence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.EdgeChart

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Metric WithLp Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Riemannian

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

local instance nezero_finrank_euclidean_three_productModel :
    NeZero (Module.finrank ℝ E3) :=
  ⟨by rw [finrank_euclideanSpace_fin]; decide⟩

variable {M : Type*} [mM : MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]

structure EdgeProductModel {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M} {hEnorm : IsMetricNorm g}
    {Δ σ μ b γ β : ℝ} {A : Set M} {ρ F : M → ℝ}
    (c : EdgeChart g hEnorm Δ σ μ b γ β A ρ F) (K : ℕ) where
  N : Type
  [instMetricN : MetricSpace N]
  [instChartedN : ChartedSpace E3 N]
  [instManifoldN : IsManifold 𝓘(ℝ, E3) ∞ N]
  [instProperN : ProperSpace N]
  [instConnectedN : ConnectedSpace N]
  [instBundleN : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [instRiemannianN : IsRiemannianManifold 𝓘(ℝ, E3) N]
  G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((K - 1 : ℕ) : ℕ∞ω) E3
    (TangentSpace 𝓘(ℝ, E3) : N → Type _)
  enorm : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E3) x),
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x v v))
  sectional_nonneg : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x), 0 ≤ G.sectionalCurvature x v w
  S : Type
  [instMetricS : MetricSpace S]
  [instChartedS : ChartedSpace E2 S]
  [instManifoldS : IsManifold (𝓡 2) ∞ S]
  [instBundleS : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x)]
  [instRiemannianS : IsRiemannianManifold (𝓡 2) S]
  κ : ContMDiffRiemannianMetric (𝓡 2) ((K - 1 : ℕ) : ℕ∞ω) E2 (TangentSpace (𝓡 2) : S → Type _)
  enormS : ∀ (x : S) (w : TangentSpace (𝓡 2) x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (κ.inner x w w))
  sectional_nonnegS : ∀ (x : S) (v w : TangentSpace (𝓡 2) x), 0 ≤ κ.sectionalCurvature x v w
  orientationS : ManifoldOrientation (𝓡 2) S 2
  Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N K
  dist_Θ : ∀ a b : ℝ × S, dist (Θ a) (Θ b) = dist (toLp 2 a) (toLp 2 b)
  product_metric : ∀ (p : ℝ × S) (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p),
    G.inner (Θ p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p v)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p w) = v.1 * w.1 + κ.inner p.2 v.2 w.2
  j : PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) N M K
  s₀ : S
  base_mem : Θ (0, s₀) ∈ j.source
  j_base : j (Θ (0, s₀)) = c.center
  slab : ∀ y ∈ ball c.center (100 * Δ), |c.coord y| ≤ 4 * Δ → edgeRowHeight Δ F ρ y ≤ 4 * Δ →
    ∃ s : ℝ × S, |s.1| < 5 * Δ ∧ dist s.2 s₀ < 5 * Δ ∧ Θ s ∈ j.source ∧ j (Θ s) = y

end DifferentialGeometry.Geometry.Collapse
