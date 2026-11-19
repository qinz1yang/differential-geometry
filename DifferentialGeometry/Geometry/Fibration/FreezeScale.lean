module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.TangentialGradientPinning
public import DifferentialGeometry.Geometry.Operator.Gradient.Comparison
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Sequences.EventualDiagonal
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
public import DifferentialGeometry.Geometry.Comparison.FreezeScale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Packets

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}

theorem scale_ratio_and_derivative_bounds
    (P : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΛ : 0 ≤ Λ)
    {p x : X} {L : ℝ} (hx : x ∈ ball p (L * ρ p)) (hsmall : L * Λ ≤ 1 / 2) :
    |ρ x / ρ p - 1| ≤ L * Λ ∧ ρ x / ρ p ∈ Icc (1 / 2) (3 / 2) ∧
      ∀ v : TangentSpace 𝓘(ℝ, E3) x, |mvfderiv 𝓘(ℝ, E3) (fun y => ρ y / ρ p) x v| ≤
        Λ * Real.sqrt ((ρ p)⁻¹ ^ 2 * g.inner x v v) := by
  obtain ⟨h1, h2, h3⟩ := abs_div_scale_sub_one_le g hmetric hρ P.contMDiff_scale hΛ P.lipschitz_scale hx
  exact ⟨h1, h3 hsmall, h2⟩

end Packets

end DifferentialGeometry.Geometry.Collapse
