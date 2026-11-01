import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.ZeroModelFamilyWitnesses
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyBindings
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsDiskSectionProducer

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Physical

variable {X : Type u} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ}

theorem EdgeFamily.physical_section
    (EF : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) {j : X}
    {x : X} (hheight : EF.smoothing x / ρ j / (ρ x / ρ j) < Δ / 100)
    (hdist : (ρ j)⁻¹ * dist x j < 10 * Δ) :
    0 ≤ EF.smoothing x / ρ x ∧ EF.smoothing x / ρ x < Δ / 100 ∧ dist x j < 10 * Δ * ρ j := by
  have hrj := hρ j
  have hrx := hρ x
  refine ⟨div_nonneg (EF.smoothing_nonneg x) hrx.le, ?_, ?_⟩
  · have hq : EF.smoothing x / ρ j / (ρ x / ρ j) = EF.smoothing x / ρ x := by
      field_simp
    rwa [hq] at hheight
  · rw [inv_mul_lt_iff₀ hrj] at hdist
    linarith

end Physical

end DifferentialGeometry.Geometry.Collapse
